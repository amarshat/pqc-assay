theory RSDec51_Correct
  imports Forney51
begin

context includes cryptol_syntax begin

lemma drop_lo: "seq_to_word (drop'`{8,8,bool} (word_to_seq (ucast (w :: 16 word) :: (8 + 8) word))) = (ucast w :: 8 word)"
  by (simp add: seq_to_word.drop' word_seq_convs drop8_16)

lemma Abs_xor8: "Abs_gf8 (Bit_Operations.xor a b) = Abs_gf8 a + Abs_gf8 b" by (simp add: plus_gf8.abs_eq)

lemma low_ucast: "(ucast (take_bit 8 (ucast (ucast (g :: 8 word) :: 16 word) :: (8 + 8) word)) :: 8 word) = g"
  by (simp add: drop8_16 ucast_ucast_8)

lemma gf8_add_self: "(a :: gf8) + a = 0" by transfer simp

lemma and_ffff: "Bit_Operations.and (0xFFFF :: 16 word) w = w"
proof -
  have m: "(0xFFFF :: 16 word) = -1" by simp
  show ?thesis by (subst m) simp
qed

lemma idx8: "i < k \<Longrightarrow> k \<le> n \<Longrightarrow> n \<le> 255 \<Longrightarrow>
  unat (word_of_nat i + word_of_nat n - word_of_nat k :: 8 word) = i + n - k"
proof -
  assume a: "i < k" "k \<le> n" "n \<le> 255"
  have "(word_of_nat i + word_of_nat n - word_of_nat k :: 8 word) = word_of_nat (i + n - k)"
    using a by (simp add: of_nat_diff)
  then show ?thesis using a by (simp only: unat_of_nat) simp
qed

lemma idx8b: "i < k \<Longrightarrow> k \<le> n \<Longrightarrow> n \<le> 255 \<Longrightarrow>
  unat (word_of_nat i + (word_of_nat n - word_of_nat k) :: 8 word) = i + n - k"
  using idx8[of i k n] by (simp add: algebra_simps)

lemma degree_oddpart: "degree (oddpart p) \<le> degree p"
  by (rule degree_le) (auto simp: coeff_oddpart coeff_eq_0)

theorem rsDecode51:
  fixes r :: "('n1::len, (8, bool) seq) seq" and cv :: "gf8 list"
  assumes N: "LEN('n1) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and lc: "length cv = LEN('n1)" and code: "\<And>i. i < 2 * LEN('t) \<Longrightarrow> poly (Poly cv) (alpha ^ (i + 1)) = 0"
    and nu: "card (errset (rsv r) cv) \<le> LEN('t)" and i: "i < LEN('k)" and p_def: "p = i + LEN('n1) - LEN('k)"
  shows "Abs_gf8 (seq_to_word (seq_to_list (rsDecode`{'n1,'k,'t} r) ! i)) = cv ! p"
proof -
  define E where "E = errset (rsv r) cv"
  define e where "e j = rsv r ! j - cv ! j" for j
  have p_def': "p = i + LENGTH('n1) - LENGTH('k)" using p_def by (simp add: len_alt_eq_len)
  define x where "x = inverse (alpha ^ p)"
  define L where "L = locator alpha E"
  define syn where "syn = syndromes`{'n1,'t} 0 r"
  define sig where "sig = bm`{'t} syn 0"
  have lr: "length (rsv r) = LEN('n1)" by (simp add: rsv_def)
  have E: "E \<subseteq> {..<LEN('n1)}" by (auto simp: E_def errset_def lr)
  have fin: "finite E" using E finite_subset by blast
  have pn: "p < LEN('n1)" using i K by (simp add: p_def)
  have SY: "\<forall>l<2 * LEN('t). byte (seq_to_word (seq_to_list syn ! l)) \<and> g8 (seq_to_word (seq_to_list syn ! l)) = synd alpha E e l"
  proof (intro allI impI conjI)
    fix l assume l: "l < 2 * LEN('t)"
    show "byte (seq_to_word (seq_to_list syn ! l))" unfolding syn_def by (rule syn51(1)[OF N T l])
    have "g8 (seq_to_word (seq_to_list syn ! l)) = poly (Poly (rsv r)) (alpha ^ (l + 1))"
      using syn51(2)[OF N T l] by (simp add: rsv_def syn_def)
    also have "\<dots> = (\<Sum>j\<in>E. e j * (alpha ^ (l + 1)) ^ j)"
      unfolding E_def errset_def e_def lr by (rule syn_error[OF lr lc code[OF l]])
    also have "\<dots> = synd alpha E e l"
      unfolding synd_def by (rule sum.cong[OF refl]) (simp only: power_mult[symmetric] mult.commute)
    finally show "g8 (seq_to_word (seq_to_list syn ! l)) = synd alpha E e l" .
  qed
  have SG: "\<forall>l\<le>LEN('t). byte (seq_to_word (seq_to_list sig ! l)) \<and> g8 (seq_to_word (seq_to_list sig ! l)) = coeff L l"
    using bm_syndromes51[OF N T lc code nu] by (simp add: sig_def syn_def L_def E_def)
  have dL: "degree L \<le> LEN('t)" using degree_locator[OF fin, of alpha] nu unfolding L_def E_def by (rule le_trans)
  have L0: "coeff L 0 = 1" by (simp add: L_def coeff_0_locator[OF fin])
  have Z: "\<forall>m\<le>LEN('t). byte (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! m))
             \<and> g8 (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! m)) = coeff (L + X * omega alpha E e) m"
  proof (intro allI impI)
    fix m assume m: "m \<le> LEN('t)"
    show "byte (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! m))
             \<and> g8 (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! m)) = coeff (L + X * omega alpha E e) m"
    proof (cases m)
      case 0 then show ?thesis using zPoly0[OF T, of syn sig] L0 by (simp add: byte_1 g8_1)
    next
      case (Suc i')
      then have i': "i' < LEN('t)" using m by simp
      show ?thesis using zPoly51[OF T i' SY SG] z_key_coeff[OF fin i', of e] L0 Suc
        by (simp add: L_def coeff_add[symmetric])
    qed
  qed
  have SO: "\<forall>m\<le>LEN('t). byte (seq_to_word (seq_to_list (sigmaOdd`{'t} sig) ! m))
             \<and> g8 (seq_to_word (seq_to_list (sigmaOdd`{'t} sig) ! m)) = coeff (oddpart L) m"
    using SG by (auto simp: sigmaOdd51[OF T] coeff_oddpart byte_0 g8_0)
  define row where "row = seq_to_list (evalTable`{'n1,'k,'t}) ! i"
  have Px: "\<forall>j<LEN('t). Abs_gf8 (seq_to_word (seq_to_list row ! j)) = x ^ Suc j"
    using evalTable51[OF N K T i] by (simp add: row_def x_def p_def)
  have dO: "degree (L + X * omega alpha E e) \<le> LEN('t)"
  proof -
    have "degree (X * omega alpha E e) \<le> card E"
    proof (cases "E = {}")
      case True then show ?thesis by (simp add: omega_def)
    next
      case False
      have "degree (X * omega alpha E e) \<le> 1 + degree (omega alpha E e)"
        by (metis X_mult degree_pCons_le add.commute plus_1_eq_Suc)
      then show ?thesis using degree_omega[OF fin False, of alpha e] by linarith
    qed
    then show ?thesis using dL nu degree_add_le unfolding E_def L_def by (metis le_trans)
  qed
  have dD: "degree (oddpart L) \<le> LEN('t)" using degree_oddpart dL by (rule le_trans)
  have Zb: "\<forall>j\<le>LEN('t). byte (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! j))" using Z by blast
  have SOb: "\<forall>j\<le>LEN('t). byte (seq_to_word (seq_to_list (sigmaOdd`{'t} sig) ! j))" using SO by blast
  have num: "g8 (seq_to_word (evalAt`{'t} (zPoly`{'t} syn sig) row)) = poly (L + X * omega alpha E e) x"
  proof -
    have "g8 (seq_to_word (evalAt`{'t} (zPoly`{'t} syn sig) row))
        = (\<Sum>j\<le>LEN('t). g8 (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! j)) * x ^ j)"
      by (rule evalAt51(2)[OF T Zb Px])
    also have "\<dots> = (\<Sum>j\<le>LEN('t). coeff (L + X * omega alpha E e) j * x ^ j)"
      by (rule sum.cong[OF refl]) (use Z in simp)
    also have "\<dots> = poly (L + X * omega alpha E e) x" by (rule poly_le_sum[OF dO, symmetric])
    finally show ?thesis .
  qed
  have den: "g8 (seq_to_word (evalAt`{'t} (sigmaOdd`{'t} sig) row)) = poly (oddpart L) x"
  proof -
    have "g8 (seq_to_word (evalAt`{'t} (sigmaOdd`{'t} sig) row))
        = (\<Sum>j\<le>LEN('t). g8 (seq_to_word (seq_to_list (sigmaOdd`{'t} sig) ! j)) * x ^ j)"
      by (rule evalAt51(2)[OF T SOb Px])
    also have "\<dots> = (\<Sum>j\<le>LEN('t). coeff (oddpart L) j * x ^ j)"
      by (rule sum.cong[OF refl]) (use SO in simp)
    also have "\<dots> = poly (oddpart L) x" by (rule poly_le_sum[OF dD, symmetric])
    finally show ?thesis .
  qed
  have numb: "byte (seq_to_word (evalAt`{'t} (zPoly`{'t} syn sig) row))" by (rule evalAt51(1)[OF T Zb Px])
  have denb: "byte (seq_to_word (evalAt`{'t} (sigmaOdd`{'t} sig) row))" by (rule evalAt51(1)[OF T SOb Px])
  have pos: "seq_to_word (seq_to_list (errorPositions`{'n1,'k,'t} sig) ! i) = (if p \<in> E then 1 else 0)"
    using errpos_decode51[OF N K T lc code nu i] by (simp add: sig_def syn_def p_def E_def)
  have fz: "p \<in> E \<Longrightarrow> poly (oddpart L) x \<noteq> 0"
    unfolding L_def x_def by (rule forney_gf8(1)[OF N E])
  have fv: "p \<in> E \<Longrightarrow> poly (L + X * omega alpha E e) x = e p * poly (oddpart L) x"
    unfolding L_def x_def by (rule forney_gf8(2)[OF N E])
  have dec: "rsDecode`{'n1,'k,'t} r = correctErrors`{'n1,'k,'t} r syn sig (errorPositions`{'n1,'k,'t} sig)"
    using N K T unfolding rsDecode_def syn_def sig_def
    by (simp add: Let_def log2_255 width2t log2_le15 w16t w32a w32b len_ge1)
  define Dw where "Dw = seq_to_word (evalAt`{'t} (sigmaOdd`{'t} sig) row)"
  define Nw where "Nw = seq_to_word (evalAt`{'t} (zPoly`{'t} syn sig) row)"
  have Dwb: "ucast (ucast Dw :: 8 word) = Dw" using denb byte_ucast by (simp add: Dw_def)
  have Dg: "Abs_gf8 (ucast Dw) = poly (oddpart L) x" using den by (simp add: Dw_def g8_def)
  have Ng: "Abs_gf8 (ucast Nw) = poly (L + X * omega alpha E e) x" using num by (simp add: Nw_def g8_def)
  have D0: "Dw = 0 \<longleftrightarrow> poly (oddpart L) x = 0"
    using g8_eq0[OF denb] den by (simp add: Dw_def)
  have D8: "Dw \<noteq> 0x8000" using denb by (auto simp: Dw_def byte_def)
  have pw: "(word_of_nat i + (word_of_nat LEN('n1) - word_of_nat LEN('k)) :: 8 word) = word_of_nat p"
    using K by (simp add: p_def of_nat_diff)
  have pw': "(word_of_nat i + word_of_nat LEN('n1) - word_of_nat LEN('k) :: 8 word) = word_of_nat p"
    using pw by (simp add: algebra_simps)
  have nlp: "nth_list (seq_to_list r) p = seq_to_list r ! p" using pn by simp
  have up: "unat (word_of_nat p :: 8 word) = p" using pn N by (simp only: unat_of_nat) simp
  have rp: "Abs_gf8 (seq_to_word (seq_to_list r ! p)) = rsv r ! p" using pn by (simp add: rsv_def)
  have cE: "p \<notin> E \<Longrightarrow> rsv r ! p = cv ! p" using pn lr by (auto simp: E_def errset_def)
  have cE2: "p \<in> E \<Longrightarrow> rsv r ! p + e p = cv ! p"
    by (simp add: e_def gf8_minus add.assoc[symmetric] gf8_add_self)
  have lk: "LEN('k) \<le> 255" using K N by simp
  have IV: "\<And>a. Abs_gf8 (seq_to_word (seq_to_list (batchInv`{'k} a) ! i)) = inverse (sf (seq_to_list a ! i))"
    by (rule batchInv51[OF lk i])
  show ?thesis
    unfolding dec using N K T i unfolding correctErrors_def
    apply (simp add: Let_def log2_255 width2t log2_le15 w16t len_ge1 word_seq_convs seq_to_word nzMask_def)
    apply (simp add: seq_to_list len_ge1 nth_zip drop_lo flip: row_def del: upt_Suc)
    apply (simp only: pos flip: Dw_def Nw_def)
    apply (cases "p \<in> E")
     apply (simp add: Dwb D8 D0 fz pw up from_nat_word gfMul_word drop_lo Abs_xor8 Abs_gfmulw low_ucast
                      seq_to_word word_seq_convs and_ffff IV seq_to_list.map_seq sf_def Ng rp
                 flip: row_def Dw_def)
     apply (simp add: drop8_16 idx8 idx8b rp[unfolded p_def] Dg Ng)
     apply (simp only: p_def'[symmetric])
     apply (simp add: rp)
     apply (insert fv[simplified])[1]
     apply (simp add: fz cE2[symmetric] field_simps)
    apply (simp add: Dwb D8 idx8 idx8b from_nat_word seq_to_word word_seq_convs Abs_xor8 drop8_16)
    apply (simp only: p_def'[symmetric])
    apply (simp add: rp cE)
    done
qed

end
end
