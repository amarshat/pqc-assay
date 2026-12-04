theory Pos51
  imports BMDec51
begin

lemma w16t: "t \<le> 32 \<Longrightarrow> log2_nat (Suc t) \<le> 16" using log2_small[of t] by simp

lemma zip_from1: "length P = t \<Longrightarrow> zip (map f [Suc 0..<Suc t]) P = map (\<lambda>j. (f j, P ! (j - 1))) [Suc 0..<Suc t]"
  by (rule nth_equalityI) (auto simp del: upt_Suc)

context includes cryptol_syntax begin

lemma eval_core:
  fixes S :: "(16, bool) seq list" and P :: "(8, bool) seq list" and G :: "(16, bool) seq \<Rightarrow> (8, bool) seq \<Rightarrow> (16, bool) seq"
  assumes lS: "length S = Suc t" and lP: "length P = t"
    and SB: "\<forall>j\<le>t. byte (seq_to_word (S ! j))"
    and Px: "\<forall>j<t. Abs_gf8 (seq_to_word (P ! j)) = x ^ Suc j"
    and Gg: "\<And>j b. 1 \<le> j \<Longrightarrow> j \<le> t \<Longrightarrow> g8 (seq_to_word (G (from_nat j) b)) = g8 (seq_to_word (S ! j)) * Abs_gf8 (seq_to_word b)"
    and Gb: "\<And>j b. 1 \<le> j \<Longrightarrow> j \<le> t \<Longrightarrow> byte (seq_to_word (G (from_nat j) b))"
  shows "byte (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) (S ! 0)
              (map2 G (map from_nat [Suc 0..<Suc t]) P)))"
    and "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) (S ! 0)
              (map2 G (map from_nat [Suc 0..<Suc t]) P)))
         = (\<Sum>j\<le>t. g8 (seq_to_word (S ! j)) * x ^ j)"
proof -
  have m: "map2 G (map from_nat [Suc 0..<Suc t]) P = map (\<lambda>j. G (from_nat j) (P ! (j - 1))) [Suc 0..<Suc t]"
    by (subst zip_from1[OF lP]) simp
  show "byte (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) (S ! 0)
              (map2 G (map from_nat [Suc 0..<Suc t]) P)))"
    unfolding m by (rule xor_fold_byte) (use SB Gb in auto)
  have gF: "map (g8 \<circ> seq_to_word) (map (\<lambda>j. G (from_nat j) (P ! (j - 1))) [Suc 0..<Suc t])
          = map (\<lambda>j. g8 (seq_to_word (S ! j)) * x ^ j) [Suc 0..<Suc t]"
    unfolding map_map
  proof (rule map_cong[OF refl])
    fix j assume "j \<in> set [Suc 0..<Suc t]"
    then have j: "1 \<le> j" "j \<le> t" by auto
    have "Abs_gf8 (seq_to_word (P ! (j - 1))) = x ^ j" using Px j by (cases j) auto
    then show "(g8 \<circ> seq_to_word \<circ> (\<lambda>j. G (from_nat j) (P ! (j - 1)))) j = g8 (seq_to_word (S ! j)) * x ^ j"
      using Gg[OF j] by simp
  qed
  have "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) (S ! 0)
              (map2 G (map from_nat [Suc 0..<Suc t]) P)))
        = g8 (seq_to_word (S ! 0)) + (\<Sum>j\<in>{Suc 0..<Suc t}. g8 (seq_to_word (S ! j)) * x ^ j)"
    unfolding m xor_fold_g8 gF by (simp add: sum_set_upt_conv_sum_list_nat[symmetric])
  also have "\<dots> = (\<Sum>j\<le>t. g8 (seq_to_word (S ! j)) * x ^ j)"
  proof -
    have "{..t} = insert 0 {Suc 0..<Suc t}" by auto
    then show ?thesis by simp
  qed
  finally show "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) (S ! 0)
              (map2 G (map from_nat [Suc 0..<Suc t]) P)))
         = (\<Sum>j\<le>t. g8 (seq_to_word (S ! j)) * x ^ j)" .
qed

lemma gm_zext2: "g8 (seq_to_word (gm a (zext`{16,8} b))) = g8 (seq_to_word a) * Abs_gf8 (seq_to_word b)"
  by (simp add: gm_word g8_def word_seq_convs seq_to_word ucast_ucast_8 times_gf8.abs_eq)

lemma gm_g8: "g8 (seq_to_word (gm a z)) = g8 (seq_to_word a) * g8 (seq_to_word z)"
  by (simp add: gm_word g8_def ucast_ucast_8 times_gf8.abs_eq)

lemma byte_gm: "byte (seq_to_word (gm a b))"
  by (simp add: gm_word byte_ucast8)

theorem evalAt51:
  assumes T: "LEN('t::len) \<le> 32"
    and SB: "\<forall>j\<le>LEN('t). byte (seq_to_word (seq_to_list sig ! j))"
    and Px: "\<forall>j<LEN('t). Abs_gf8 (seq_to_word (seq_to_list pw ! j)) = x ^ Suc j"
  shows "byte (seq_to_word (evalAt`{'t} sig pw))"
    and "g8 (seq_to_word (evalAt`{'t} sig pw)) = (\<Sum>j\<le>LEN('t). g8 (seq_to_word (seq_to_list sig ! j)) * x ^ j)"
proof -
  have u: "\<And>j. j \<le> LEN('t) \<Longrightarrow> unat (seq_to_word (from_nat j :: (16, bool) seq)) = j"
    using T by (simp add: seq_to_word unat_of_nat)
  have nl: "\<And>j. j \<le> LEN('t) \<Longrightarrow> nth_list (seq_to_list sig) j = seq_to_list sig ! j" by simp
  show "byte (seq_to_word (evalAt`{'t} sig pw))"
    using T unfolding evalAt_def
    apply (simp add: w16t len_ge1 word_seq_convs seq_to_word)
    apply (simp add: seq_to_list len_ge1 del: upt_Suc)
    apply (rule eval_core(1)[where x = x])
         apply (simp_all add: SB Px byte_gm)
    apply (simp only: gm_g8)
    apply (simp add: u word_seq_convs seq_to_word g8_ucast8 from_nat_word unat_of_nat)
    done
  show "g8 (seq_to_word (evalAt`{'t} sig pw)) = (\<Sum>j\<le>LEN('t). g8 (seq_to_word (seq_to_list sig ! j)) * x ^ j)"
    using T unfolding evalAt_def
    apply (simp add: w16t len_ge1 word_seq_convs seq_to_word)
    apply (simp add: seq_to_list len_ge1 del: upt_Suc)
    apply (rule eval_core(2))
         apply (simp_all add: SB Px byte_gm)
    apply (simp only: gm_g8)
    apply (simp add: u word_seq_convs seq_to_word g8_ucast8 from_nat_word unat_of_nat)
    done
qed

lemma alpha_inv: "p < 255 \<Longrightarrow> alpha ^ (255 - p) = inverse (alpha ^ p)"
proof -
  assume p: "p < 255"
  have "alpha ^ (255 - p) * alpha ^ p = 1" using p alpha_255 by (simp add: power_add[symmetric])
  then show ?thesis using alpha_nz by (simp add: field_simps)
qed

theorem evalTable51:
  assumes N: "LEN('n1::len) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and i: "i < LEN('k)" and j: "j < LEN('t)"
  shows "Abs_gf8 (seq_to_word (seq_to_list (seq_to_list (evalTable`{'n1,'k,'t}) ! i) ! j))
       = inverse (alpha ^ (i + LEN('n1) - LEN('k))) ^ Suc j"
proof -
  define p where "p = i + LEN('n1) - LEN('k)"
  have p: "p < 255" using N K i by (simp add: p_def)
  have e1: "(0xFF - (word_of_nat i + (word_of_nat LEN('n1) - word_of_nat LEN('k))) :: 8 word) = word_of_nat (255 - p)"
    using K i p by (simp add: p_def of_nat_diff)
  have u1: "unat (word_of_nat (255 - p) :: 8 word) = 255 - p" using p by (simp only: unat_of_nat) simp
  have e2: "(ucast (take_bit 8 (ucast (word_of_nat j + 1 :: 16 word) :: (8 + 8) word)) :: 8 word) = word_of_nat (Suc j)"
  proof -
    have a: "(word_of_nat j + 1 :: 16 word) = word_of_nat (Suc j)" by simp
    have b: "(ucast (word_of_nat (Suc j) :: 16 word) :: 8 word) = word_of_nat (Suc j)"
      by (rule bit_word_eqI) (auto simp: bit_simps simp del: of_nat_Suc)
    show ?thesis by (simp only: drop8_16 a b)
  qed
  have u2: "unat (word_of_nat (Suc j) :: 8 word) = Suc j" using j T by (simp only: unat_of_nat) simp
  have "seq_to_word (seq_to_list (seq_to_list (evalTable`{'n1,'k,'t}) ! i) ! j)
      = gfpowb (gfpowb (Rep_gf8 alpha) (word_of_nat (255 - p))) (word_of_nat (Suc j))"
    using N K T i j unfolding evalTable_def
    apply (simp add: w16t len_ge1 Let_def)
    apply (simp add: seq_to_list len_ge1 word_seq_convs seq_to_word gfPow_gfpowb from_nat_word)
    apply (simp only: e1[symmetric] e2[symmetric] alpha_rep GF256B.gfAlpha_def)
    apply (simp add: word_seq_convs seq_to_word e2)
    done
  also have "\<dots> = Rep_gf8 ((alpha ^ (255 - p)) ^ Suc j)" by (simp only: gfpowb_pow u1 u2)
  finally have r: "seq_to_word (seq_to_list (seq_to_list (evalTable`{'n1,'k,'t}) ! i) ! j)
      = Rep_gf8 ((alpha ^ (255 - p)) ^ Suc j)" .
  show ?thesis unfolding p_def[symmetric] r Rep_gf8_inverse alpha_inv[OF p] ..
qed

lemma poly_le_sum: "degree (p :: gf8 poly) \<le> t \<Longrightarrow> poly p x = (\<Sum>j\<le>t. coeff p j * x ^ j)"
proof -
  assume d: "degree p \<le> t"
  have "poly p x = (\<Sum>j\<le>degree p. coeff p j * x ^ j)" by (simp add: poly_altdef)
  also have "\<dots> = (\<Sum>j\<le>t. coeff p j * x ^ j)"
    by (rule sum.mono_neutral_left) (use d in \<open>auto simp: coeff_eq_0\<close>)
  finally show ?thesis .
qed

theorem errpos51:
  fixes Lam :: "gf8 poly"
  assumes N: "LEN('n1::len) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and SG: "\<forall>j\<le>LEN('t). byte (seq_to_word (seq_to_list sig ! j)) \<and> g8 (seq_to_word (seq_to_list sig ! j)) = coeff Lam j"
    and dL: "degree Lam \<le> LEN('t)" and i: "i < LEN('k)"
  shows "seq_to_word (seq_to_list (errorPositions`{'n1,'k,'t} sig) ! i)
       = (if poly Lam (inverse (alpha ^ (i + LEN('n1) - LEN('k)))) = 0 then 1 else 0)"
proof -
  define x where "x = inverse (alpha ^ (i + LEN('n1) - LEN('k)))"
  define row where "row = seq_to_list (evalTable`{'n1,'k,'t}) ! i"
  have Px: "\<forall>j<LEN('t). Abs_gf8 (seq_to_word (seq_to_list row ! j)) = x ^ Suc j"
    using evalTable51[OF N K T i] by (simp add: row_def x_def)
  have SB: "\<forall>j\<le>LEN('t). byte (seq_to_word (seq_to_list sig ! j))" using SG by blast
  have b: "byte (seq_to_word (evalAt`{'t} sig row))" by (rule evalAt51(1)[OF T SB Px])
  have g: "g8 (seq_to_word (evalAt`{'t} sig row)) = poly Lam x"
    using evalAt51(2)[OF T SB Px] SG by (simp add: poly_le_sum[OF dL])
  have z: "(ucast (seq_to_word (evalAt`{'t} sig row)) :: 8 word) = 0 \<longleftrightarrow> poly Lam x = 0"
    using b g g8_eq0[OF b] by (metis byte_ucast ucast_0)
  have "seq_to_word (seq_to_list (errorPositions`{'n1,'k,'t} sig) ! i)
      = (if (ucast (seq_to_word (evalAt`{'t} sig row)) :: 8 word) = 0 then 1 else 0)"
    using N K T i unfolding errorPositions_def isZ_def row_def
    apply (simp add: w16t len_ge1)
    apply (simp add: seq_to_list word_seq_convs seq_to_word drop8_16)
    done
  then show ?thesis using z by (simp add: x_def)
qed

theorem errpos_decode51:
  fixes r :: "('n1::len, (8, bool) seq) seq" and cv :: "gf8 list"
  assumes N: "LEN('n1) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and lc: "length cv = LEN('n1)" and code: "\<And>i. i < 2 * LEN('t) \<Longrightarrow> poly (Poly cv) (alpha ^ (i + 1)) = 0"
    and nu: "card (errset (rsv r) cv) \<le> LEN('t)" and i: "i < LEN('k)"
  shows "seq_to_word (seq_to_list (errorPositions`{'n1,'k,'t} (bm`{'t} (syndromes`{'n1,'t} 0 r) 0)) ! i)
       = (if i + LEN('n1) - LEN('k) \<in> errset (rsv r) cv then 1 else 0)"
proof -
  define E where "E = errset (rsv r) cv"
  have E: "E \<subseteq> {..<LEN('n1)}" by (auto simp: E_def errset_def rsv_def)
  have fin: "finite E" using E finite_subset by blast
  have dL: "degree (locator alpha E) \<le> LEN('t)"
    using degree_locator[OF fin, of alpha] nu unfolding E_def by (rule le_trans)
  have SG: "\<forall>j\<le>LEN('t). byte (seq_to_word (seq_to_list (bm`{'t} (syndromes`{'n1,'t} 0 r) 0) ! j))
      \<and> g8 (seq_to_word (seq_to_list (bm`{'t} (syndromes`{'n1,'t} 0 r) 0) ! j)) = coeff (locator alpha E) j"
    using bm_syndromes51[OF N T lc code nu] by (simp add: E_def)
  have p: "i + LEN('n1) - LEN('k) < LEN('n1)" using i K by simp
  show ?thesis
    using locator_root_gf8[OF N E p] unfolding errpos51[OF N K T SG dL i] E_def by simp
qed

end
end
