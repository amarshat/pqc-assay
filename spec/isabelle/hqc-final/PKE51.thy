theory PKE51
  imports Noise51
begin

text \<open>HQC v5.1.0 PKE correctness at the model level: decrypting what pkeEnc51 (the definition
  encrypt51_<p>.saw proves hqc_pke_encrypt computes) produces gives the message back, when the codeword
  cs satisfies isRS and carries the message in its top k bytes, the vectors have degree below n, and at
  most t Reed-Muller blocks of the received word decode wrongly. pke51_hqc<p> takes the keygen identity
  s = x + h y as a hypothesis; pke51_kg_hqc<p> derives it from s = x ^ vmul y h, which keygen51_<p>.saw
  proves hqc_pke_keygen computes.\<close>

lemma Pl_lt_n: "degree P < n \<Longrightarrow> (P :: gf2 poly) mod (monom 1 n - 1) = P"
proof (cases "P = 0")
  case True then show ?thesis by simp
next
  case False
  assume d: "degree P < n"
  have n: "0 < n" using d by simp
  have "degree (monom (1 :: gf2) n - 1) = n"
    using n unfolding gf2_poly_minus by (subst degree_add_eq_left) (simp_all add: degree_monom_eq)
  then show ?thesis using d by (simp add: mod_poly_less)
qed

lemma deg_mod_lt: "0 < n \<Longrightarrow> degree ((P :: gf2 poly) mod (monom 1 n - 1)) < n \<or> P mod (monom 1 n - 1) = 0"
proof -
  assume n: "0 < n"
  have dN: "degree (monom (1 :: gf2) n - 1) = n"
    using n unfolding gf2_poly_minus by (subst degree_add_eq_left) (simp_all add: degree_monom_eq)
  have "monom (1 :: gf2) n - 1 \<noteq> 0" using dN n by auto
  then have "P mod (monom 1 n - 1) = 0 \<or> degree (P mod (monom 1 n - 1)) < degree (monom (1 :: gf2) n - 1)"
    using degree_mod_less'[of "monom 1 n - 1" P] by blast
  then show ?thesis using dN by auto
qed

context includes cryptol_syntax begin

lemma hi_bits:
  fixes s :: "('nw::len, (64, bool) seq) seq"
  assumes d: "degree (Pl (L s)) < 64 * (LEN('nw) - 1) + r" and r: "r \<le> 64"
  shows "shiftr (seq_to_word (nth_seq s (LEN('nw) - 1))) r = 0"
proof (rule bit_word_eqI)
  fix k assume k: "k < LENGTH(64)"
  have w: "seq_to_word (nth_seq s (LEN('nw) - 1)) = L s ! (LEN('nw) - 1)"
    by (simp add: L_def seq_to_list.nth_seq)
  show "bit (shiftr (seq_to_word (nth_seq s (LEN('nw) - 1))) r) k \<longleftrightarrow> bit (0 :: 64 word) k"
  proof (cases "r + k < 64")
    case False then show ?thesis by (auto simp: shiftr_def bit_drop_bit_eq dest!: bit_imp_le_length)
  next
    case True
    define j where "j = 64 * (LEN('nw) - 1) + (r + k)"
    have "coeff (Pl (L s)) j = 0" using d by (intro coeff_eq_0) (simp add: j_def)
    then have "\<not> bitsof (L s) j" by (simp add: coeff_Pl)
    moreover have "j div 64 = LEN('nw) - 1" "j mod 64 = r + k" using True by (simp_all add: j_def)
    ultimately have "\<not> bit (L s ! (LEN('nw) - 1)) (r + k)" by (simp add: bitsof_def)
    then show ?thesis using w by (simp add: shiftr_def bit_drop_bit_eq add.commute)
  qed
qed


lemma L_xor_ms:
  "L (map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b')) (zip_seq (x :: ('n::len, (64, bool) seq) seq) y))
   = map2 (XOR) (L x) (L y)"
  unfolding L_def
  by (rule nth_equalityI) (simp_all add: seq_to_list.map_seq seq_to_list.zip_seq s2w_xor2 case_prod_beta)

theorem pke51_hqc1:
  fixes r1 r2 e h s x y :: "(277, (64, bool) seq) seq" and cs :: "(46, (8, bool) seq) seq" and msg :: "(16, (8, bool) seq) seq"
  defines "uv \<equiv> pkeEnc51`{276,277} KM1.vmul (coerce_seq_len (rmEncode51`{46,3} cs)) r1 r2 e h s"
  defines "Nm \<equiv> monom (1 :: gf2) 17669 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 276)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{46,15} cs" and top: "drop 30 (seq_to_list cs) = seq_to_list msg"
    and kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod Nm"
    and dy: "degree (Pl (L y)) < 17669" and dr1: "degree (Pl (L r1)) < 17669"
    and dr2: "degree (Pl (L r2)) < 17669" and dh: "degree (Pl (L h)) < 17669"
    and de: "degree (Pl (L e)) < 17669"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list cs)) \<le> 15"
  shows "seq_to_list (pkeDec51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r)))
            KM1.vmul y (fst uv) (snd uv)) = seq_to_list msg"
proof -
  have Lu: "L (fst uv) = map2 (XOR) (L r1) (L (KM1.vmul r2 h))"
    unfolding uv_def pkeEnc51_def by (simp add: L_xor_ms)
  define R1 R2 H X E Y S Enc where "R1 = Pl (L r1)" and "R2 = Pl (L r2)" and "H = Pl (L h)"
    and "X = Pl (L x)" and "E = Pl (L e)" and "Y = Pl (L y)" and "S = Pl (L s)"
    and "Enc = Pl (L (coerce_seq_len (rmEncode51`{46,3} cs) :: (276, (64, bool) seq) seq))"
  have dS: "degree S < 17669 \<or> S = 0"
    using deg_mod_lt[of 17669 "X + H * Y"] kg by (simp add: S_def X_def H_def Y_def Nm_def)
  have dS': "degree (Pl (L s)) < 17669" using dS by (auto simp: S_def)
  have Lv: "L (snd uv) = map2 (XOR) (L (coerce_seq_len (rmEncode51`{46,3} cs) :: (276, (64, bool) seq) seq))
      (L (take'`{276,277 - 276,[64]} (coerce_seq_len (map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b'))
               (zip_seq (KM1.vmul r2 s) e)) :: (276 + (277 - 276), (64, bool) seq) seq)))"
    unfolding uv_def pkeEnc51_def by (simp add: L_xor_ms)
  have Pu: "Pl (L (fst uv)) = R1 + (R2 * H) mod Nm"
    unfolding Lu by (subst Pl_xor) (simp_all add: HQC_P1.vmul_correct[OF dr2 dh] R1_def R2_def H_def Nm_def)
  have Pv: "Pl (L (snd uv)) = Enc + ((R2 * S) mod Nm + E) mod Tm"
  proof -
    have t: "Pl (L (take'`{276,277 - 276,[64]} (coerce_seq_len (map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b'))
               (zip_seq (KM1.vmul r2 s) e)) :: (276 + (277 - 276), (64, bool) seq) seq)))
          = ((R2 * S) mod Nm + E) mod Tm"
      unfolding L_take Tm_def
      by (subst Pl_take_mod) (simp_all add: L_coerce L_xor_ms Pl_xor HQC_P1.vmul_correct[OF dr2 dS'] R2_def S_def E_def Nm_def)
    show ?thesis unfolding Lv by (subst Pl_xor) (simp_all add: t Enc_def)
  qed
  have R1n: "R1 mod Nm = R1" unfolding Nm_def R1_def by (rule Pl_lt_n[OF dr1])
  have En: "E mod Nm = E" unfolding Nm_def E_def by (rule Pl_lt_n[OF de])
  have U: "Pl (L (fst uv)) = (R1 + H * R2) mod Nm"
    unfolding Pu poly_mod_add_left R1n by (simp add: mult.commute)
  have du: "degree (Pl (L (fst uv))) < 17669"
  proof -
    have a: "degree ((R2 * H) mod Nm) < 17669 \<or> (R2 * H) mod Nm = 0"
      unfolding Nm_def by (rule deg_mod_lt) simp
    have b: "degree R1 < 17669" using dr1 by (simp add: R1_def)
    show ?thesis unfolding Pu using a b by (auto intro: degree_add_less)
  qed
  have dEnc: "Enc mod Tm = Enc" unfolding Enc_def Tm_def using Pl_mod_small[of "L (coerce_seq_len (rmEncode51`{46,3} cs) :: (276, (64, bool) seq) seq)"] by simp
  have Lc: "L (coerce_seq_len (rmEncode51`{46,3} cs) :: (276, (64, bool) seq) seq) = L (rmEncode51`{46,3} cs)"
    by (rule L_coerce) simp
  have V: "Pl (L (snd uv)) = (Pl (L (rmEncode51`{46,3} cs)) + ((Pl (L x) + Pl (L h) * Pl (L y)) mod Nm * Pl (L r2) + Pl (L e)) mod Nm) mod Tm"
  proof -
    have "((S * R2 + E) mod Nm) = (R2 * S) mod Nm + E" by (simp add: poly_mod_add_left En mult.commute)
    then have "(Enc + (S * R2 + E) mod Nm) mod Tm = Enc + ((R2 * S) mod Nm + E) mod Tm"
      by (simp add: poly_mod_add_left dEnc)
    then show ?thesis unfolding Pv using kg by (simp add: S_def X_def H_def Y_def R2_def E_def Enc_def Lc)
  qed
  have d: "seq_to_list (pkeDec51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r)))
            KM1.vmul y (fst uv) (snd uv)) = drop 30 (seq_to_list cs)"
    by (rule decrypt51_pke_hqc1[OF dy du rs U[unfolded R1_def H_def R2_def Nm_def] V[unfolded Nm_def Tm_def] nb[unfolded En_def Nm_def Tm_def]])
  show ?thesis using d top by simp
qed

theorem pke51_hqc3:
  fixes r1 r2 e h s x y :: "(561, (64, bool) seq) seq" and cs :: "(56, (8, bool) seq) seq" and msg :: "(24, (8, bool) seq) seq"
  defines "uv \<equiv> pkeEnc51`{560,561} KM3.vmul (coerce_seq_len (rmEncode51`{56,5} cs)) r1 r2 e h s"
  defines "Nm \<equiv> monom (1 :: gf2) 35851 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 560)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{56,16} cs" and top: "drop 32 (seq_to_list cs) = seq_to_list msg"
    and kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod Nm"
    and dy: "degree (Pl (L y)) < 35851" and dr1: "degree (Pl (L r1)) < 35851"
    and dr2: "degree (Pl (L r2)) < 35851" and dh: "degree (Pl (L h)) < 35851"
    and de: "degree (Pl (L e)) < 35851"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list cs)) \<le> 16"
  shows "seq_to_list (pkeDec51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r)))
            KM3.vmul y (fst uv) (snd uv)) = seq_to_list msg"
proof -
  have Lu: "L (fst uv) = map2 (XOR) (L r1) (L (KM3.vmul r2 h))"
    unfolding uv_def pkeEnc51_def by (simp add: L_xor_ms)
  define R1 R2 H X E Y S Enc where "R1 = Pl (L r1)" and "R2 = Pl (L r2)" and "H = Pl (L h)"
    and "X = Pl (L x)" and "E = Pl (L e)" and "Y = Pl (L y)" and "S = Pl (L s)"
    and "Enc = Pl (L (coerce_seq_len (rmEncode51`{56,5} cs) :: (560, (64, bool) seq) seq))"
  have dS: "degree S < 35851 \<or> S = 0"
    using deg_mod_lt[of 35851 "X + H * Y"] kg by (simp add: S_def X_def H_def Y_def Nm_def)
  have dS': "degree (Pl (L s)) < 35851" using dS by (auto simp: S_def)
  have Lv: "L (snd uv) = map2 (XOR) (L (coerce_seq_len (rmEncode51`{56,5} cs) :: (560, (64, bool) seq) seq))
      (L (take'`{560,561 - 560,[64]} (coerce_seq_len (map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b'))
               (zip_seq (KM3.vmul r2 s) e)) :: (560 + (561 - 560), (64, bool) seq) seq)))"
    unfolding uv_def pkeEnc51_def by (simp add: L_xor_ms)
  have Pu: "Pl (L (fst uv)) = R1 + (R2 * H) mod Nm"
    unfolding Lu by (subst Pl_xor) (simp_all add: HQC_P3.vmul_correct[OF dr2 dh] R1_def R2_def H_def Nm_def)
  have Pv: "Pl (L (snd uv)) = Enc + ((R2 * S) mod Nm + E) mod Tm"
  proof -
    have t: "Pl (L (take'`{560,561 - 560,[64]} (coerce_seq_len (map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b'))
               (zip_seq (KM3.vmul r2 s) e)) :: (560 + (561 - 560), (64, bool) seq) seq)))
          = ((R2 * S) mod Nm + E) mod Tm"
      unfolding L_take Tm_def
      by (subst Pl_take_mod) (simp_all add: L_coerce L_xor_ms Pl_xor HQC_P3.vmul_correct[OF dr2 dS'] R2_def S_def E_def Nm_def)
    show ?thesis unfolding Lv by (subst Pl_xor) (simp_all add: t Enc_def)
  qed
  have R1n: "R1 mod Nm = R1" unfolding Nm_def R1_def by (rule Pl_lt_n[OF dr1])
  have En: "E mod Nm = E" unfolding Nm_def E_def by (rule Pl_lt_n[OF de])
  have U: "Pl (L (fst uv)) = (R1 + H * R2) mod Nm"
    unfolding Pu poly_mod_add_left R1n by (simp add: mult.commute)
  have du: "degree (Pl (L (fst uv))) < 35851"
  proof -
    have a: "degree ((R2 * H) mod Nm) < 35851 \<or> (R2 * H) mod Nm = 0"
      unfolding Nm_def by (rule deg_mod_lt) simp
    have b: "degree R1 < 35851" using dr1 by (simp add: R1_def)
    show ?thesis unfolding Pu using a b by (auto intro: degree_add_less)
  qed
  have dEnc: "Enc mod Tm = Enc" unfolding Enc_def Tm_def using Pl_mod_small[of "L (coerce_seq_len (rmEncode51`{56,5} cs) :: (560, (64, bool) seq) seq)"] by simp
  have Lc: "L (coerce_seq_len (rmEncode51`{56,5} cs) :: (560, (64, bool) seq) seq) = L (rmEncode51`{56,5} cs)"
    by (rule L_coerce) simp
  have V: "Pl (L (snd uv)) = (Pl (L (rmEncode51`{56,5} cs)) + ((Pl (L x) + Pl (L h) * Pl (L y)) mod Nm * Pl (L r2) + Pl (L e)) mod Nm) mod Tm"
  proof -
    have "((S * R2 + E) mod Nm) = (R2 * S) mod Nm + E" by (simp add: poly_mod_add_left En mult.commute)
    then have "(Enc + (S * R2 + E) mod Nm) mod Tm = Enc + ((R2 * S) mod Nm + E) mod Tm"
      by (simp add: poly_mod_add_left dEnc)
    then show ?thesis unfolding Pv using kg by (simp add: S_def X_def H_def Y_def R2_def E_def Enc_def Lc)
  qed
  have d: "seq_to_list (pkeDec51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r)))
            KM3.vmul y (fst uv) (snd uv)) = drop 32 (seq_to_list cs)"
    by (rule decrypt51_pke_hqc3[OF dy du rs U[unfolded R1_def H_def R2_def Nm_def] V[unfolded Nm_def Tm_def] nb[unfolded En_def Nm_def Tm_def]])
  show ?thesis using d top by simp
qed

theorem pke51_hqc5:
  fixes r1 r2 e h s x y :: "(901, (64, bool) seq) seq" and cs :: "(90, (8, bool) seq) seq" and msg :: "(32, (8, bool) seq) seq"
  defines "uv \<equiv> pkeEnc51`{900,901} KM5.vmul (coerce_seq_len (rmEncode51`{90,5} cs)) r1 r2 e h s"
  defines "Nm \<equiv> monom (1 :: gf2) 57637 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 900)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{90,29} cs" and top: "drop 58 (seq_to_list cs) = seq_to_list msg"
    and kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod Nm"
    and dy: "degree (Pl (L y)) < 57637" and dr1: "degree (Pl (L r1)) < 57637"
    and dr2: "degree (Pl (L r2)) < 57637" and dh: "degree (Pl (L h)) < 57637"
    and de: "degree (Pl (L e)) < 57637"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list cs)) \<le> 29"
  shows "seq_to_list (pkeDec51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r)))
            KM5.vmul y (fst uv) (snd uv)) = seq_to_list msg"
proof -
  have Lu: "L (fst uv) = map2 (XOR) (L r1) (L (KM5.vmul r2 h))"
    unfolding uv_def pkeEnc51_def by (simp add: L_xor_ms)
  define R1 R2 H X E Y S Enc where "R1 = Pl (L r1)" and "R2 = Pl (L r2)" and "H = Pl (L h)"
    and "X = Pl (L x)" and "E = Pl (L e)" and "Y = Pl (L y)" and "S = Pl (L s)"
    and "Enc = Pl (L (coerce_seq_len (rmEncode51`{90,5} cs) :: (900, (64, bool) seq) seq))"
  have dS: "degree S < 57637 \<or> S = 0"
    using deg_mod_lt[of 57637 "X + H * Y"] kg by (simp add: S_def X_def H_def Y_def Nm_def)
  have dS': "degree (Pl (L s)) < 57637" using dS by (auto simp: S_def)
  have Lv: "L (snd uv) = map2 (XOR) (L (coerce_seq_len (rmEncode51`{90,5} cs) :: (900, (64, bool) seq) seq))
      (L (take'`{900,901 - 900,[64]} (coerce_seq_len (map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b'))
               (zip_seq (KM5.vmul r2 s) e)) :: (900 + (901 - 900), (64, bool) seq) seq)))"
    unfolding uv_def pkeEnc51_def by (simp add: L_xor_ms)
  have Pu: "Pl (L (fst uv)) = R1 + (R2 * H) mod Nm"
    unfolding Lu by (subst Pl_xor) (simp_all add: HQC_P5.vmul_correct[OF dr2 dh] R1_def R2_def H_def Nm_def)
  have Pv: "Pl (L (snd uv)) = Enc + ((R2 * S) mod Nm + E) mod Tm"
  proof -
    have t: "Pl (L (take'`{900,901 - 900,[64]} (coerce_seq_len (map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b'))
               (zip_seq (KM5.vmul r2 s) e)) :: (900 + (901 - 900), (64, bool) seq) seq)))
          = ((R2 * S) mod Nm + E) mod Tm"
      unfolding L_take Tm_def
      by (subst Pl_take_mod) (simp_all add: L_coerce L_xor_ms Pl_xor HQC_P5.vmul_correct[OF dr2 dS'] R2_def S_def E_def Nm_def)
    show ?thesis unfolding Lv by (subst Pl_xor) (simp_all add: t Enc_def)
  qed
  have R1n: "R1 mod Nm = R1" unfolding Nm_def R1_def by (rule Pl_lt_n[OF dr1])
  have En: "E mod Nm = E" unfolding Nm_def E_def by (rule Pl_lt_n[OF de])
  have U: "Pl (L (fst uv)) = (R1 + H * R2) mod Nm"
    unfolding Pu poly_mod_add_left R1n by (simp add: mult.commute)
  have du: "degree (Pl (L (fst uv))) < 57637"
  proof -
    have a: "degree ((R2 * H) mod Nm) < 57637 \<or> (R2 * H) mod Nm = 0"
      unfolding Nm_def by (rule deg_mod_lt) simp
    have b: "degree R1 < 57637" using dr1 by (simp add: R1_def)
    show ?thesis unfolding Pu using a b by (auto intro: degree_add_less)
  qed
  have dEnc: "Enc mod Tm = Enc" unfolding Enc_def Tm_def using Pl_mod_small[of "L (coerce_seq_len (rmEncode51`{90,5} cs) :: (900, (64, bool) seq) seq)"] by simp
  have Lc: "L (coerce_seq_len (rmEncode51`{90,5} cs) :: (900, (64, bool) seq) seq) = L (rmEncode51`{90,5} cs)"
    by (rule L_coerce) simp
  have V: "Pl (L (snd uv)) = (Pl (L (rmEncode51`{90,5} cs)) + ((Pl (L x) + Pl (L h) * Pl (L y)) mod Nm * Pl (L r2) + Pl (L e)) mod Nm) mod Tm"
  proof -
    have "((S * R2 + E) mod Nm) = (R2 * S) mod Nm + E" by (simp add: poly_mod_add_left En mult.commute)
    then have "(Enc + (S * R2 + E) mod Nm) mod Tm = Enc + ((R2 * S) mod Nm + E) mod Tm"
      by (simp add: poly_mod_add_left dEnc)
    then show ?thesis unfolding Pv using kg by (simp add: S_def X_def H_def Y_def R2_def E_def Enc_def Lc)
  qed
  have d: "seq_to_list (pkeDec51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r)))
            KM5.vmul y (fst uv) (snd uv)) = drop 58 (seq_to_list cs)"
    by (rule decrypt51_pke_hqc5[OF dy du rs U[unfolded R1_def H_def R2_def Nm_def] V[unfolded Nm_def Tm_def] nb[unfolded En_def Nm_def Tm_def]])
  show ?thesis using d top by simp
qed

text \<open>Keygen (keygen51_1.saw proves hqc_pke_keygen writes s = x + vmul y h): the keygen identity and the
  degree bound of s follow from deg x, y, h < n.\<close>

theorem kg51_hqc1:
  fixes h x y :: "(277, (64, bool) seq) seq"
  defines "s \<equiv> map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b')) (zip_seq x (KM1.vmul y h))"
  assumes dx: "degree (Pl (L x)) < 17669" and dy: "degree (Pl (L y)) < 17669" and dh: "degree (Pl (L h)) < 17669"
  shows "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 17669 - 1)" and "degree (Pl (L s)) < 17669"
proof -
  have Ls: "L s = map2 (XOR) (L x) (L (KM1.vmul y h))" unfolding s_def by (rule L_xor_ms)
  have "Pl (L s) = Pl (L x) + Pl (L (KM1.vmul y h))" unfolding Ls by (subst Pl_xor) simp_all
  also have "\<dots> = Pl (L x) + (Pl (L y) * Pl (L h)) mod (monom 1 17669 - 1)" by (simp add: HQC_P1.vmul_correct[OF dy dh])
  also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 17669 - 1)"
    by (simp add: poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
  finally show kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 17669 - 1)" .
  show "degree (Pl (L s)) < 17669" using deg_mod_lt[of 17669 "Pl (L x) + Pl (L h) * Pl (L y)"] kg by auto
qed

theorem pke51_kg_hqc1:
  fixes r1 r2 e h x y :: "(277, (64, bool) seq) seq" and cs :: "(46, (8, bool) seq) seq" and msg :: "(16, (8, bool) seq) seq"
  defines "s \<equiv> map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b')) (zip_seq x (KM1.vmul y h))"
  defines "uv \<equiv> pkeEnc51`{276,277} KM1.vmul (coerce_seq_len (rmEncode51`{46,3} cs)) r1 r2 e h s"
  defines "Nm \<equiv> monom (1 :: gf2) 17669 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 276)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{46,15} cs" and top: "drop 30 (seq_to_list cs) = seq_to_list msg"
    and dx: "degree (Pl (L x)) < 17669"
    and dy: "degree (Pl (L y)) < 17669" and dr1: "degree (Pl (L r1)) < 17669"
    and dr2: "degree (Pl (L r2)) < 17669" and dh: "degree (Pl (L h)) < 17669"
    and de: "degree (Pl (L e)) < 17669"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list cs)) \<le> 15"
  shows "seq_to_list (pkeDec51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r)))
            KM1.vmul y (fst uv) (snd uv)) = seq_to_list msg"
proof -
  have kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 17669 - 1)"
    unfolding s_def by (rule kg51_hqc1(1)[OF dx dy dh])
  show ?thesis using rs top kg dy dr1 dr2 dh de nb unfolding uv_def Nm_def Tm_def En_def by (rule pke51_hqc1)
qed

text \<open>Keygen (keygen51_3.saw proves hqc_pke_keygen writes s = x + vmul y h): the keygen identity and the
  degree bound of s follow from deg x, y, h < n.\<close>

theorem kg51_hqc3:
  fixes h x y :: "(561, (64, bool) seq) seq"
  defines "s \<equiv> map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b')) (zip_seq x (KM3.vmul y h))"
  assumes dx: "degree (Pl (L x)) < 35851" and dy: "degree (Pl (L y)) < 35851" and dh: "degree (Pl (L h)) < 35851"
  shows "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 35851 - 1)" and "degree (Pl (L s)) < 35851"
proof -
  have Ls: "L s = map2 (XOR) (L x) (L (KM3.vmul y h))" unfolding s_def by (rule L_xor_ms)
  have "Pl (L s) = Pl (L x) + Pl (L (KM3.vmul y h))" unfolding Ls by (subst Pl_xor) simp_all
  also have "\<dots> = Pl (L x) + (Pl (L y) * Pl (L h)) mod (monom 1 35851 - 1)" by (simp add: HQC_P3.vmul_correct[OF dy dh])
  also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 35851 - 1)"
    by (simp add: poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
  finally show kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 35851 - 1)" .
  show "degree (Pl (L s)) < 35851" using deg_mod_lt[of 35851 "Pl (L x) + Pl (L h) * Pl (L y)"] kg by auto
qed

theorem pke51_kg_hqc3:
  fixes r1 r2 e h x y :: "(561, (64, bool) seq) seq" and cs :: "(56, (8, bool) seq) seq" and msg :: "(24, (8, bool) seq) seq"
  defines "s \<equiv> map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b')) (zip_seq x (KM3.vmul y h))"
  defines "uv \<equiv> pkeEnc51`{560,561} KM3.vmul (coerce_seq_len (rmEncode51`{56,5} cs)) r1 r2 e h s"
  defines "Nm \<equiv> monom (1 :: gf2) 35851 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 560)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{56,16} cs" and top: "drop 32 (seq_to_list cs) = seq_to_list msg"
    and dx: "degree (Pl (L x)) < 35851"
    and dy: "degree (Pl (L y)) < 35851" and dr1: "degree (Pl (L r1)) < 35851"
    and dr2: "degree (Pl (L r2)) < 35851" and dh: "degree (Pl (L h)) < 35851"
    and de: "degree (Pl (L e)) < 35851"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list cs)) \<le> 16"
  shows "seq_to_list (pkeDec51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r)))
            KM3.vmul y (fst uv) (snd uv)) = seq_to_list msg"
proof -
  have kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 35851 - 1)"
    unfolding s_def by (rule kg51_hqc3(1)[OF dx dy dh])
  show ?thesis using rs top kg dy dr1 dr2 dh de nb unfolding uv_def Nm_def Tm_def En_def by (rule pke51_hqc3)
qed

text \<open>Keygen (keygen51_5.saw proves hqc_pke_keygen writes s = x + vmul y h): the keygen identity and the
  degree bound of s follow from deg x, y, h < n.\<close>

theorem kg51_hqc5:
  fixes h x y :: "(901, (64, bool) seq) seq"
  defines "s \<equiv> map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b')) (zip_seq x (KM5.vmul y h))"
  assumes dx: "degree (Pl (L x)) < 57637" and dy: "degree (Pl (L y)) < 57637" and dh: "degree (Pl (L h)) < 57637"
  shows "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 57637 - 1)" and "degree (Pl (L s)) < 57637"
proof -
  have Ls: "L s = map2 (XOR) (L x) (L (KM5.vmul y h))" unfolding s_def by (rule L_xor_ms)
  have "Pl (L s) = Pl (L x) + Pl (L (KM5.vmul y h))" unfolding Ls by (subst Pl_xor) simp_all
  also have "\<dots> = Pl (L x) + (Pl (L y) * Pl (L h)) mod (monom 1 57637 - 1)" by (simp add: HQC_P5.vmul_correct[OF dy dh])
  also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 57637 - 1)"
    by (simp add: poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
  finally show kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 57637 - 1)" .
  show "degree (Pl (L s)) < 57637" using deg_mod_lt[of 57637 "Pl (L x) + Pl (L h) * Pl (L y)"] kg by auto
qed

theorem pke51_kg_hqc5:
  fixes r1 r2 e h x y :: "(901, (64, bool) seq) seq" and cs :: "(90, (8, bool) seq) seq" and msg :: "(32, (8, bool) seq) seq"
  defines "s \<equiv> map_seq (\<lambda>(a', b'). map_seq (\<lambda>(a', b'). a' = (\<not> b')) (zip_seq a' b')) (zip_seq x (KM5.vmul y h))"
  defines "uv \<equiv> pkeEnc51`{900,901} KM5.vmul (coerce_seq_len (rmEncode51`{90,5} cs)) r1 r2 e h s"
  defines "Nm \<equiv> monom (1 :: gf2) 57637 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 900)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{90,29} cs" and top: "drop 58 (seq_to_list cs) = seq_to_list msg"
    and dx: "degree (Pl (L x)) < 57637"
    and dy: "degree (Pl (L y)) < 57637" and dr1: "degree (Pl (L r1)) < 57637"
    and dr2: "degree (Pl (L r2)) < 57637" and dh: "degree (Pl (L h)) < 57637"
    and de: "degree (Pl (L e)) < 57637"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list cs)) \<le> 29"
  shows "seq_to_list (pkeDec51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r)))
            KM5.vmul y (fst uv) (snd uv)) = seq_to_list msg"
proof -
  have kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 57637 - 1)"
    unfolding s_def by (rule kg51_hqc5(1)[OF dx dy dh])
  show ?thesis using rs top kg dy dr1 dr2 dh de nb unfolding uv_def Nm_def Tm_def En_def by (rule pke51_hqc5)
qed

text \<open>roundtrip51_1.saw proves the C keygen, encrypt and decrypt called in sequence compute
  rtS51 ... (serS51 (x ^ vmul y h)) over the SHAKE256 terms, and the byte lemma serS51 S = S under
  hiZero51 S (hypothesis ser below). hi51_hqc1 gives hiZero51 from the degree bounds, and
  rt51_hqc1 that the round trip returns the message.\<close>

theorem hi51_hqc1:
  fixes h x y :: "(277, (64, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 17669" and dy: "degree (Pl (L y)) < 17669" and dh: "degree (Pl (L h)) < 17669"
  shows "hiZero51`{277,5} (logic_class.xor x (KM1.vmul y h))"
proof -
  define s where "s = logic_class.xor x (KM1.vmul y h)"
  have "Pl (L s) = Pl (L x) + Pl (L (KM1.vmul y h))" unfolding s_def L_xor by (subst Pl_xor) simp_all
  also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 17669 - 1)"
    by (simp add: HQC_P1.vmul_correct[OF dy dh] poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
  finally have "degree (Pl (L s)) < 17669" using deg_mod_lt[of 17669 "Pl (L x) + Pl (L h) * Pl (L y)"] by auto
  then have "shiftr (seq_to_word (nth_seq s 276)) 5 = 0" using hi_bits[of s 5] by simp
  then show ?thesis unfolding s_def[symmetric] hiZero51_def by (simp add: word_seq_convs right_shift_def number_def)
qed

theorem rt51_hqc1:
  fixes r1 r2 e h x y :: "(277, (64, bool) seq) seq" and cs :: "(46, (8, bool) seq) seq" and msg :: "(16, (8, bool) seq) seq"
  defines "Nm \<equiv> monom (1 :: gf2) 17669 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 276)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{46,15} cs" and top: "drop 30 (seq_to_list cs) = seq_to_list msg"
    and dx: "degree (Pl (L x)) < 17669"
    and dy: "degree (Pl (L y)) < 17669" and dr1: "degree (Pl (L r1)) < 17669"
    and dr2: "degree (Pl (L r2)) < 17669" and dh: "degree (Pl (L h)) < 17669"
    and de: "degree (Pl (L e)) < 17669"
    and ser: "\<And>S. hiZero51`{277,5} S \<Longrightarrow> serS51`{277,2209} S = S"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list cs)) \<le> 15"
  shows "seq_to_list (rtS51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r)))
            KM1.vmul (coerce_seq_len (rmEncode51`{46,3} cs)) y h r1 r2 e (serS51`{277,2209} (logic_class.xor x (KM1.vmul y h)))) = seq_to_list msg"
proof -
  define s where "s = logic_class.xor x (KM1.vmul y h)"
  have kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 17669 - 1)"
  proof -
    have "Pl (L s) = Pl (L x) + Pl (L (KM1.vmul y h))" unfolding s_def L_xor by (subst Pl_xor) simp_all
    also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 17669 - 1)"
      by (simp add: HQC_P1.vmul_correct[OF dy dh] poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
    finally show ?thesis .
  qed
  have rt: "rtS51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r)))
            KM1.vmul (coerce_seq_len (rmEncode51`{46,3} cs)) y h r1 r2 e (serS51`{277,2209} s)
      = pkeDec51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r))) KM1.vmul y
          (fst (pkeEnc51`{276,277} KM1.vmul (coerce_seq_len (rmEncode51`{46,3} cs)) r1 r2 e h s))
          (snd (pkeEnc51`{276,277} KM1.vmul (coerce_seq_len (rmEncode51`{46,3} cs)) r1 r2 e h s))"
    unfolding rtS51_def ser[OF hi51_hqc1[OF dx dy dh, folded s_def]] by (simp add: Let_def case_prod_beta)
  show ?thesis unfolding s_def[symmetric] rt using rs top kg dy dr1 dr2 dh de nb unfolding Nm_def Tm_def En_def by (rule pke51_hqc1)
qed

text \<open>roundtrip51_3.saw proves the C keygen, encrypt and decrypt called in sequence compute
  rtS51 ... (serS51 (x ^ vmul y h)) over the SHAKE256 terms, and the byte lemma serS51 S = S under
  hiZero51 S (hypothesis ser below). hi51_hqc3 gives hiZero51 from the degree bounds, and
  rt51_hqc3 that the round trip returns the message.\<close>

theorem hi51_hqc3:
  fixes h x y :: "(561, (64, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 35851" and dy: "degree (Pl (L y)) < 35851" and dh: "degree (Pl (L h)) < 35851"
  shows "hiZero51`{561,11} (logic_class.xor x (KM3.vmul y h))"
proof -
  define s where "s = logic_class.xor x (KM3.vmul y h)"
  have "Pl (L s) = Pl (L x) + Pl (L (KM3.vmul y h))" unfolding s_def L_xor by (subst Pl_xor) simp_all
  also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 35851 - 1)"
    by (simp add: HQC_P3.vmul_correct[OF dy dh] poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
  finally have "degree (Pl (L s)) < 35851" using deg_mod_lt[of 35851 "Pl (L x) + Pl (L h) * Pl (L y)"] by auto
  then have "shiftr (seq_to_word (nth_seq s 560)) 11 = 0" using hi_bits[of s 11] by simp
  then show ?thesis unfolding s_def[symmetric] hiZero51_def by (simp add: word_seq_convs right_shift_def number_def)
qed

theorem rt51_hqc3:
  fixes r1 r2 e h x y :: "(561, (64, bool) seq) seq" and cs :: "(56, (8, bool) seq) seq" and msg :: "(24, (8, bool) seq) seq"
  defines "Nm \<equiv> monom (1 :: gf2) 35851 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 560)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{56,16} cs" and top: "drop 32 (seq_to_list cs) = seq_to_list msg"
    and dx: "degree (Pl (L x)) < 35851"
    and dy: "degree (Pl (L y)) < 35851" and dr1: "degree (Pl (L r1)) < 35851"
    and dr2: "degree (Pl (L r2)) < 35851" and dh: "degree (Pl (L h)) < 35851"
    and de: "degree (Pl (L e)) < 35851"
    and ser: "\<And>S. hiZero51`{561,11} S \<Longrightarrow> serS51`{561,4482} S = S"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list cs)) \<le> 16"
  shows "seq_to_list (rtS51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r)))
            KM3.vmul (coerce_seq_len (rmEncode51`{56,5} cs)) y h r1 r2 e (serS51`{561,4482} (logic_class.xor x (KM3.vmul y h)))) = seq_to_list msg"
proof -
  define s where "s = logic_class.xor x (KM3.vmul y h)"
  have kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 35851 - 1)"
  proof -
    have "Pl (L s) = Pl (L x) + Pl (L (KM3.vmul y h))" unfolding s_def L_xor by (subst Pl_xor) simp_all
    also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 35851 - 1)"
      by (simp add: HQC_P3.vmul_correct[OF dy dh] poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
    finally show ?thesis .
  qed
  have rt: "rtS51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r)))
            KM3.vmul (coerce_seq_len (rmEncode51`{56,5} cs)) y h r1 r2 e (serS51`{561,4482} s)
      = pkeDec51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r))) KM3.vmul y
          (fst (pkeEnc51`{560,561} KM3.vmul (coerce_seq_len (rmEncode51`{56,5} cs)) r1 r2 e h s))
          (snd (pkeEnc51`{560,561} KM3.vmul (coerce_seq_len (rmEncode51`{56,5} cs)) r1 r2 e h s))"
    unfolding rtS51_def ser[OF hi51_hqc3[OF dx dy dh, folded s_def]] by (simp add: Let_def case_prod_beta)
  show ?thesis unfolding s_def[symmetric] rt using rs top kg dy dr1 dr2 dh de nb unfolding Nm_def Tm_def En_def by (rule pke51_hqc3)
qed

text \<open>roundtrip51_5.saw proves the C keygen, encrypt and decrypt called in sequence compute
  rtS51 ... (serS51 (x ^ vmul y h)) over the SHAKE256 terms, and the byte lemma serS51 S = S under
  hiZero51 S (hypothesis ser below). hi51_hqc5 gives hiZero51 from the degree bounds, and
  rt51_hqc5 that the round trip returns the message.\<close>

theorem hi51_hqc5:
  fixes h x y :: "(901, (64, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 57637" and dy: "degree (Pl (L y)) < 57637" and dh: "degree (Pl (L h)) < 57637"
  shows "hiZero51`{901,37} (logic_class.xor x (KM5.vmul y h))"
proof -
  define s where "s = logic_class.xor x (KM5.vmul y h)"
  have "Pl (L s) = Pl (L x) + Pl (L (KM5.vmul y h))" unfolding s_def L_xor by (subst Pl_xor) simp_all
  also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 57637 - 1)"
    by (simp add: HQC_P5.vmul_correct[OF dy dh] poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
  finally have "degree (Pl (L s)) < 57637" using deg_mod_lt[of 57637 "Pl (L x) + Pl (L h) * Pl (L y)"] by auto
  then have "shiftr (seq_to_word (nth_seq s 900)) 37 = 0" using hi_bits[of s 37] by simp
  then show ?thesis unfolding s_def[symmetric] hiZero51_def by (simp add: word_seq_convs right_shift_def number_def)
qed

theorem rt51_hqc5:
  fixes r1 r2 e h x y :: "(901, (64, bool) seq) seq" and cs :: "(90, (8, bool) seq) seq" and msg :: "(32, (8, bool) seq) seq"
  defines "Nm \<equiv> monom (1 :: gf2) 57637 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 900)"
  defines "En \<equiv> ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod Nm) mod Tm"
  assumes rs: "isRS`{90,29} cs" and top: "drop 58 (seq_to_list cs) = seq_to_list msg"
    and dx: "degree (Pl (L x)) < 57637"
    and dy: "degree (Pl (L y)) < 57637" and dr1: "degree (Pl (L r1)) < 57637"
    and dr2: "degree (Pl (L r2)) < 57637" and dh: "degree (Pl (L h)) < 57637"
    and de: "degree (Pl (L e)) < 57637"
    and ser: "\<And>S. hiZero51`{901,37} S \<Longrightarrow> serS51`{901,7205} S = S"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list cs)) \<le> 29"
  shows "seq_to_list (rtS51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r)))
            KM5.vmul (coerce_seq_len (rmEncode51`{90,5} cs)) y h r1 r2 e (serS51`{901,7205} (logic_class.xor x (KM5.vmul y h)))) = seq_to_list msg"
proof -
  define s where "s = logic_class.xor x (KM5.vmul y h)"
  have kg: "Pl (L s) = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 57637 - 1)"
  proof -
    have "Pl (L s) = Pl (L x) + Pl (L (KM5.vmul y h))" unfolding s_def L_xor by (subst Pl_xor) simp_all
    also have "\<dots> = (Pl (L x) + Pl (L h) * Pl (L y)) mod (monom 1 57637 - 1)"
      by (simp add: HQC_P5.vmul_correct[OF dy dh] poly_mod_add_left Pl_lt_n[OF dx] mult.commute)
    finally show ?thesis .
  qed
  have rt: "rtS51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r)))
            KM5.vmul (coerce_seq_len (rmEncode51`{90,5} cs)) y h r1 r2 e (serS51`{901,7205} s)
      = pkeDec51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r))) KM5.vmul y
          (fst (pkeEnc51`{900,901} KM5.vmul (coerce_seq_len (rmEncode51`{90,5} cs)) r1 r2 e h s))
          (snd (pkeEnc51`{900,901} KM5.vmul (coerce_seq_len (rmEncode51`{90,5} cs)) r1 r2 e h s))"
    unfolding rtS51_def ser[OF hi51_hqc5[OF dx dy dh, folded s_def]] by (simp add: Let_def case_prod_beta)
  show ?thesis unfolding s_def[symmetric] rt using rs top kg dy dr1 dr2 dh de nb unfolding Nm_def Tm_def En_def by (rule pke51_hqc5)
qed

end

end
