theory RSEnc51_Correct
  imports RSEnc51 Decode51_Full
begin

text \<open>The lifted encoder rsEnc51 (model/cryptol/hqc51/RSEnc51.cry, the model encrypt51_<p>.saw proves
  reed_solomon_encode equal to) writes a Reed-Solomon codeword: for the generator rsGen51_<p> of each
  parameter set, rsEnc51 rsGen51_<p> msg has the roots alpha^1 .. alpha^2t (isRS) and msg in its top k
  bytes. The register update is one step of division by the generator g (step_poly), so g divides
  parity + X^r msg (fold_inv, enc_dvd); the 2t roots of g are checked by evaluation in GF(2^8) without
  the code generator.\<close>

definition stepL :: "gf8 list \<Rightarrow> nat \<Rightarrow> gf8 list \<Rightarrow> gf8 \<Rightarrow> gf8 list" where
  "stepL gl r pl mm = (let gt = mm + pl ! (r - 1) in (gt * gl ! 0) # map (\<lambda>j. pl ! j + gt * gl ! Suc j) [0..<r - 1])"

lemma length_stepL: "r \<ge> 1 \<Longrightarrow> length (stepL gl r pl mm) = r"
  by (simp add: stepL_def Let_def)

lemma char2: "(a :: gf8) + a = 0" by (rule RSDec51_Correct.gf8_add_self)

lemma coeff_Poly_nd: "coeff (Poly xs) n = (if n < length xs then xs ! n else 0)"
  by (simp add: nth_default_def)

lemma step_poly:
  assumes r: "r \<ge> 1" and lp: "length pl = r" and lg: "length gl = Suc r" and mon: "gl ! r = 1"
  shows "Poly (stepL gl r pl mm) = pCons 0 (Poly pl) + monom mm r + smult (mm + pl ! (r - 1)) (Poly gl)"
proof (rule poly_eqI)
  fix i
  define gt where "gt = mm + pl ! (r - 1)"
  have L: "length (stepL gl r pl mm) = r" using r by (rule length_stepL)
  show "coeff (Poly (stepL gl r pl mm)) i = coeff (pCons 0 (Poly pl) + monom mm r + smult (mm + pl ! (r - 1)) (Poly gl)) i"
  proof (cases "i = 0")
    case True then show ?thesis using r lg by (simp add: nth_default_def L stepL_def Let_def gt_def)
  next
    case False
    then obtain j where ij: "i = Suc j" by (cases i) auto
    show ?thesis
    proof (cases "i < r")
      case True
      have jr: "j < r - 1" using True ij by simp
      have "stepL gl r pl mm ! i = pl ! j + gt * gl ! i"
        using jr ij by (simp add: stepL_def Let_def gt_def)
      then show ?thesis using True ij lp lg L by (simp add: nth_default_def gt_def)
    next
      case nlt: False
      show ?thesis
      proof (cases "i = r")
        case True
        have j: "j = r - 1" using True ij by simp
        have jr: "j < length pl" using j lp r by simp
        have c0: "coeff (Poly (stepL gl r pl mm)) i = 0" using True L by (simp add: nth_default_def)
        have c1: "coeff (pCons 0 (Poly pl)) i = pl ! (r - 1)"
          using ij j jr by (simp add: nth_default_def)
        have c2: "coeff (monom mm r) i = mm" using True by simp
        have c3: "coeff (smult gt (Poly gl)) i = gt" using True lg mon by (simp add: nth_default_def)
        have h: "pl ! (r - 1) + mm + gt = 0"
          by (simp only: gt_def add.commute[of mm "pl ! (r - 1)"] char2)
        show ?thesis unfolding gt_def[symmetric] by (simp only: coeff_add c0 c1 c2 c3 h)
      next
        case False
        then have "i > r" using nlt by simp
        then show ?thesis using ij lp lg L by (simp add: nth_default_def)
      qed
    qed
  qed
qed

lemma fold_inv:
  assumes r: "r \<ge> 1" and lg: "length gl = Suc r" and mon: "gl ! r = 1"
  shows "\<And>R A. length R = r \<Longrightarrow> Poly gl dvd Poly R + monom 1 r * A \<Longrightarrow>
     length (foldl (stepL gl r) R ms) = r \<and>
     Poly gl dvd Poly (foldl (stepL gl r) R ms) + monom 1 r * foldl (\<lambda>A m. pCons m A) A ms"
proof (induction ms)
  case Nil then show ?case by simp
next
  case (Cons m ms)
  define R' where "R' = stepL gl r R m"
  have lR': "length R' = r" unfolding R'_def using r by (rule length_stepL)
  define X :: "gf8 poly" where "X = [:0, 1:]"
  define gt where "gt = m + R ! (r - 1)"
  have pcm: "pCons m A = [:m:] + X * A"
    unfolding X_def by (simp add: poly_eq_iff coeff_pCons split: nat.split)
  have mm: "monom 1 r * [:m:] = monom m r"
    by (metis monom_0 mult_monom mult_1 add_0_right)
  have px: "pCons 0 (Poly R) = X * Poly R" unfolding X_def by (rule pCons_0_as_mult)
  have sR: "Poly R' = X * Poly R + monom m r + smult gt (Poly gl)"
    using step_poly[OF r Cons.prems(1) lg mon, of m] unfolding R'_def gt_def px .
  have "Poly R' + monom 1 r * pCons m A
      = X * (Poly R + monom 1 r * A) + (monom m r + monom m r) + smult gt (Poly gl)"
    apply (subst pcm)
    apply (subst sR)
    apply (simp only: distrib_left mm mult.left_commute[of "monom 1 r" X])
    apply (simp only: add_ac)
    done
  also have "monom m r + monom m r = 0" by (simp only: add_monom char2 monom_eq_0)
  finally have e: "Poly R' + monom 1 r * pCons m A
      = X * (Poly R + monom 1 r * A) + smult gt (Poly gl)" by simp
  have "Poly gl dvd Poly R' + monom 1 r * pCons m A"
    unfolding e by (rule dvd_add[OF dvd_mult[OF Cons.prems(2)] dvd_smult[OF dvd_refl]])
  from Cons.IH[OF lR' this] show ?case unfolding R'_def by (simp only: foldl_Cons)
qed

lemma enc_dvd:
  assumes r: "r \<ge> 1" and lg: "length gl = Suc r" and mon: "gl ! r = 1"
  shows "Poly gl dvd Poly (foldl (stepL gl r) (replicate r 0) (rev ml) @ ml)"
proof -
  have z: "Poly (replicate r (0::gf8)) = 0" by simp
  have f: "foldl (\<lambda>A m. pCons m A) 0 (rev ml) = Poly ml"
  proof -
    have "\<And>A. foldr pCons ml A = foldr pCons ml 0 + monom 1 (length ml) * A \<Longrightarrow> True" by simp
    have "foldr pCons ml 0 = Poly ml" by (induct ml) simp_all
    then show ?thesis by (simp add: foldl_conv_foldr)
  qed
  note I = fold_inv[OF r lg mon, of "replicate r 0" 0 "rev ml"]
  then have l: "length (foldl (stepL gl r) (replicate r 0) (rev ml)) = r" by simp
  show ?thesis using I f l by (simp add: Poly_append z)
qed


lemma foldl_map_hom:
  assumes h: "\<And>p m. Ph (Fs p m) = Sf (Ph p) (ph m)"
  shows "\<And>x. Ph (foldl Fs x ms) = foldl Sf (Ph x) (map ph ms)"
  by (induct ms) (simp_all add: h)


context includes cryptol_syntax begin

definition phi :: "(8, bool) seq \<Rightarrow> gf8" where "phi = Abs_gf8 \<circ> seq_to_word"

lemma z30: "map phi (seq_to_list (0 :: ('n, (8, bool) seq) seq)) = replicate LEN('n) 0"
  by (simp add: seq_to_list phi_def word_seq_convs seq_to_word Abs0)

lemma isRS_of_roots:
  assumes T: "LEN('t::len) \<le> 32"
    and R: "\<And>i. i < 2 * LEN('t) \<Longrightarrow> poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list c))) (alpha ^ (i + 1)) = 0"
  shows "isRS`{'n::len,'t} c"
proof -
  define P where "P x = (seq_to_word (rsEval`{'n} c (gfPow gfAlpha x)) = 0)" for x :: "(8, bool) seq"
  have Pi: "P (from_nat (Suc i))" if i: "i < 2 * LEN('t)" for i
  proof -
    have lt: "Suc i < 256" using i T by simp
    have "Abs_gf8 (seq_to_word (rsEval`{'n} c (gfPow gfAlpha (from_nat (Suc i))))) = 0"
      unfolding rsEval_poly alpha_pow_s[OF lt] using R[OF i] by simp
    then show ?thesis unfolding P_def by (metis Abs0 Abs_gf8_inject UNIV_I)
  qed
  have A: "list_all P (map from_nat [Suc 0..<2 * LENGTH('t)])"
  proof (unfold list_all_iff, clarsimp)
    fix x assume x1: "Suc 0 \<le> x" and x2: "x < 2 * LENGTH('t)"
    have "P (from_nat (Suc (x - 1)))" by (rule Pi) (use x1 x2 in simp)
    then show "P (from_nat x)" using x1 by simp
  qed
  have B: "P (word_to_seq (from_nat (2 * LENGTH('t))))"
  proof -
    have "P (from_nat (Suc (2 * LENGTH('t) - 1)))" by (rule Pi) simp
    then show ?thesis by (simp add: from_nat_seq_conv)
  qed
  show ?thesis using A B T unfolding isRS_def P_def
    apply (simp add: w8t len_ge1)
    apply (simp add: seq_to_list len_ge1 word_seq_convs seq_to_word)
    done
qed


end

definition hev :: "8 word list \<Rightarrow> 8 word \<Rightarrow> 8 word" where
  "hev cs a = foldr (\<lambda>c acc. Bit_Operations.xor c (gfmulw acc a)) cs 0"
lemma hev_cons: "hev (c # cs) a = Bit_Operations.xor c (gfmulw (hev cs a) a)" by (simp add: hev_def)
lemma hev_nil: "hev [] a = 0" by (simp add: hev_def)

lemma poly_hev: "poly (Poly (map Abs_gf8 cs)) (Abs_gf8 a) = Abs_gf8 (hev cs a)"
  by (induct cs) (simp_all add: hev_def Abs0 Abs_xor8 Abs_gfmulw mult.commute)

lemma pow_tab:
  assumes h: "R \<noteq> []" "hd R = 3" and st: "\<And>j. Suc j < length R \<Longrightarrow> R ! Suc j = gfmulw (R ! j) 3"
  shows "i < length R \<Longrightarrow> alpha ^ (i + 1) = Abs_gf8 (R ! i)"
proof (induction i)
  case 0 then show ?case using h by (simp add: alpha_def hd_conv_nth)
next
  case (Suc i)
  then have "alpha ^ (i + 1) = Abs_gf8 (R ! i)" by simp
  then show ?case using st[of i] Suc.prems by (simp add: alpha_def Abs_gfmulw mult.commute)
qed

lemma chain_nth: "list_all2 (\<lambda>a b. b = gfmulw a 3) (butlast R) (tl R) \<Longrightarrow> Suc j < length R \<Longrightarrow> R ! Suc j = gfmulw (R ! j) 3"
  by (drule list_all2_nthD[of _ _ _ j]) (simp_all add: nth_butlast nth_tl)



section \<open>hqc-1: n1 = 46, k = 16, t = 15\<close>

context includes cryptol_syntax begin

lemma enc1_list: "map phi (seq_to_list (rsEnc51`{46,16} g msg)) =
   foldl (stepL (map phi (seq_to_list g)) 30) (replicate 30 0) (rev (map phi (seq_to_list msg))) @ map phi (seq_to_list msg)"
  unfolding rsEnc51_def
  apply (simp add: seq_to_list Let_def)
  apply (subst foldl_map_hom[where Ph = "\<lambda>p. map phi (seq_to_list p)" and Sf = "stepL (map phi (seq_to_list g)) 30" and ph = phi])
   apply (simp add: seq_to_list word_seq_convs phi_def stepL_def gfMul_word Abs_gfmulw Abs_xor8 Let_def)
   apply (rule nth_equalityI)
    apply simp
   apply (simp add: nth_Cons Abs_xor8 Abs_gfmulw split: nat.split)
  apply (simp add: rev_map z30)
  done

lemma g1_list: "map phi (seq_to_list (coerce_seq_len rsGen51_1 :: [1 + (46 - 16)][8])) = map Abs_gf8 [74, 81, 224, 114, 221, 115, 110, 88, 91, 151, 139, 151, 84, 184, 21, 242, 97, 199, 87, 113, 104, 184, 197, 111, 89, 81, 156, 71, 128, 217, 1]"
  by (simp add: rsGen51_1_def phi_def list_to_seq.rep_eq word_seq_convs seq_to_word)

end

lemma g1_hev: "list_all (\<lambda>a. hev [74, 81, 224, 114, 221, 115, 110, 88, 91, 151, 139, 151, 84, 184, 21, 242, 97, 199, 87, 113, 104, 184, 197, 111, 89, 81, 156, 71, 128, 217, 1] a = 0) [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102]"
  by (simp only: list.pred_inject hev_cons hev_nil) (simp add: gfmulw_def xtimew_def)

lemma g1_roots: "i < 30 \<Longrightarrow> poly (Poly (map Abs_gf8 [74, 81, 224, 114, 221, 115, 110, 88, 91, 151, 139, 151, 84, 184, 21, 242, 97, 199, 87, 113, 104, 184, 197, 111, 89, 81, 156, 71, 128, 217, 1])) (alpha ^ (i + 1)) = 0"
proof -
  assume i: "i < 30"
  have ch: "list_all2 (\<lambda>a b. b = gfmulw a 3) (butlast [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102]) (tl [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102])"
    by (simp add: gfmulw_def xtimew_def)
  have a: "alpha ^ (i + 1) = Abs_gf8 ([3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102] ! i)"
    by (rule pow_tab) (use i chain_nth[OF ch] in simp_all)
  have h: "hev [74, 81, 224, 114, 221, 115, 110, 88, 91, 151, 139, 151, 84, 184, 21, 242, 97, 199, 87, 113, 104, 184, 197, 111, 89, 81, 156, 71, 128, 217, 1] ([3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102] ! i) = 0"
  proof -
    note A = list_all_length[THEN iffD1, OF g1_hev]
    show ?thesis by (rule A[rule_format]) (use i in simp)
  qed
  show ?thesis unfolding a poly_hev h Abs0 ..
qed

context includes cryptol_syntax begin

theorem rsEnc51_hqc1:
  "isRS`{46,15} (rsEnc51`{46,16} (coerce_seq_len rsGen51_1) msg) \<and>
   drop 30 (seq_to_list (rsEnc51`{46,16} (coerce_seq_len rsGen51_1) msg)) = seq_to_list msg"
proof
  define gl where "gl = map phi (seq_to_list (coerce_seq_len rsGen51_1 :: [1 + (46 - 16)][8]))"
  have lg: "length gl = Suc 30" and mon: "gl ! 30 = 1"
    unfolding gl_def g1_list by (simp_all add: one_gf8.abs_eq)
  have d: "Poly gl dvd Poly (map phi (seq_to_list (rsEnc51`{46,16} (coerce_seq_len rsGen51_1) msg)))"
    unfolding enc1_list gl_def[symmetric] by (rule enc_dvd[OF _ lg mon]) simp
  show "isRS`{46,15} (rsEnc51`{46,16} (coerce_seq_len rsGen51_1) msg)"
  proof (rule isRS_of_roots)
    show "LEN(15) \<le> 32" by simp
    fix i assume i: "i < 2 * LEN(15)"
    have "poly (Poly gl) (alpha ^ (i + 1)) = 0" unfolding gl_def g1_list using g1_roots i by simp
    then show "poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list (rsEnc51`{46,16} (coerce_seq_len rsGen51_1) msg)))) (alpha ^ (i + 1)) = 0"
      using d unfolding phi_def[symmetric] by (auto elim!: dvdE)
  qed
  show "drop 30 (seq_to_list (rsEnc51`{46,16} (coerce_seq_len rsGen51_1) msg)) = seq_to_list msg"
    unfolding rsEnc51_def by (simp add: seq_to_list Let_def)
qed

end

section \<open>hqc-3: n1 = 56, k = 24, t = 16\<close>

context includes cryptol_syntax begin

lemma enc3_list: "map phi (seq_to_list (rsEnc51`{56,24} g msg)) =
   foldl (stepL (map phi (seq_to_list g)) 32) (replicate 32 0) (rev (map phi (seq_to_list msg))) @ map phi (seq_to_list msg)"
  unfolding rsEnc51_def
  apply (simp add: seq_to_list Let_def)
  apply (subst foldl_map_hom[where Ph = "\<lambda>p. map phi (seq_to_list p)" and Sf = "stepL (map phi (seq_to_list g)) 32" and ph = phi])
   apply (simp add: seq_to_list word_seq_convs phi_def stepL_def gfMul_word Abs_gfmulw Abs_xor8 Let_def)
   apply (rule nth_equalityI)
    apply simp
   apply (simp add: nth_Cons Abs_xor8 Abs_gfmulw split: nat.split)
  apply (simp add: rev_map z30)
  done

lemma g3_list: "map phi (seq_to_list (coerce_seq_len rsGen51_3 :: [1 + (56 - 24)][8])) = map Abs_gf8 [56, 180, 145, 30, 131, 105, 28, 60, 107, 33, 206, 184, 155, 249, 153, 231, 112, 11, 231, 1, 144, 201, 71, 62, 8, 150, 142, 246, 33, 214, 26, 150, 1]"
  by (simp add: rsGen51_3_def phi_def list_to_seq.rep_eq word_seq_convs seq_to_word)

end

lemma g3_hev: "list_all (\<lambda>a. hev [56, 180, 145, 30, 131, 105, 28, 60, 107, 33, 206, 184, 155, 249, 153, 231, 112, 11, 231, 1, 144, 201, 71, 62, 8, 150, 142, 246, 33, 214, 26, 150, 1] a = 0) [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229]"
  by (simp only: list.pred_inject hev_cons hev_nil) (simp add: gfmulw_def xtimew_def)

lemma g3_roots: "i < 32 \<Longrightarrow> poly (Poly (map Abs_gf8 [56, 180, 145, 30, 131, 105, 28, 60, 107, 33, 206, 184, 155, 249, 153, 231, 112, 11, 231, 1, 144, 201, 71, 62, 8, 150, 142, 246, 33, 214, 26, 150, 1])) (alpha ^ (i + 1)) = 0"
proof -
  assume i: "i < 32"
  have ch: "list_all2 (\<lambda>a b. b = gfmulw a 3) (butlast [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229]) (tl [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229])"
    by (simp add: gfmulw_def xtimew_def)
  have a: "alpha ^ (i + 1) = Abs_gf8 ([3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229] ! i)"
    by (rule pow_tab) (use i chain_nth[OF ch] in simp_all)
  have h: "hev [56, 180, 145, 30, 131, 105, 28, 60, 107, 33, 206, 184, 155, 249, 153, 231, 112, 11, 231, 1, 144, 201, 71, 62, 8, 150, 142, 246, 33, 214, 26, 150, 1] ([3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229] ! i) = 0"
  proof -
    note A = list_all_length[THEN iffD1, OF g3_hev]
    show ?thesis by (rule A[rule_format]) (use i in simp)
  qed
  show ?thesis unfolding a poly_hev h Abs0 ..
qed

context includes cryptol_syntax begin

theorem rsEnc51_hqc3:
  "isRS`{56,16} (rsEnc51`{56,24} (coerce_seq_len rsGen51_3) msg) \<and>
   drop 32 (seq_to_list (rsEnc51`{56,24} (coerce_seq_len rsGen51_3) msg)) = seq_to_list msg"
proof
  define gl where "gl = map phi (seq_to_list (coerce_seq_len rsGen51_3 :: [1 + (56 - 24)][8]))"
  have lg: "length gl = Suc 32" and mon: "gl ! 32 = 1"
    unfolding gl_def g3_list by (simp_all add: one_gf8.abs_eq)
  have d: "Poly gl dvd Poly (map phi (seq_to_list (rsEnc51`{56,24} (coerce_seq_len rsGen51_3) msg)))"
    unfolding enc3_list gl_def[symmetric] by (rule enc_dvd[OF _ lg mon]) simp
  show "isRS`{56,16} (rsEnc51`{56,24} (coerce_seq_len rsGen51_3) msg)"
  proof (rule isRS_of_roots)
    show "LEN(16) \<le> 32" by simp
    fix i assume i: "i < 2 * LEN(16)"
    have "poly (Poly gl) (alpha ^ (i + 1)) = 0" unfolding gl_def g3_list using g3_roots i by simp
    then show "poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list (rsEnc51`{56,24} (coerce_seq_len rsGen51_3) msg)))) (alpha ^ (i + 1)) = 0"
      using d unfolding phi_def[symmetric] by (auto elim!: dvdE)
  qed
  show "drop 32 (seq_to_list (rsEnc51`{56,24} (coerce_seq_len rsGen51_3) msg)) = seq_to_list msg"
    unfolding rsEnc51_def by (simp add: seq_to_list Let_def)
qed

end

section \<open>hqc-5: n1 = 90, k = 32, t = 29\<close>

context includes cryptol_syntax begin

lemma enc5_list: "map phi (seq_to_list (rsEnc51`{90,32} g msg)) =
   foldl (stepL (map phi (seq_to_list g)) 58) (replicate 58 0) (rev (map phi (seq_to_list msg))) @ map phi (seq_to_list msg)"
  unfolding rsEnc51_def
  apply (simp add: seq_to_list Let_def)
  apply (subst foldl_map_hom[where Ph = "\<lambda>p. map phi (seq_to_list p)" and Sf = "stepL (map phi (seq_to_list g)) 58" and ph = phi])
   apply (simp add: seq_to_list word_seq_convs phi_def stepL_def gfMul_word Abs_gfmulw Abs_xor8 Let_def)
   apply (rule nth_equalityI)
    apply simp
   apply (simp add: nth_Cons Abs_xor8 Abs_gfmulw split: nat.split)
  apply (simp add: rev_map z30)
  done

lemma g5_list: "map phi (seq_to_list (coerce_seq_len rsGen51_5 :: [1 + (90 - 32)][8])) = map Abs_gf8 [35, 203, 35, 52, 165, 121, 125, 73, 136, 42, 235, 82, 232, 122, 67, 98, 51, 188, 230, 82, 164, 117, 103, 184, 209, 218, 244, 181, 122, 10, 25, 138, 216, 182, 225, 145, 100, 244, 5, 142, 213, 238, 15, 150, 59, 28, 244, 222, 252, 85, 125, 59, 52, 215, 180, 34, 173, 208, 1]"
  by (simp add: rsGen51_5_def phi_def list_to_seq.rep_eq word_seq_convs seq_to_word)

end

lemma g5_hev: "list_all (\<lambda>a. hev [35, 203, 35, 52, 165, 121, 125, 73, 136, 42, 235, 82, 232, 122, 67, 98, 51, 188, 230, 82, 164, 117, 103, 184, 209, 218, 244, 181, 122, 10, 25, 138, 216, 182, 225, 145, 100, 244, 5, 142, 213, 238, 15, 150, 59, 28, 244, 222, 252, 85, 125, 59, 52, 215, 180, 34, 173, 208, 1] a = 0) [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229, 52, 92, 228, 55, 89, 235, 38, 106, 190, 217, 112, 144, 171, 230, 49, 83, 245, 4, 12, 20, 60, 68, 204, 79, 209, 104]"
  by (simp only: list.pred_inject hev_cons hev_nil) (simp add: gfmulw_def xtimew_def)

lemma g5_roots: "i < 58 \<Longrightarrow> poly (Poly (map Abs_gf8 [35, 203, 35, 52, 165, 121, 125, 73, 136, 42, 235, 82, 232, 122, 67, 98, 51, 188, 230, 82, 164, 117, 103, 184, 209, 218, 244, 181, 122, 10, 25, 138, 216, 182, 225, 145, 100, 244, 5, 142, 213, 238, 15, 150, 59, 28, 244, 222, 252, 85, 125, 59, 52, 215, 180, 34, 173, 208, 1])) (alpha ^ (i + 1)) = 0"
proof -
  assume i: "i < 58"
  have ch: "list_all2 (\<lambda>a b. b = gfmulw a 3) (butlast [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229, 52, 92, 228, 55, 89, 235, 38, 106, 190, 217, 112, 144, 171, 230, 49, 83, 245, 4, 12, 20, 60, 68, 204, 79, 209, 104]) (tl [3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229, 52, 92, 228, 55, 89, 235, 38, 106, 190, 217, 112, 144, 171, 230, 49, 83, 245, 4, 12, 20, 60, 68, 204, 79, 209, 104])"
    by (simp add: gfmulw_def xtimew_def)
  have a: "alpha ^ (i + 1) = Abs_gf8 ([3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229, 52, 92, 228, 55, 89, 235, 38, 106, 190, 217, 112, 144, 171, 230, 49, 83, 245, 4, 12, 20, 60, 68, 204, 79, 209, 104] ! i)"
    by (rule pow_tab) (use i chain_nth[OF ch] in simp_all)
  have h: "hev [35, 203, 35, 52, 165, 121, 125, 73, 136, 42, 235, 82, 232, 122, 67, 98, 51, 188, 230, 82, 164, 117, 103, 184, 209, 218, 244, 181, 122, 10, 25, 138, 216, 182, 225, 145, 100, 244, 5, 142, 213, 238, 15, 150, 59, 28, 244, 222, 252, 85, 125, 59, 52, 215, 180, 34, 173, 208, 1] ([3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53, 95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170, 229, 52, 92, 228, 55, 89, 235, 38, 106, 190, 217, 112, 144, 171, 230, 49, 83, 245, 4, 12, 20, 60, 68, 204, 79, 209, 104] ! i) = 0"
  proof -
    note A = list_all_length[THEN iffD1, OF g5_hev]
    show ?thesis by (rule A[rule_format]) (use i in simp)
  qed
  show ?thesis unfolding a poly_hev h Abs0 ..
qed

context includes cryptol_syntax begin

theorem rsEnc51_hqc5:
  "isRS`{90,29} (rsEnc51`{90,32} (coerce_seq_len rsGen51_5) msg) \<and>
   drop 58 (seq_to_list (rsEnc51`{90,32} (coerce_seq_len rsGen51_5) msg)) = seq_to_list msg"
proof
  define gl where "gl = map phi (seq_to_list (coerce_seq_len rsGen51_5 :: [1 + (90 - 32)][8]))"
  have lg: "length gl = Suc 58" and mon: "gl ! 58 = 1"
    unfolding gl_def g5_list by (simp_all add: one_gf8.abs_eq)
  have d: "Poly gl dvd Poly (map phi (seq_to_list (rsEnc51`{90,32} (coerce_seq_len rsGen51_5) msg)))"
    unfolding enc5_list gl_def[symmetric] by (rule enc_dvd[OF _ lg mon]) simp
  show "isRS`{90,29} (rsEnc51`{90,32} (coerce_seq_len rsGen51_5) msg)"
  proof (rule isRS_of_roots)
    show "LEN(29) \<le> 32" by simp
    fix i assume i: "i < 2 * LEN(29)"
    have "poly (Poly gl) (alpha ^ (i + 1)) = 0" unfolding gl_def g5_list using g5_roots i by simp
    then show "poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list (rsEnc51`{90,32} (coerce_seq_len rsGen51_5) msg)))) (alpha ^ (i + 1)) = 0"
      using d unfolding phi_def[symmetric] by (auto elim!: dvdE)
  qed
  show "drop 58 (seq_to_list (rsEnc51`{90,32} (coerce_seq_len rsGen51_5) msg)) = seq_to_list msg"
    unfolding rsEnc51_def by (simp add: seq_to_list Let_def)
qed

end

end
