theory Noise51
  imports HQC.HQC_P1 HQC.HQC_P3 HQC.HQC_P5 HQC_RS51.RMNoise HQC_RS51.Dec51M
begin

text \<open>The noise identity in GF(2)[x]. With u = r1 + h r2 and v = Truncate(Enc + s r2 + e), s = x + h y,
  all products mod x^n - 1 and Truncate = mod x^m, v + Truncate(y u) = Enc + Truncate(x r2 + r1 y + e)
  when deg Enc < m: the h y r2 terms cancel in characteristic 2.\<close>

lemma noise_poly:
  fixes Y U V Enc R1 R2 H X E :: "gf2 poly" and N T :: "gf2 poly"
  assumes U: "U = (R1 + H * R2) mod N"
    and V: "V = (Enc + ((X + H * Y) mod N * R2 + E) mod N) mod T"
    and dE: "Enc mod T = Enc"
  shows "V + ((Y * U) mod N) mod T = Enc + ((X * R2 + R1 * Y + E) mod N) mod T"
proof -
  have yu: "(Y * U) mod N = (Y * (R1 + H * R2)) mod N" unfolding U by (simp add: mod_mult_right_eq)
  have sr: "((X + H * Y) mod N * R2 + E) mod N = ((X + H * Y) * R2 + E) mod N"
  proof -
    have "((X + H * Y) mod N * R2 + E) mod N = (((X + H * Y) mod N * R2) mod N + E) mod N"
      by (simp add: mod_add_left_eq)
    also have "((X + H * Y) mod N * R2) mod N = ((X + H * Y) * R2) mod N" by (rule mod_mult_left_eq)
    also have "(((X + H * Y) * R2) mod N + E) mod N = ((X + H * Y) * R2 + E) mod N"
      by (simp add: mod_add_left_eq)
    finally show ?thesis .
  qed
  define A where "A = ((X + H * Y) * R2 + E) mod N"
  define B where "B = (Y * (R1 + H * R2)) mod N"
  have key: "A + B = (X * R2 + R1 * Y + E) mod N"
  proof -
    have "A + B = ((X + H * Y) * R2 + E + Y * (R1 + H * R2)) mod N"
      unfolding A_def B_def by (rule poly_mod_add_left[symmetric])
    also have "(X + H * Y) * R2 + E + Y * (R1 + H * R2) = X * R2 + R1 * Y + E + (H * Y * R2 + H * Y * R2)"
      by (simp add: algebra_simps)
    also have "\<dots> = X * R2 + R1 * Y + E" by simp
    finally show ?thesis .
  qed
  have "V + ((Y * U) mod N) mod T = (Enc + A) mod T + B mod T"
    unfolding V sr yu A_def B_def ..
  also have "\<dots> = (Enc + A + B) mod T" by (rule poly_mod_add_left[symmetric])
  also have "\<dots> = (Enc + (X * R2 + R1 * Y + E) mod N) mod T" by (simp add: add.assoc key)
  also have "\<dots> = Enc mod T + ((X * R2 + R1 * Y + E) mod N) mod T" by (rule poly_mod_add_left)
  finally show ?thesis using dE by simp
qed

text \<open>Weight of block i (bits 128 M i .. 128 M (i + 1) - 1, one Reed-Muller block of n2 = 128 M bits) of
  a GF(2) polynomial.\<close>
definition bw :: "nat \<Rightarrow> gf2 poly \<Rightarrow> nat \<Rightarrow> int" where
  "bw M P i = (\<Sum>j<M. \<Sum>k<128. of_bool (coeff P (128 * (M * i + j) + k) \<noteq> 0))"

lemma nwt_bw:
  assumes i: "i < n" and le: "length e = n * (2 * M)"
  shows "nwt M e i = bw M (Pl (map seq_to_word e)) i"
  unfolding nwt_def bw_def
proof (intro sum.cong refl)
  fix j k :: nat assume j: "j \<in> {..<M}" and k: "k \<in> {..<128}"
  then have j': "j < M" and k': "k < 128" by auto
  have l: "2 * M * i \<le> length e"
  proof -
    have "2 * M * i \<le> 2 * M * n" using i by (intro mult_le_mono2) simp
    then show ?thesis using le by (simp add: mult.commute mult.left_commute)
  qed
  define b where "b = 128 * (M * i + j) + k"
  have b2: "b = k + 64 * (2 * (M * i + j))" by (simp add: b_def)
  have bm: "b mod 64 = k mod 64" unfolding b2 by (rule mod_mult_self2)
  have bd: "b div 64 = 2 * M * i + (2 * j + k div 64)"
  proof -
    have "b div 64 = 2 * (M * i + j) + k div 64" unfolding b2 by (simp only: div_mult_self2)
    then show ?thesis by (simp add: algebra_simps)
  qed
  have bl: "b div 64 < length e"
  proof -
    have "2 * j + k div 64 < 2 * M" using j' k' by simp
    moreover have "2 * M * Suc i \<le> 2 * M * n" using i by (intro mult_le_mono2) simp
    ultimately show ?thesis using le bd by (simp add: mult.commute mult.left_commute)
  qed
  show "(of_bool (rbitL (blk M i e) j k) :: int) = of_bool (coeff (Pl (map seq_to_word e)) (128 * (M * i + j) + k) \<noteq> 0)"
  proof -
    have c: "(coeff (Pl (map seq_to_word e)) b \<noteq> 0) = rbitL (blk M i e) j k"
      using rbitL_blk[OF j' k' l] bd bm bl by (simp add: coeff_Pl bitsof_def)
    show ?thesis unfolding b_def[symmetric] c ..
  qed
qed

context includes cryptol_syntax begin

text \<open>Decoding a received word r whose polynomial is the encoded codeword plus a noise polynomial En:
  if at most t bytes of the Reed-Muller decoding of that word are wrong, the message comes back
  (decode51_poly, below).\<close>

text \<open>A word vector is determined by its polynomial: so the received word in decode51_poly (the one
  whose polynomial is the encoded codeword plus the noise) is unique, and its hypothesis is a condition
  on that one word.\<close>

lemma Pl_inj: "length ws = length vs \<Longrightarrow> Pl ws = Pl vs \<Longrightarrow> ws = vs"
proof (rule nth_equalityI)
  assume l: "length ws = length vs" and P: "Pl ws = Pl vs"
  show "length ws = length vs" by (rule l)
  fix i assume i: "i < length ws"
  show "ws ! i = vs ! i"
  proof (rule bit_word_eqI)
    fix b assume b: "b < LENGTH(64)"
    have dm: "(64 * i + b) div 64 = i" "(64 * i + b) mod 64 = b" using b by simp_all
    have "coeff (Pl ws) (64 * i + b) = coeff (Pl vs) (64 * i + b)" using P by simp
    then have "bitsof ws (64 * i + b) = bitsof vs (64 * i + b)"
      by (cases "bitsof ws (64 * i + b)"; cases "bitsof vs (64 * i + b)") (simp_all add: coeff_Pl)
    then show "bit (ws ! i) b \<longleftrightarrow> bit (vs ! i) b" using i l b by (simp add: bitsof_def dm)
  qed
qed

lemma L_inj: "L (x :: ('n, (64, bool) seq) seq) = L y \<Longrightarrow> x = y"
proof -
  assume h: "L x = L y"
  have inj: "inj (seq_to_word :: (64, bool) seq \<Rightarrow> 64 word)"
    by (rule inj_on_inverseI[where g = word_to_seq]) simp
  have "seq_to_list x = seq_to_list y" using h inj unfolding L_def by (simp add: inj_map_eq_map)
  then show "x = y" by (simp add: seq_to_list_inject)
qed

theorem received_unique:
  "Pl (L (w1 :: ('n, (64, bool) seq) seq)) = Pl (L w2) \<Longrightarrow> w1 = w2"
  by (rule L_inj, rule Pl_inj) simp_all

text \<open>Reed-Solomon decoding from Reed-Muller symbol errors: if at most t bytes of rmDecode51 w differ
  from the codeword cs, rsDecode returns the top k bytes of cs. This is the event HQC's failure-rate
  analysis bounds (Reed-Muller block decoding errors); it does not need the noise to be within the
  Reed-Muller unique-decoding radius.\<close>

theorem decode51_sym:
  fixes cs :: "('n1::len, (8, bool) seq) seq" and w :: "('n1 * (2 * 'mult::len), (64, bool) seq) seq"
  assumes N: "LEN('n1) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and rs: "isRS`{'n1,'t} cs"
    and nb: "card (wrong (seq_to_list (rmDecode51`{'n1,'mult} w)) (seq_to_list cs)) \<le> LEN('t)"
  shows "seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w)) = drop (LEN('n1) - LEN('k)) (seq_to_list cs)"
proof -
  define c where "c = seq_to_list cs"
  define r where "r = rmDecode51`{'n1,'mult} w"
  define cv where "cv = map (Abs_gf8 \<circ> seq_to_word) c"
  have lc: "length c = LEN('n1)" by (simp add: c_def)
  have lcv: "length cv = LEN('n1)" using lc by (simp add: cv_def)
  have es: "errset (rsv r) cv = wrong (seq_to_list r) c"
  proof -
    have "\<And>j. j < LEN('n1) \<Longrightarrow> (rsv r ! j \<noteq> cv ! j) = (seq_to_list r ! j \<noteq> c ! j)"
      using lc by (auto simp: rsv_def cv_def dest: Abs_s2w_inj)
    then show ?thesis using lc by (auto simp: errset_def wrong_def rsv_def cv_def)
  qed
  have nu: "card (errset (rsv r) cv) \<le> LEN('t)" unfolding es using nb by (simp add: r_def c_def)
  have code': "\<And>i. i < 2 * LEN('t) \<Longrightarrow> poly (Poly cv) (alpha ^ (i + 1)) = 0"
    using isRS_roots[OF T rs] by (simp add: cv_def c_def)
  show ?thesis
  proof (rule nth_equalityI)
    show "length (seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w))) = length (drop (LEN('n1) - LEN('k)) (seq_to_list cs))"
      using K by simp
    fix i assume "i < length (seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w)))"
    then have i: "i < LEN('k)" by simp
    have "Abs_gf8 (seq_to_word (seq_to_list (rsDecode`{'n1,'k,'t} r) ! i)) = cv ! (i + LEN('n1) - LEN('k))"
      using rsDecode51[OF N K T lcv code' nu i refl] by (simp add: len_of_alt_def)
    also have "\<dots> = Abs_gf8 (seq_to_word (drop (LEN('n1) - LEN('k)) (seq_to_list cs) ! i))"
      using i K lc by (simp add: cv_def c_def add.commute)
    finally show "seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w)) ! i = drop (LEN('n1) - LEN('k)) (seq_to_list cs) ! i"
      unfolding r_def by (rule Abs_s2w_inj)
  qed
qed

text \<open>The unique-decoding sufficient condition (at most t blocks of the noise with weight 32 mult or more)
  implies the symbol-error condition. In HQC the noise has density about 0.35, above the radius in
  almost every block, so this lemma is not the useful hypothesis; decode51_sym is.\<close>

lemma heavy_imp_sym:
  fixes cs :: "('n1::len, (8, bool) seq) seq" and En :: "gf2 poly"
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16"
    and nb: "card {i. i < LEN('n1) \<and> 32 * int LEN('mult) \<le> bw LEN('mult) En i} \<le> LEN('t::len)"
  shows "\<forall>w :: ('n1 * (2 * 'mult), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{'n1,'mult} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{'n1,'mult} w)) (seq_to_list cs)) \<le> LEN('t)"
proof (intro allI impI)
  fix r :: "('n1 * (2 * 'mult), (64, bool) seq) seq"
  assume hP: "Pl (L r) = Pl (L (rmEncode51`{'n1,'mult} cs)) + En"
  define ew where "ew = map2 Bit_Operations.xor (L r) (L (rmEncode51`{'n1,'mult} cs))"
  define e :: "w64s list" where "e = map word_to_seq ew"
  have me: "map seq_to_word e = ew" by (simp add: e_def comp_def)
  have le: "length e = LEN('n1) * (2 * LEN('mult))" by (simp add: e_def ew_def)
  have hw: "\<And>q. q < LEN('n1) * (2 * LEN('mult)) \<Longrightarrow>
      seq_to_word (seq_to_list r ! q) = Bit_Operations.xor (seq_to_word (seq_to_list (rmEncode51`{'n1,'mult} cs) ! q)) (seq_to_word (e ! q))"
    by (simp add: e_def ew_def L_def bit.xor_left_commute)
  have Pe: "Pl (map seq_to_word e) = En"
  proof -
    have "Pl ew = Pl (L r) + Pl (L (rmEncode51`{'n1,'mult} cs))" unfolding ew_def by (rule Pl_xor) simp
    then have "Pl (map seq_to_word e) = Pl (L r) + Pl (L (rmEncode51`{'n1,'mult} cs))" by (simp add: me)
    then show ?thesis using hP by simp
  qed
  have nw: "{i. i < LEN('n1) \<and> 32 * int LEN('mult) \<le> nwt LEN('mult) e i}
          = {i. i < LEN('n1) \<and> 32 * int LEN('mult) \<le> bw LEN('mult) En i}"
    using nwt_bw[OF _ le] Pe by auto
  have lw: "length (seq_to_list r) = LEN('n1) * (2 * LEN('mult))" by simp
  have bad: "bad51 LEN('mult) (seq_to_list r) (seq_to_list cs) = {i. i < LEN('n1) \<and> 32 * int LEN('mult) \<le> nwt LEN('mult) e i}"
    by (rule bad51_noise[OF lw le]) (use hw in \<open>simp add: len_of_alt_def\<close>)
  show "card (wrong (seq_to_list (rmDecode51`{'n1,'mult} r)) (seq_to_list cs)) \<le> LEN('t)"
    using rm51_wrong_card[OF M1 M2, of "seq_to_list cs" r] nb nw bad by simp
qed

theorem decode51_poly:
  fixes cs :: "('n1::len, (8, bool) seq) seq" and r :: "('n1 * (2 * 'mult::len), (64, bool) seq) seq"
    and En :: "gf2 poly"
  assumes N: "LEN('n1) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and rs: "isRS`{'n1,'t} cs"
    and hP: "Pl (L r) = Pl (L (rmEncode51`{'n1,'mult} cs)) + En"
    and nb: "\<forall>w :: ('n1 * (2 * 'mult), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{'n1,'mult} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{'n1,'mult} w)) (seq_to_list cs)) \<le> LEN('t)"
  shows "seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} r)) = drop (LEN('n1) - LEN('k)) (seq_to_list cs)"
  by (rule decode51_sym[OF N K T rs]) (use nb hP in blast)

end

lemma degree_Pl: "degree (Pl ws) < 64 * length ws \<or> Pl ws = 0"
proof (cases "ws = []")
  case True then show ?thesis by simp
next
  case False
  have "degree (Pl ws) \<le> 64 * length ws - 1"
    by (rule degree_le) (auto simp: coeff_Pl bitsof_def)
  then show ?thesis using False by (cases ws) auto
qed

lemma Pl_mod_small: "Pl ws mod monom 1 (64 * length ws) = Pl ws"
proof (cases "Pl ws = 0")
  case True then show ?thesis by simp
next
  case False
  then have "degree (Pl ws) < degree (monom (1 :: gf2) (64 * length ws))" using degree_Pl[of ws] by (simp add: degree_monom_eq)
  then show ?thesis by (rule mod_poly_less)
qed

lemma Pl_take_mod: "k \<le> length ws \<Longrightarrow> Pl (take k ws) = Pl ws mod monom 1 (64 * k)"
proof -
  assume k: "k \<le> length ws"
  have e: "Pl ws = Pl (take k ws) + monom 1 (64 * k) * Pl (drop k ws)" by (rule Pl_take_drop[OF k])
  have "Pl ws mod monom 1 (64 * k) = Pl (take k ws) mod monom 1 (64 * k) + (monom 1 (64 * k) * Pl (drop k ws)) mod monom 1 (64 * k)"
    unfolding e by (rule poly_mod_add_left)
  also have "(monom 1 (64 * k) * Pl (drop k ws)) mod monom (1 :: gf2) (64 * k) = 0" by simp
  also have "Pl (take k ws) mod monom 1 (64 * k) = Pl (take k ws)"
  proof -
    have lt: "length (take k ws) = k" using k by simp
    show ?thesis using Pl_mod_small[of "take k ws"] unfolding lt .
  qed
  finally show ?thesis by simp
qed

context includes cryptol_syntax begin

text \<open>hqc-1 (n = 17669, n1 n2 = 17664 = 64 * 276, n1 = 46, k = 16, t = 15, mult = 3). The decrypted term is
  the postcondition of decrypt51_1.saw: rsDecode (rmDecode51 (v ^ take`{276} (KM1.vmul y u))).\<close>

theorem decrypt51_hqc1:
  fixes y u :: "(277, (64, bool) seq) seq" and v :: "(276, (64, bool) seq) seq"
    and cs :: "(46, (8, bool) seq) seq" and R1 R2 H X E :: "gf2 poly"
  defines "Nm \<equiv> monom (1 :: gf2) 17669 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 276)"
  defines "En \<equiv> ((X * R2 + R1 * Pl (L y) + E) mod Nm) mod Tm"
  assumes dy: "degree (Pl (L y)) < 17669" and du: "degree (Pl (L u)) < 17669"
    and rs: "isRS`{46,15} cs"
    and U: "Pl (L u) = (R1 + H * R2) mod Nm"
    and V: "Pl (L v) = (Pl (L (rmEncode51`{46,3} cs)) + ((X + H * Pl (L y)) mod Nm * R2 + E) mod Nm) mod Tm"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list cs)) \<le> 15"
  shows "seq_to_list (rsDecode`{46,16,15} (rmDecode51`{46,3}
           (coerce_seq_len (logic_class.xor v (take'`{276,277 - 276,[64]} (coerce_seq_len (KM1.vmul y u))))))) = drop 30 (seq_to_list cs)"
proof -
  define r where "r = logic_class.xor v (take'`{276,277 - 276,[64]} (coerce_seq_len (KM1.vmul y u)) :: (276, (64, bool) seq) seq)"
  have vm: "Pl (L (KM1.vmul y u)) = (Pl (L y) * Pl (L u)) mod Nm" unfolding Nm_def by (rule HQC_P1.vmul_correct[OF dy du])
  have tk: "Pl (L (take'`{276,277 - 276,[64]} (coerce_seq_len (KM1.vmul y u)) :: (276, (64, bool) seq) seq)) = Pl (L (KM1.vmul y u)) mod Tm"
    unfolding Tm_def L_take by (subst Pl_take_mod) (simp_all add: L_coerce)
  have pr: "Pl (L r) = Pl (L v) + ((Pl (L y) * Pl (L u)) mod Nm) mod Tm"
    unfolding r_def L_xor using tk vm by (subst Pl_xor) simp_all
  have dEnc: "Pl (L (rmEncode51`{46,3} cs)) mod Tm = Pl (L (rmEncode51`{46,3} cs))"
    unfolding Tm_def using Pl_mod_small[of "L (rmEncode51`{46,3} cs)"] by simp
  have hP: "Pl (L (coerce_seq_len r :: (46 * (2 * 3), (64, bool) seq) seq)) = Pl (L (rmEncode51`{46,3} cs)) + En"
  proof -
    have Lc: "L (coerce_seq_len r :: (46 * (2 * 3), (64, bool) seq) seq) = L r" by (rule L_coerce) simp
    show ?thesis unfolding Lc pr En_def by (rule noise_poly[OF U V dEnc])
  qed
  have d: "seq_to_list (rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r))) = drop (LEN(46) - LEN(16)) (seq_to_list cs)"
    by (rule decode51_poly[OF _ _ _ rs hP]) (use nb in \<open>simp_all add: len_of_alt_def\<close>)
  show ?thesis unfolding r_def[symmetric] using d by (simp add: len_of_alt_def)
qed

text \<open>hqc-3 (n = 35851, n1 n2 = 35840 = 64 * 560, n1 = 56, k = 24, t = 16, mult = 5). The decrypted term is
  the postcondition of decrypt51_3.saw: rsDecode (rmDecode51 (v ^ take`{560} (KM3.vmul y u))).\<close>

theorem decrypt51_hqc3:
  fixes y u :: "(561, (64, bool) seq) seq" and v :: "(560, (64, bool) seq) seq"
    and cs :: "(56, (8, bool) seq) seq" and R1 R2 H X E :: "gf2 poly"
  defines "Nm \<equiv> monom (1 :: gf2) 35851 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 560)"
  defines "En \<equiv> ((X * R2 + R1 * Pl (L y) + E) mod Nm) mod Tm"
  assumes dy: "degree (Pl (L y)) < 35851" and du: "degree (Pl (L u)) < 35851"
    and rs: "isRS`{56,16} cs"
    and U: "Pl (L u) = (R1 + H * R2) mod Nm"
    and V: "Pl (L v) = (Pl (L (rmEncode51`{56,5} cs)) + ((X + H * Pl (L y)) mod Nm * R2 + E) mod Nm) mod Tm"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list cs)) \<le> 16"
  shows "seq_to_list (rsDecode`{56,24,16} (rmDecode51`{56,5}
           (coerce_seq_len (logic_class.xor v (take'`{560,561 - 560,[64]} (coerce_seq_len (KM3.vmul y u))))))) = drop 32 (seq_to_list cs)"
proof -
  define r where "r = logic_class.xor v (take'`{560,561 - 560,[64]} (coerce_seq_len (KM3.vmul y u)) :: (560, (64, bool) seq) seq)"
  have vm: "Pl (L (KM3.vmul y u)) = (Pl (L y) * Pl (L u)) mod Nm" unfolding Nm_def by (rule HQC_P3.vmul_correct[OF dy du])
  have tk: "Pl (L (take'`{560,561 - 560,[64]} (coerce_seq_len (KM3.vmul y u)) :: (560, (64, bool) seq) seq)) = Pl (L (KM3.vmul y u)) mod Tm"
    unfolding Tm_def L_take by (subst Pl_take_mod) (simp_all add: L_coerce)
  have pr: "Pl (L r) = Pl (L v) + ((Pl (L y) * Pl (L u)) mod Nm) mod Tm"
    unfolding r_def L_xor using tk vm by (subst Pl_xor) simp_all
  have dEnc: "Pl (L (rmEncode51`{56,5} cs)) mod Tm = Pl (L (rmEncode51`{56,5} cs))"
    unfolding Tm_def using Pl_mod_small[of "L (rmEncode51`{56,5} cs)"] by simp
  have hP: "Pl (L (coerce_seq_len r :: (56 * (2 * 5), (64, bool) seq) seq)) = Pl (L (rmEncode51`{56,5} cs)) + En"
  proof -
    have Lc: "L (coerce_seq_len r :: (56 * (2 * 5), (64, bool) seq) seq) = L r" by (rule L_coerce) simp
    show ?thesis unfolding Lc pr En_def by (rule noise_poly[OF U V dEnc])
  qed
  have d: "seq_to_list (rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r))) = drop (LEN(56) - LEN(24)) (seq_to_list cs)"
    by (rule decode51_poly[OF _ _ _ rs hP]) (use nb in \<open>simp_all add: len_of_alt_def\<close>)
  show ?thesis unfolding r_def[symmetric] using d by (simp add: len_of_alt_def)
qed

text \<open>hqc-5 (n = 57637, n1 n2 = 57600 = 64 * 900, n1 = 90, k = 32, t = 29, mult = 5). The decrypted term is
  the postcondition of decrypt51_5.saw: rsDecode (rmDecode51 (v ^ take`{900} (KM5.vmul y u))).\<close>

theorem decrypt51_hqc5:
  fixes y u :: "(901, (64, bool) seq) seq" and v :: "(900, (64, bool) seq) seq"
    and cs :: "(90, (8, bool) seq) seq" and R1 R2 H X E :: "gf2 poly"
  defines "Nm \<equiv> monom (1 :: gf2) 57637 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 900)"
  defines "En \<equiv> ((X * R2 + R1 * Pl (L y) + E) mod Nm) mod Tm"
  assumes dy: "degree (Pl (L y)) < 57637" and du: "degree (Pl (L u)) < 57637"
    and rs: "isRS`{90,29} cs"
    and U: "Pl (L u) = (R1 + H * R2) mod Nm"
    and V: "Pl (L v) = (Pl (L (rmEncode51`{90,5} cs)) + ((X + H * Pl (L y)) mod Nm * R2 + E) mod Nm) mod Tm"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list cs)) \<le> 29"
  shows "seq_to_list (rsDecode`{90,32,29} (rmDecode51`{90,5}
           (coerce_seq_len (logic_class.xor v (take'`{900,901 - 900,[64]} (coerce_seq_len (KM5.vmul y u))))))) = drop 58 (seq_to_list cs)"
proof -
  define r where "r = logic_class.xor v (take'`{900,901 - 900,[64]} (coerce_seq_len (KM5.vmul y u)) :: (900, (64, bool) seq) seq)"
  have vm: "Pl (L (KM5.vmul y u)) = (Pl (L y) * Pl (L u)) mod Nm" unfolding Nm_def by (rule HQC_P5.vmul_correct[OF dy du])
  have tk: "Pl (L (take'`{900,901 - 900,[64]} (coerce_seq_len (KM5.vmul y u)) :: (900, (64, bool) seq) seq)) = Pl (L (KM5.vmul y u)) mod Tm"
    unfolding Tm_def L_take by (subst Pl_take_mod) (simp_all add: L_coerce)
  have pr: "Pl (L r) = Pl (L v) + ((Pl (L y) * Pl (L u)) mod Nm) mod Tm"
    unfolding r_def L_xor using tk vm by (subst Pl_xor) simp_all
  have dEnc: "Pl (L (rmEncode51`{90,5} cs)) mod Tm = Pl (L (rmEncode51`{90,5} cs))"
    unfolding Tm_def using Pl_mod_small[of "L (rmEncode51`{90,5} cs)"] by simp
  have hP: "Pl (L (coerce_seq_len r :: (90 * (2 * 5), (64, bool) seq) seq)) = Pl (L (rmEncode51`{90,5} cs)) + En"
  proof -
    have Lc: "L (coerce_seq_len r :: (90 * (2 * 5), (64, bool) seq) seq) = L r" by (rule L_coerce) simp
    show ?thesis unfolding Lc pr En_def by (rule noise_poly[OF U V dEnc])
  qed
  have d: "seq_to_list (rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r))) = drop (LEN(90) - LEN(32)) (seq_to_list cs)"
    by (rule decode51_poly[OF _ _ _ rs hP]) (use nb in \<open>simp_all add: len_of_alt_def\<close>)
  show ?thesis unfolding r_def[symmetric] using d by (simp add: len_of_alt_def)
qed

end


context includes cryptol_syntax begin

text \<open>The same, stated on pkeDec51 (Dec51M.cry, lifted), the definition decrypt51_1.saw instantiates with the
  same components.\<close>
corollary decrypt51_pke_hqc1:
  fixes y u :: "(277, (64, bool) seq) seq" and v :: "(276, (64, bool) seq) seq"
    and cs :: "(46, (8, bool) seq) seq" and R1 R2 H X E :: "gf2 poly"
  defines "Nm \<equiv> monom (1 :: gf2) 17669 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 276)"
  defines "En \<equiv> ((X * R2 + R1 * Pl (L y) + E) mod Nm) mod Tm"
  assumes dy: "degree (Pl (L y)) < 17669" and du: "degree (Pl (L u)) < 17669"
    and rs: "isRS`{46,15} cs"
    and U: "Pl (L u) = (R1 + H * R2) mod Nm"
    and V: "Pl (L v) = (Pl (L (rmEncode51`{46,3} cs)) + ((X + H * Pl (L y)) mod Nm * R2 + E) mod Nm) mod Tm"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list cs)) \<le> 15"
  shows "seq_to_list (pkeDec51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r))) KM1.vmul y u v)
       = drop 30 (seq_to_list cs)"
  unfolding pkeDec51_def using decrypt51_hqc1[OF dy[unfolded Nm_def] du[unfolded Nm_def] rs U[unfolded Nm_def] V[unfolded Nm_def Tm_def] nb[unfolded En_def Nm_def Tm_def]] by simp

text \<open>The same, stated on pkeDec51 (Dec51M.cry, lifted), the definition decrypt51_3.saw instantiates with the
  same components.\<close>
corollary decrypt51_pke_hqc3:
  fixes y u :: "(561, (64, bool) seq) seq" and v :: "(560, (64, bool) seq) seq"
    and cs :: "(56, (8, bool) seq) seq" and R1 R2 H X E :: "gf2 poly"
  defines "Nm \<equiv> monom (1 :: gf2) 35851 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 560)"
  defines "En \<equiv> ((X * R2 + R1 * Pl (L y) + E) mod Nm) mod Tm"
  assumes dy: "degree (Pl (L y)) < 35851" and du: "degree (Pl (L u)) < 35851"
    and rs: "isRS`{56,16} cs"
    and U: "Pl (L u) = (R1 + H * R2) mod Nm"
    and V: "Pl (L v) = (Pl (L (rmEncode51`{56,5} cs)) + ((X + H * Pl (L y)) mod Nm * R2 + E) mod Nm) mod Tm"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list cs)) \<le> 16"
  shows "seq_to_list (pkeDec51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r))) KM3.vmul y u v)
       = drop 32 (seq_to_list cs)"
  unfolding pkeDec51_def using decrypt51_hqc3[OF dy[unfolded Nm_def] du[unfolded Nm_def] rs U[unfolded Nm_def] V[unfolded Nm_def Tm_def] nb[unfolded En_def Nm_def Tm_def]] by simp

text \<open>The same, stated on pkeDec51 (Dec51M.cry, lifted), the definition decrypt51_5.saw instantiates with the
  same components.\<close>
corollary decrypt51_pke_hqc5:
  fixes y u :: "(901, (64, bool) seq) seq" and v :: "(900, (64, bool) seq) seq"
    and cs :: "(90, (8, bool) seq) seq" and R1 R2 H X E :: "gf2 poly"
  defines "Nm \<equiv> monom (1 :: gf2) 57637 - 1" and "Tm \<equiv> monom (1 :: gf2) (64 * 900)"
  defines "En \<equiv> ((X * R2 + R1 * Pl (L y) + E) mod Nm) mod Tm"
  assumes dy: "degree (Pl (L y)) < 57637" and du: "degree (Pl (L u)) < 57637"
    and rs: "isRS`{90,29} cs"
    and U: "Pl (L u) = (R1 + H * R2) mod Nm"
    and V: "Pl (L v) = (Pl (L (rmEncode51`{90,5} cs)) + ((X + H * Pl (L y)) mod Nm * R2 + E) mod Nm) mod Tm"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} cs)) + En \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list cs)) \<le> 29"
  shows "seq_to_list (pkeDec51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r))) KM5.vmul y u v)
       = drop 58 (seq_to_list cs)"
  unfolding pkeDec51_def using decrypt51_hqc5[OF dy[unfolded Nm_def] du[unfolded Nm_def] rs U[unfolded Nm_def] V[unfolded Nm_def Tm_def] nb[unfolded En_def Nm_def Tm_def]] by simp

end

end
