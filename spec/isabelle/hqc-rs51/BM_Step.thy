theory BM_Step
  imports BM_Word HQC_RS.RS_GF8
begin

text \<open>The word-level Berlekamp-Massey step (BM_Word) against the abstract step RS_BM.bm_step at gf8.\<close>

definition g8 :: "16 word \<Rightarrow> gf8" where "g8 w = Abs_gf8 (ucast w)"

definition byte :: "16 word \<Rightarrow> bool" where "byte w \<longleftrightarrow> unat w < 256"

lemma Rep_g8: "Rep_gf8 (g8 w) = ucast w"
  by (simp add: g8_def Abs_gf8_inverse)

lemma ucast_xor16: "(ucast (xor a b :: 16 word) :: 8 word) = xor (ucast a) (ucast b)"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma g8_xor: "g8 (xor a b) = g8 a + g8 b"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 plus_gf8.rep_eq ucast_xor16)

lemma g8_0: "g8 0 = 0"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 zero_gf8.rep_eq)

lemma ucast_ucast_8: "(ucast (ucast (w :: 8 word) :: 16 word) :: 8 word) = w"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma g8_gmw: "g8 (gmw a b) = g8 a * g8 b"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 times_gf8.rep_eq gmw_def ucast_ucast_8)

lemma g8_ginvw: "g8 (ginvw a) = inverse (g8 a)"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 inverse_gf8.rep_eq ginvw_def ucast_ucast_8)

lemma ucast_ucast_tb: "(ucast (ucast w :: 8 word) :: 16 word) = take_bit 8 w"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma byte_ucast: "byte w \<longleftrightarrow> ucast (ucast w :: 8 word) = w"
  by (simp add: byte_def ucast_ucast_tb word_unat_eq_iff unsigned_take_bit_eq take_bit_nat_eq_self_iff)

lemma byte_xor: "byte a \<Longrightarrow> byte b \<Longrightarrow> byte (xor a b)"
  unfolding byte_ucast ucast_ucast_tb by (simp add: take_bit_xor)

lemma byte_gmw: "byte (gmw a b)"
  unfolding byte_ucast gmw_def by (simp add: ucast_ucast_8)

lemma byte_ginvw: "byte (ginvw a)"
  unfolding byte_ucast ginvw_def by (simp add: ucast_ucast_8)

lemma byte_0: "byte 0" by (simp add: byte_def)

lemma g8_inj: "byte a \<Longrightarrow> byte b \<Longrightarrow> g8 a = g8 b \<Longrightarrow> a = b"
  unfolding byte_ucast by (metis Rep_g8)

lemma g8_eq0: "byte a \<Longrightarrow> g8 a = 0 \<longleftrightarrow> a = 0"
  using g8_inj[of a 0] byte_0 g8_0 by auto

lemma drop15_sub:
  assumes a: "a < 32768" and b: "b < 32768"
  shows "drop_bit 15 (word_of_nat a - word_of_nat b :: 16 word) = (if a < b then 1 else 0)"
proof -
  have e: "(word_of_nat a - word_of_nat b :: 16 word) = word_of_int (int a - int b)" by simp
  have m: "((int a - int b) mod 65536) div 32768 = (if a < b then 1 else 0)"
  proof (cases "a < b")
    case True
    define x where "x = int a - int b + 65536"
    have x1: "32768 \<le> x" and x2: "x < 65536" using a b True by (simp_all add: x_def)
    have "(int a - int b) mod 65536 = x mod 65536" by (simp add: x_def)
    also have "\<dots> = x" using x1 x2 by (simp add: mod_pos_pos_trivial)
    finally have mx: "(int a - int b) mod 65536 = x" .
    have "x div 32768 = 1 + (x - 32768) div 32768" using x1 by (simp add: div_pos_geq)
    also have "(x - 32768) div 32768 = 0" using x1 x2 by (simp add: div_pos_pos_trivial)
    finally show ?thesis using True mx by simp
  next
    case False
    then have y1: "0 \<le> int a - int b" and y2: "int a - int b < 32768" using a by simp_all
    then show ?thesis using False by (simp add: mod_pos_pos_trivial div_pos_pos_trivial)
  qed
  have u: "uint (drop_bit 15 (word_of_int k :: 16 word)) = (k mod 2 ^ LENGTH(16)) div 2 ^ 15" for k
    by (subst unsigned_drop_bit_eq) (simp only: uint_word_of_int_eq drop_bit_eq_div take_bit_eq_mod mod_mod_trivial)
  have p: "(2::int) ^ LENGTH(16) = 65536" "(2::int) ^ 15 = 32768" by simp_all
  have "uint (drop_bit 15 (word_of_int (int a - int b) :: 16 word)) = (if a < b then 1 else 0)"
    by (simp only: u p m)
  then show ?thesis unfolding e
    by (cases "a < b") (simp_all add: word_uint_eq_iff)
qed

lemma grow_mask:
  "a < 32768 \<Longrightarrow> b < 32768 \<Longrightarrow> - drop_bit 15 (word_of_nat a - word_of_nat b :: 16 word) = (if a < b then -1 else 0)"
  by (simp add: drop15_sub)

lemma dm_mask:
  assumes "byte d"
  shows "- drop_bit 15 (- d) = (if d = 0 then 0 else -1)"
proof -
  have u: "unat d < 256" using assms by (simp add: byte_def)
  have "drop_bit 15 (word_of_nat 0 - word_of_nat (unat d) :: 16 word) = (if 0 < unat d then 1 else 0)"
    by (rule drop15_sub) (use u in simp_all)
  then show ?thesis by (simp add: unat_eq_zero)
qed

lemma sel_on: "sel (-1) a b = a" unfolding sel_def by (rule bit_word_eqI) (auto simp: bit_simps)
lemma sel_off: "sel 0 a b = b" by (simp add: sel_def)

lemma degx_word:
  assumes "-1 \<le> rh" and "rh < int mu"
  shows "(word_of_nat mu - word_of_int rh + word_of_nat lv :: 16 word) = word_of_nat (nat (int mu - rh) + lv)"
proof -
  have i: "int (nat (int mu - rh) + lv) = int mu - rh + int lv" using assms by simp
  have "(word_of_nat (nat (int mu - rh) + lv) :: 16 word) = word_of_int (int (nat (int mu - rh) + lv))"
    by (simp only: of_int_of_nat_eq)
  also have "\<dots> = word_of_int (int mu - rh + int lv)" by (simp only: i)
  also have "\<dots> = word_of_nat mu - word_of_int rh + word_of_nat lv" by simp
  finally show ?thesis by simp
qed

lemma pmask_rel:
  assumes d: "byte d" and L: "L < 16384" and B: "lv < 16384" and M: "mu < 16384"
    and r1: "-1 \<le> rh" and r2: "rh < int mu"
  shows "pmask d (word_of_nat L) (word_of_nat mu) (word_of_int rh) (word_of_nat lv)
       = (if d \<noteq> 0 \<and> L < nat (int mu - rh) + lv then -1 else 0)"
proof -
  have dx: "nat (int mu - rh) + lv < 32768" using r1 M B by simp
  have Lx: "L < 32768" using L by simp
  show ?thesis
    unfolding pmask_def degx_word[OF r1 r2] dm_mask[OF d] grow_mask[OF Lx dx]
    by simp
qed
end
