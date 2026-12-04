theory GF8_Ring
  imports GF8_Basis
begin

section \<open>Linearity\<close>

lemma xtimew_xor: "xtimew (xor u v) = xor (xtimew u) (xtimew v)"
  by (rule bit_word_eqI) (auto simp: xtimew_def bit_simps)

lemma xtimew_0: "xtimew 0 = 0" by (simp add: xtimew_def)

text \<open>The Horner fold, generalised over its start value and bit list.\<close>
definition hstep :: "8 word \<Rightarrow> 8 word \<Rightarrow> 8 word \<Rightarrow> nat \<Rightarrow> 8 word" where
  "hstep a b acc i = xor (xtimew acc) (if bit b i then a else 0)"

lemma gfmulw_hstep: "gfmulw a b = foldl (hstep a b) 0 [7, 6, 5, 4, 3, 2, 1, 0]"
  by (simp add: gfmulw_def hstep_def)

lemma fold_xor_left:
  "foldl (hstep (xor a c) b) (xor u v) js = xor (foldl (hstep a b) u js) (foldl (hstep c b) v js)"
proof (induction js arbitrary: u v)
  case Nil then show ?case by simp
next
  case (Cons i js)
  have "hstep (xor a c) b (xor u v) i = xor (hstep a b u i) (hstep c b v i)"
    by (auto simp: hstep_def xtimew_xor ac_simps)
  then show ?case using Cons by simp
qed

lemma fold_xor_right:
  "foldl (hstep a (xor b c)) (xor u v) js = xor (foldl (hstep a b) u js) (foldl (hstep a c) v js)"
proof (induction js arbitrary: u v)
  case Nil then show ?case by simp
next
  case (Cons i js)
  have "hstep a (xor b c) (xor u v) i = xor (hstep a b u i) (hstep a c v i)"
    by (auto simp: hstep_def xtimew_xor bit_simps ac_simps)
  then show ?case using Cons by simp
qed

lemma gfmulw_xor_left: "gfmulw (xor a c) b = xor (gfmulw a b) (gfmulw c b)"
proof -
  have z: "xor 0 0 = (0::8 word)" by simp
  have "foldl (hstep (xor a c) b) (xor 0 0) [7, 6, 5, 4, 3, 2, 1, 0] = xor (foldl (hstep a b) 0 [7, 6, 5, 4, 3, 2, 1, 0]) (foldl (hstep c b) 0 [7, 6, 5, 4, 3, 2, 1, 0])"
    by (rule fold_xor_left)
  then show ?thesis by (simp only: z gfmulw_hstep)
qed

lemma gfmulw_xor_right: "gfmulw a (xor b c) = xor (gfmulw a b) (gfmulw a c)"
proof -
  have z: "xor 0 0 = (0::8 word)" by simp
  have "foldl (hstep a (xor b c)) (xor 0 0) [7, 6, 5, 4, 3, 2, 1, 0] = xor (foldl (hstep a b) 0 [7, 6, 5, 4, 3, 2, 1, 0]) (foldl (hstep a c) 0 [7, 6, 5, 4, 3, 2, 1, 0])"
    by (rule fold_xor_right)
  then show ?thesis by (simp only: z gfmulw_hstep)
qed

section \<open>Linear maps are fixed by the basis bytes 2^i\<close>

lemma take_bit_Suc_xor:
  "take_bit (Suc k) (a::8 word) = xor (take_bit k a) (if bit a k then 2 ^ k else 0)"
  by (rule bit_word_eqI) (auto simp: bit_simps less_Suc_eq)

definition xsum :: "(nat \<Rightarrow> 8 word) \<Rightarrow> nat \<Rightarrow> 8 word" where
  "xsum f k = foldl (\<lambda>acc i. xor acc (f i)) 0 [0..<k]"

lemma xsum_Suc: "xsum f (Suc k) = xor (xsum f k) (f k)"
  by (simp add: xsum_def)

lemma take_bit_xsum: "take_bit k (a::8 word) = xsum (\<lambda>i. if bit a i then 2 ^ i else 0) k"
  by (induction k) (simp_all add: xsum_Suc take_bit_Suc_xor xsum_def)

definition linw :: "(8 word \<Rightarrow> 8 word) \<Rightarrow> bool" where
  "linw h \<longleftrightarrow> (\<forall>x y. h (xor x y) = xor (h x) (h y))"

lemma linw_0: "linw h \<Longrightarrow> h 0 = 0"
  unfolding linw_def by (metis xor_self_eq)

lemma linw_xsum: "linw h \<Longrightarrow> h (xsum f k) = xsum (\<lambda>i. h (f i)) k"
  by (induction k) (simp_all add: xsum_Suc linw_0 xsum_def[of _ 0], simp add: linw_def)

lemma linw_ext:
  assumes "linw hA" "linw hB" "\<And>i. i < 8 \<Longrightarrow> hA (2 ^ i) = hB (2 ^ i)"
  shows "hA a = hB a"
proof -
  have t8: "take_bit 8 a = a"
    by (rule bit_word_eqI) (auto simp: bit_take_bit_iff dest: bit_imp_le_length)
  have a: "a = xsum (\<lambda>i. if bit a i then 2 ^ i else 0) 8"
    using take_bit_xsum[of 8 a] t8 by simp
  have e: "\<And>h. linw h \<Longrightarrow> h a = xsum (\<lambda>i. if bit a i then h (2 ^ i) else 0) 8"
  proof -
    fix h assume l: "linw h"
    have h0: "h 0 = 0" by (rule linw_0[OF l])
    have fe: "(\<lambda>i. h (if bit a i then 2 ^ i else 0)) = (\<lambda>i. if bit a i then h (2 ^ i) else 0)"
      using h0 by (auto simp: fun_eq_iff)
    have "h a = xsum (\<lambda>i. h (if bit a i then 2 ^ i else 0)) 8" by (subst a) (rule linw_xsum[OF l])
    then show "h a = xsum (\<lambda>i. if bit a i then h (2 ^ i) else 0) 8" by (simp only: fe)
  qed
  have "xsum (\<lambda>i. if bit a i then hA (2 ^ i) else 0) 8 = xsum (\<lambda>i. if bit a i then hB (2 ^ i) else 0) 8"
    unfolding xsum_def by (rule foldl_cong) (use assms(3) in auto)
  then show ?thesis using e[OF assms(1)] e[OF assms(2)] by simp
qed

lemma linw_mul_left: "linw (\<lambda>x. gfmulw x b)" by (simp add: linw_def gfmulw_xor_left)
lemma linw_mul_right: "linw (\<lambda>x. gfmulw a x)" by (simp add: linw_def gfmulw_xor_right)

section \<open>Basis checks, from the literal products of GF8_Basis\<close>

lemma less8: "i < (8::nat) \<Longrightarrow> i = 0 \<or> i = 1 \<or> i = 2 \<or> i = 3 \<or> i = 4 \<or> i = 5 \<or> i = 6 \<or> i = 7"
  by auto

lemma basis_comm: "i < 8 \<Longrightarrow> j < 8 \<Longrightarrow> gfmulw (2 ^ i) (2 ^ j) = gfmulw (2 ^ j) (2 ^ i)"
  by (elim less8[elim_format] disjE) (simp_all add: M_facts)

lemma basis_one: "i < 8 \<Longrightarrow> gfmulw (2 ^ i) 1 = 2 ^ i"
  by (elim less8[elim_format] disjE) (simp_all add: M_facts)

lemma basis_assoc: "i < 8 \<Longrightarrow> j < 8 \<Longrightarrow> k < 8 \<Longrightarrow>
    gfmulw (gfmulw (2 ^ i) (2 ^ j)) (2 ^ k) = gfmulw (2 ^ i) (gfmulw (2 ^ j) (2 ^ k))"
  by (elim less8[elim_format] disjE) (simp_all add: M_facts)

section \<open>Ring laws\<close>

lemma linw_comp: "linw f \<Longrightarrow> linw g \<Longrightarrow> linw (\<lambda>x. f (g x))"
  by (simp add: linw_def)

lemma gfmulw_comm: "gfmulw a b = gfmulw b a"
proof (rule linw_ext[OF linw_mul_left linw_mul_right])
  fix i :: nat assume i: "i < 8"
  show "gfmulw (2 ^ i) b = gfmulw b (2 ^ i)"
  proof (rule linw_ext[OF linw_mul_right linw_mul_left])
    fix j :: nat assume "j < 8"
    then show "gfmulw (2 ^ i) (2 ^ j) = gfmulw (2 ^ j) (2 ^ i)" using basis_comm i by blast
  qed
qed

lemma gfmulw_assoc: "gfmulw (gfmulw a b) c = gfmulw a (gfmulw b c)"
proof (rule linw_ext[where hA = "\<lambda>x. gfmulw (gfmulw x b) c" and hB = "\<lambda>x. gfmulw x (gfmulw b c)"])
  show "linw (\<lambda>x. gfmulw (gfmulw x b) c)" by (rule linw_comp[OF linw_mul_left linw_mul_left])
  show "linw (\<lambda>x. gfmulw x (gfmulw b c))" by (rule linw_mul_left)
  fix i :: nat assume i: "i < 8"
  show "gfmulw (gfmulw (2 ^ i) b) c = gfmulw (2 ^ i) (gfmulw b c)"
  proof (rule linw_ext[where hA = "\<lambda>y. gfmulw (gfmulw (2 ^ i) y) c" and hB = "\<lambda>y. gfmulw (2 ^ i) (gfmulw y c)"])
    show "linw (\<lambda>y. gfmulw (gfmulw (2 ^ i) y) c)" by (rule linw_comp[OF linw_mul_left linw_mul_right])
    show "linw (\<lambda>y. gfmulw (2 ^ i) (gfmulw y c))" by (rule linw_comp[OF linw_mul_right linw_mul_left])
    fix j :: nat assume j: "j < 8"
    show "gfmulw (gfmulw (2 ^ i) (2 ^ j)) c = gfmulw (2 ^ i) (gfmulw (2 ^ j) c)"
    proof (rule linw_ext[where hA = "\<lambda>z. gfmulw (gfmulw (2 ^ i) (2 ^ j)) z" and hB = "\<lambda>z. gfmulw (2 ^ i) (gfmulw (2 ^ j) z)"])
      show "linw (\<lambda>z. gfmulw (gfmulw (2 ^ i) (2 ^ j)) z)" by (rule linw_mul_right)
      show "linw (\<lambda>z. gfmulw (2 ^ i) (gfmulw (2 ^ j) z))" by (rule linw_comp[OF linw_mul_right linw_mul_right])
      fix k :: nat assume "k < 8"
      then show "gfmulw (gfmulw (2 ^ i) (2 ^ j)) (2 ^ k) = gfmulw (2 ^ i) (gfmulw (2 ^ j) (2 ^ k))"
        using basis_assoc i j by blast
    qed
  qed
qed

lemma gfmulw_one: "gfmulw a 1 = a"
proof (rule linw_ext[where hA = "\<lambda>x. gfmulw x 1" and hB = "\<lambda>x. x"])
  show "linw (\<lambda>x. gfmulw x 1)" by (rule linw_mul_left)
  show "linw (\<lambda>x. x)" by (simp add: linw_def)
  fix i :: nat assume "i < 8" then show "gfmulw (2 ^ i) 1 = 2 ^ i" by (rule basis_one)
qed

lemma gfmulw_zero: "gfmulw a 0 = 0"
  using linw_0[OF linw_mul_right] .

end
