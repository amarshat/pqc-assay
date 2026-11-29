theory RM_Core
  imports RM_Chi
begin

text \<open>The coding-theory core of HQC's RM(1,7) decoder, over the integers. A message is a top bit
  m7 and seven low bits ml; its codeword bit at position k < 128 is m7 xor <ml, k>, i.e. the bit
  whose sign (-1)^bit is s(m7) * chi 7 ml k. The received word has M copies r j k. The decoder's
  transform at a is T a = sum_k chi 7 a k * cnt k - [a = 0] * 64 M, with cnt k the number of
  copies with bit k set.\<close>

definition sgn_b :: "bool \<Rightarrow> int" where "sgn_b b = (if b then -1 else 1)"

definition cnt :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> int" where
  "cnt M r k = (\<Sum>j<M. of_bool (r j k))"

definition T :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> int" where
  "T M r a = (\<Sum>k<128. chi 7 a k * cnt M r k) - (if a = 0 then 64 * int M else 0)"

definition cw :: "bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "cw m7 ml k = (m7 \<noteq> (chi 7 ml k = (-1 :: int)))"

definition wt :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> int" where
  "wt M r m7 ml = (\<Sum>j<M. \<Sum>k<128. of_bool (r j k \<noteq> cw m7 ml k))"

lemma chi_pm1: "(chi n a k :: int) = 1 \<or> (chi n a k :: int) = -1"
proof (induction n)
  case 0 then show ?case by simp
next
  case (Suc n) then show ?case by (auto simp: chi_Suc)
qed

lemma abs_chi: "\<bar>chi n a k :: int\<bar> = 1"
  using chi_pm1[of n a k] by auto

lemma sgn_b_of_bool: "sgn_b b = 1 - 2 * of_bool b"
  by (simp add: sgn_b_def)

lemma sgn_cw: "sgn_b (cw m7 ml k) = sgn_b m7 * chi 7 ml k"
  using chi_pm1[of 7 ml k] by (auto simp: sgn_b_def cw_def)

lemma sgn_r: "sgn_b (r j k) = sgn_b (cw m7 ml k) * sgn_b (r j k \<noteq> cw m7 ml k)"
  by (auto simp: sgn_b_def)

lemma chi_sum_128: "a < 128 \<Longrightarrow> (\<Sum>k<128. chi 7 a k) = (if a = 0 then 128 else (0 :: int))"
  using chi_sum[of a 7, where 'a = int] by simp

lemma xor_lt_pow2:
  fixes a b :: nat
  assumes "a < 2 ^ n" "b < 2 ^ n"
  shows "a XOR b < 2 ^ n"
proof -
  have "take_bit n (a XOR b) = take_bit n a XOR take_bit n b" by (rule take_bit_xor)
  also have "\<dots> = a XOR b"
  proof -
    have "take_bit n a = a" "take_bit n b = b" using assms by (simp_all add: take_bit_nat_eq_self_iff)
    then show ?thesis by simp
  qed
  finally have "a XOR b = take_bit n (a XOR b)" by simp
  also have "\<dots> < 2 ^ n" by (rule take_bit_nat_less_exp)
  finally show ?thesis .
qed

lemma xor_zero_iff: "(a XOR b = (0::nat)) = (a = b)"
  by (simp add: bit_eq_iff bit_xor_iff)

lemma xor_lt_128: "a < 128 \<Longrightarrow> b < (128 :: nat) \<Longrightarrow> a XOR b < 128"
  using xor_lt_pow2[of a 7 b] by simp

text \<open>Step 1: 2 T a = - sum_j sum_k s(r j k) chi a k.\<close>

lemma sum2_lin:
  fixes x y :: "nat \<Rightarrow> nat \<Rightarrow> int"
  shows "(\<Sum>j<M. \<Sum>k<128. x j k - 2 * y j k) = (\<Sum>j<M. \<Sum>k<128. x j k) - 2 * (\<Sum>j<M. \<Sum>k<128. y j k)"
  by (simp only: sum_subtractf sum_distrib_left)

lemma two_T:
  assumes "a < 128"
  shows "2 * T M r a = - (\<Sum>j<M. \<Sum>k<128. sgn_b (r j k) * chi 7 a k)"
proof -
  have pt: "\<And>j k. sgn_b (r j k) * chi 7 a k = chi 7 a k - 2 * (of_bool (r j k) * chi 7 a k)"
    by (simp add: sgn_b_def)
  have "(\<Sum>j<M. \<Sum>k<128. sgn_b (r j k) * chi 7 a k)
        = (\<Sum>j<M. \<Sum>k<128. chi 7 a k) - 2 * (\<Sum>j<M. \<Sum>k<128. of_bool (r j k) * chi 7 a k)"
    by (simp only: pt sum2_lin)
  also have "(\<Sum>j<M. \<Sum>k<128. chi 7 a k) = (if a = 0 then 128 * int M else (0 :: int))"
    using chi_sum_128[OF assms] by simp
  also have "(\<Sum>j<M. \<Sum>k<128. of_bool (r j k) * chi 7 a k) = (\<Sum>k<128. chi 7 a k * cnt M r k)"
  proof -
    have "(\<Sum>k<128. chi 7 a k * cnt M r k) = (\<Sum>k<128. \<Sum>j<M. chi 7 a k * of_bool (r j k))"
      by (simp only: cnt_def sum_distrib_left)
    also have "\<dots> = (\<Sum>j<M. \<Sum>k<128. chi 7 a k * of_bool (r j k))"
      by (rule sum.swap)
    finally show ?thesis by (simp only: mult.commute)
  qed
  finally show ?thesis by (simp add: T_def algebra_simps)
qed

definition X :: "nat \<Rightarrow> (nat \<Rightarrow> nat \<Rightarrow> bool) \<Rightarrow> bool \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> int" where
  "X M r m7 ml a = (\<Sum>j<M. \<Sum>k<128. of_bool (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k)"

lemma two_T_X:
  assumes "a < 128" "ml < 128"
  shows "2 * T M r a = - sgn_b m7 * ((if a = ml then 128 * int M else 0) - 2 * X M r m7 ml a)"
proof -
  have prod: "\<And>k. chi 7 ml k * chi 7 a k = (chi 7 (a XOR ml) k :: int)"
    by (simp add: chi_mult xor.commute)
  have pt: "\<And>j k. sgn_b (r j k) * chi 7 a k
      = sgn_b m7 * (sgn_b (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k)"
  proof -
    fix j k
    show "sgn_b (r j k) * chi 7 a k = sgn_b m7 * (sgn_b (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k)"
      by (simp only: sgn_r[of r j k m7 ml] sgn_cw prod[symmetric] ac_simps)
  qed
  have pt2: "\<And>j k. sgn_b (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k
      = chi 7 (a XOR ml) k - 2 * (of_bool (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k)"
    by (simp add: sgn_b_def)
  have "(\<Sum>j<M. \<Sum>k<128. sgn_b (r j k) * chi 7 a k)
      = sgn_b m7 * (\<Sum>j<M. \<Sum>k<128. sgn_b (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k)"
    by (simp only: pt sum_distrib_left)
  also have "(\<Sum>j<M. \<Sum>k<128. sgn_b (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k)
      = (\<Sum>j<M. \<Sum>k<128. chi 7 (a XOR ml) k) - 2 * X M r m7 ml a"
    unfolding X_def by (simp only: pt2 sum2_lin)
  also have "(\<Sum>j<M. \<Sum>k<128. chi 7 (a XOR ml) k) = (if a = ml then 128 * int M else (0 :: int))"
    using chi_sum_128[OF xor_lt_128[OF assms]] by (simp add: xor_zero_iff)
  finally show ?thesis using two_T[OF assms(1), of M r] by simp
qed

lemma abs_X: "\<bar>X M r m7 ml a\<bar> \<le> wt M r m7 ml"
proof -
  have "\<bar>X M r m7 ml a\<bar> \<le> (\<Sum>j<M. \<Sum>k<128. \<bar>of_bool (r j k \<noteq> cw m7 ml k) * chi 7 (a XOR ml) k\<bar>)"
    unfolding X_def by (rule order_trans[OF sum_abs]) (intro sum_mono sum_abs)
  also have "\<dots> = wt M r m7 ml"
    unfolding wt_def by (intro sum.cong refl) (simp add: abs_mult abs_chi)
  finally show ?thesis .
qed

text \<open>Main facts: the true position carries 64 M - X with the sign of m7, every other position
  at most the weight.\<close>

theorem T_true:
  assumes "ml < 128"
  shows "T M r ml = sgn_b (\<not> m7) * (64 * int M - X M r m7 ml ml)"
  using two_T_X[OF assms assms, of M r m7] by (auto simp: sgn_b_def)

theorem T_other:
  assumes "a < 128" "ml < 128" "a \<noteq> ml"
  shows "\<bar>T M r a\<bar> \<le> wt M r m7 ml"
proof -
  have "2 * T M r a = sgn_b m7 * (2 * X M r m7 ml a)"
    using two_T_X[OF assms(1,2), of M r m7] assms(3) by simp
  then have "\<bar>T M r a\<bar> = \<bar>X M r m7 ml a\<bar>"
    by (auto simp: sgn_b_def)
  then show ?thesis using abs_X by simp
qed

theorem T_unique_peak:
  assumes "ml < 128" "a < 128" "a \<noteq> ml" "wt M r m7 ml < 32 * int M"
  shows "\<bar>T M r a\<bar> < \<bar>T M r ml\<bar>"
    and "(T M r ml > 0) = m7"
proof -
  have x: "\<bar>X M r m7 ml ml\<bar> \<le> wt M r m7 ml" by (rule abs_X)
  have pos: "64 * int M - X M r m7 ml ml > wt M r m7 ml" using x assms(4) by linarith
  have w0: "wt M r m7 ml \<ge> 0" unfolding wt_def by (intro sum_nonneg) auto
  have tt: "T M r ml = sgn_b (\<not> m7) * (64 * int M - X M r m7 ml ml)"
    by (rule T_true[OF assms(1)])
  have "\<bar>T M r ml\<bar> = 64 * int M - X M r m7 ml ml"
    using tt pos w0 by (cases m7) (simp_all add: sgn_b_def)
  then show "\<bar>T M r a\<bar> < \<bar>T M r ml\<bar>" using T_other[OF assms(2,1,3), of M r m7] pos by linarith
  show "(T M r ml > 0) = m7"
    using tt pos w0 by (cases m7) (simp_all add: sgn_b_def)
qed

end
