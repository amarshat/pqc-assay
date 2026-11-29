theory RM_Chi
  imports Main
begin

unbundle bit_operations_syntax

text \<open>Walsh characters chi n a k = (-1)^<a, k> on n-bit indices, over any commutative ring, and
  their orthogonality: the sum over k < 2^n of chi n a k is 2^n if a = 0 and 0 otherwise.\<close>

text \<open>Walsh characters on n-bit indices, over any commutative ring.\<close>

definition chi :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a::comm_ring_1" where
  "chi n a k = (\<Prod>q<n. if bit a q \<and> bit k q then -1 else 1)"

lemma chi_0[simp]: "chi 0 a k = 1"
  by (simp add: chi_def)

lemma chi_Suc: "chi (Suc n) a k = chi n a k * (if bit a n \<and> bit k n then -1 else 1)"
  by (simp add: chi_def)

lemma bit_high_nat:
  fixes B :: nat
  assumes "B < 2 ^ t" "t \<le> q"
  shows "\<not> bit B q"
proof -
  have "take_bit t B = B" using assms(1) by (simp add: take_bit_nat_eq_self_iff)
  then have "bit B q = bit (take_bit t B) q" by simp
  also have "\<dots> = (q < t \<and> bit B q)" by (rule bit_take_bit_iff)
  finally show ?thesis using assms(2) by simp
qed

lemma bit_pow2_nat: "bit (2 ^ t :: nat) q = (q = t)"
  by (simp add: bit_exp_iff)

lemma bit_split:
  fixes b B :: nat
  assumes "B < 2 ^ t" "b < 2"
  shows "bit (b * 2 ^ t + B) q = (if q < t then bit B q else q = t \<and> b = 1)"
proof (cases "b = 0")
  case True
  then show ?thesis using bit_high_nat[OF assms(1), of q] by (simp add: not_less)
next
  case False
  then have b1: "b = 1" using assms(2) by simp
  have dis: "\<And>n. \<not> bit (2 ^ t :: nat) n \<or> \<not> bit B n"
    using bit_high_nat[OF assms(1)] by (simp add: bit_pow2_nat)
  have "bit (2 ^ t + B) q = (bit (2 ^ t :: nat) q \<or> bit B q)"
    by (rule bit_disjunctive_add_iff[OF dis])
  then have e: "bit (2 ^ t + B) q = (q = t \<or> bit B q)" by (simp only: bit_pow2_nat)
  show ?thesis
  proof (cases "q < t")
    case True then show ?thesis using e b1 by auto
  next
    case False then show ?thesis using e b1 bit_high_nat[OF assms(1), of q] by (auto simp: not_less)
  qed
qed

lemma chi_split:
  fixes b B c0 c :: nat
  assumes "B < 2 ^ t" "b < 2" "c < 2 ^ t" "c0 < 2"
  shows "chi (Suc t) (b * 2 ^ t + B) (c0 * 2 ^ t + c) =
         (if b = 1 \<and> c0 = 1 then -1 else 1) * (chi t B c :: 'a::comm_ring_1)"
proof -
  have "chi t (b * 2 ^ t + B) (c0 * 2 ^ t + c) = (chi t B c :: 'a)"
    unfolding chi_def using bit_split[OF assms(1,2)] bit_split[OF assms(3,4)]
    by (intro prod.cong) auto
  then show ?thesis
    using bit_split[OF assms(1,2), of t] bit_split[OF assms(3,4), of t]
    by (simp add: chi_Suc mult.commute)
qed

lemma chi_comm: "chi n a k = chi n k a"
  unfolding chi_def by (intro prod.cong) auto

lemma chi_mult: "chi n a k * chi n b k = (chi n (a XOR b) k :: 'a::comm_ring_1)"
  unfolding chi_def prod.distrib[symmetric] by (intro prod.cong) (auto simp: bit_xor_iff)

lemma sum_pow2_split:
  fixes g :: "nat \<Rightarrow> 'a::comm_monoid_add"
  shows "(\<Sum>k<2 ^ Suc n. g k) = (\<Sum>k<2 ^ n. g k) + (\<Sum>k<2 ^ n. g (2 ^ n + k))"
proof -
  have c: "(\<Sum>k\<in>{0..<2 ^ n}. g k) + (\<Sum>k\<in>{2 ^ n..<2 ^ Suc n}. g k) = (\<Sum>k\<in>{0..<2 ^ Suc n}. g k)"
    by (rule sum.atLeastLessThan_concat) simp_all
  have r: "(\<Sum>k\<in>{2 ^ n..<2 ^ Suc n}. g k) = (\<Sum>k<2 ^ n. g (2 ^ n + k))"
    by (rule sum.reindex_bij_witness[of _ "\<lambda>k. 2 ^ n + k" "\<lambda>k. k - 2 ^ n"]) auto
  show ?thesis using c r by (simp only: lessThan_atLeast0)
qed

lemma chi_sum:
  fixes a :: nat
  assumes "a < 2 ^ n"
  shows "(\<Sum>k<2 ^ n. chi n a k) = (if a = 0 then 2 ^ n else (0 :: 'a::comm_ring_1))"
  using assms
proof (induction n arbitrary: a)
  case 0 then show ?case by simp
next
  case (Suc n)
  define b a' where "b = a div 2 ^ n" "a' = a mod 2 ^ n"
  have b2: "b < 2" using Suc.prems by (simp add: b_a'_def less_mult_imp_div_less)
  have a'n: "a' < 2 ^ n" by (simp add: b_a'_def)
  have a_eq: "a = b * 2 ^ n + a'" using div_mult_mod_eq[of a "2 ^ n"] by (simp add: b_a'_def)
  have lo: "\<And>k. k < 2 ^ n \<Longrightarrow> chi (Suc n) a k = (chi n a' k :: 'a)"
  proof -
    fix k :: nat assume k: "k < 2 ^ n"
    have "chi (Suc n) (b * 2 ^ n + a') (0 * 2 ^ n + k) = (if b = 1 \<and> (0::nat) = 1 then -1 else 1) * (chi n a' k :: 'a)"
      by (rule chi_split[OF a'n b2 k]) simp
    then show "chi (Suc n) a k = (chi n a' k :: 'a)" by (simp only: a_eq[symmetric]) simp
  qed
  have hi: "\<And>k. k < 2 ^ n \<Longrightarrow> chi (Suc n) a (2 ^ n + k) = (if b = 1 then -1 else 1) * (chi n a' k :: 'a)"
  proof -
    fix k :: nat assume k: "k < 2 ^ n"
    have "chi (Suc n) (b * 2 ^ n + a') (1 * 2 ^ n + k) = (if b = 1 \<and> (1::nat) = 1 then -1 else 1) * (chi n a' k :: 'a)"
      by (rule chi_split[OF a'n b2 k]) simp
    then show "chi (Suc n) a (2 ^ n + k) = (if b = 1 then -1 else 1) * (chi n a' k :: 'a)"
      by (simp only: a_eq[symmetric] mult_1) simp
  qed
  have "(\<Sum>k<2 ^ Suc n. chi (Suc n) a k) =
        (\<Sum>k<2 ^ n. chi (Suc n) a k) + (\<Sum>k<2 ^ n. (chi (Suc n) a (2 ^ n + k) :: 'a))"
    by (rule sum_pow2_split)
  also have "\<dots> = (\<Sum>k<2 ^ n. chi n a' k) + (\<Sum>k<2 ^ n. (if b = 1 then -1 else 1) * (chi n a' k :: 'a))"
    using lo hi by (intro arg_cong2[where f = "(+)"] sum.cong) simp_all
  also have "\<dots> = (\<Sum>k<2 ^ n. chi n a' k) + (if b = 1 then -1 else 1) * (\<Sum>k<2 ^ n. (chi n a' k :: 'a))"
    by (simp only: sum_distrib_left)
  also have "\<dots> = (if a = 0 then 2 ^ Suc n else 0)"
    using Suc.IH[OF a'n] b2 a_eq by (cases "b = 1") auto
  finally show ?case .
qed


end
