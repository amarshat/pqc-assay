theory RM_FHT
  imports RM_Chi
begin

text \<open>The decoder's in-place fast Hadamard transform: h+1 passes of the butterfly hstep on 2^(h+1)
  entries compute the Walsh-Hadamard transform, entry a being the sum over c of chi a c * f c.
  The index bookkeeping (no bit reversal) is proved for every intermediate pass.\<close>

text \<open>One butterfly pass on 2^(h+1) entries, as the C runs it: entry i < 2^h is f(2i) + f(2i+1),
  entry 2^h + i is f(2i) - f(2i+1).\<close>

definition hstep :: "nat \<Rightarrow> (nat \<Rightarrow> 'a::comm_ring_1) \<Rightarrow> nat \<Rightarrow> 'a" where
  "hstep h f i = (if i < 2 ^ h then f (2 * i) + f (2 * i + 1)
                  else f (2 * (i - 2 ^ h)) - f (2 * (i - 2 ^ h) + 1))"

lemma hstep_passes:
  assumes "t + s = Suc h" "B < 2 ^ t" "H < 2 ^ s"
  shows "(hstep h ^^ t) f (B * 2 ^ s + H) = (\<Sum>c<2 ^ t. chi t B c * f (H * 2 ^ t + c))"
  using assms
proof (induction t arbitrary: s B H)
  case 0 then show ?case by simp
next
  case (Suc t)
  define b B' where "b = B div 2 ^ t" "B' = B mod 2 ^ t"
  have b2: "b < 2" using Suc.prems(2) by (simp add: b_B'_def less_mult_imp_div_less)
  have B't: "B' < 2 ^ t" by (simp add: b_B'_def)
  have B_eq: "B = b * 2 ^ t + B'" using div_mult_mod_eq[of B "2 ^ t"] by (simp add: b_B'_def)
  have h_eq: "h = t + s" using Suc.prems(1) by simp
  define j where "j = B' * 2 ^ s + H"
  have j_lt: "j < 2 ^ h"
  proof -
    have "B' * 2 ^ s + H < B' * 2 ^ s + 2 ^ s" using Suc.prems(3) by simp
    also have "\<dots> = (B' + 1) * 2 ^ s" by simp
    also have "\<dots> \<le> 2 ^ t * 2 ^ s" using B't by (intro mult_right_mono) auto
    finally show ?thesis by (simp add: j_def h_eq power_add)
  qed
  have i_eq: "B * 2 ^ s + H = b * 2 ^ h + j"
    by (simp add: B_eq j_def h_eq power_add algebra_simps)
  have twoj: "\<And>c0. c0 < 2 \<Longrightarrow> 2 * j + c0 = B' * 2 ^ Suc s + (2 * H + c0)"
    by (simp add: j_def algebra_simps)
  have H2: "\<And>c0. c0 < 2 \<Longrightarrow> 2 * H + c0 < 2 ^ Suc s" using Suc.prems(3) by auto
  have ts: "t + Suc s = Suc h" using Suc.prems(1) by simp
  have IH: "\<And>c0. c0 < 2 \<Longrightarrow> (hstep h ^^ t) f (2 * j + c0) =
              (\<Sum>c<2 ^ t. chi t B' c * f ((2 * H + c0) * 2 ^ t + c))"
  proof -
    fix c0 :: nat assume c0: "c0 < 2"
    show "(hstep h ^^ t) f (2 * j + c0) = (\<Sum>c<2 ^ t. chi t B' c * f ((2 * H + c0) * 2 ^ t + c))"
      unfolding twoj[OF c0] by (rule Suc.IH[OF ts B't H2[OF c0]])
  qed
  define g where "g c0 = (\<Sum>c<2 ^ t. chi t B' c * f ((2 * H + c0) * 2 ^ t + c))" for c0
  have step: "(hstep h ^^ Suc t) f (B * 2 ^ s + H) = g 0 + (if b = 1 then -1 else 1) * g 1"
  proof (cases "b = 1")
    case True
    then have "\<not> b * 2 ^ h + j < 2 ^ h" by simp
    then show ?thesis
      using IH[of 0] IH[of 1] True by (simp add: i_eq hstep_def g_def)
  next
    case False
    then have "b = 0" using b2 by simp
    then show ?thesis
      using IH[of 0] IH[of 1] j_lt by (simp add: i_eq hstep_def g_def)
  qed
  have lo: "\<And>c. c < 2 ^ t \<Longrightarrow> chi (Suc t) B c = (chi t B' c :: 'a)"
  proof -
    fix c :: nat assume c: "c < 2 ^ t"
    have "chi (Suc t) (b * 2 ^ t + B') (0 * 2 ^ t + c) = (if b = 1 \<and> (0::nat) = 1 then -1 else 1) * (chi t B' c :: 'a)"
      by (rule chi_split[OF B't b2 c]) simp
    then show "chi (Suc t) B c = (chi t B' c :: 'a)" by (simp only: B_eq[symmetric]) simp
  qed
  have hi: "\<And>c. c < 2 ^ t \<Longrightarrow> chi (Suc t) B (2 ^ t + c) = (if b = 1 then -1 else 1) * (chi t B' c :: 'a)"
  proof -
    fix c :: nat assume c: "c < 2 ^ t"
    have "chi (Suc t) (b * 2 ^ t + B') (1 * 2 ^ t + c) = (if b = 1 \<and> (1::nat) = 1 then -1 else 1) * (chi t B' c :: 'a)"
      by (rule chi_split[OF B't b2 c]) simp
    then show "chi (Suc t) B (2 ^ t + c) = (if b = 1 then -1 else 1) * (chi t B' c :: 'a)"
      by (simp only: B_eq[symmetric] mult_1) simp
  qed
  have idx0: "\<And>c. H * 2 ^ Suc t + c = (2 * H + 0) * 2 ^ t + c" by simp
  have idx1: "\<And>c. H * 2 ^ Suc t + (2 ^ t + c) = (2 * H + 1) * 2 ^ t + c" by (simp add: algebra_simps)
  have e0: "\<And>c. c < 2 ^ t \<Longrightarrow> chi (Suc t) B c * f (H * 2 ^ Suc t + c) = chi t B' c * f ((2 * H + 0) * 2 ^ t + c)"
    using lo idx0 by metis
  have e1: "\<And>c. c < 2 ^ t \<Longrightarrow> chi (Suc t) B (2 ^ t + c) * f (H * 2 ^ Suc t + (2 ^ t + c))
             = (if b = 1 then -1 else 1) * (chi t B' c * f ((2 * H + 1) * 2 ^ t + c))"
    using hi idx1 by (metis mult.assoc)
  have "(\<Sum>c<2 ^ Suc t. chi (Suc t) B c * f (H * 2 ^ Suc t + c))
      = (\<Sum>c<2 ^ t. chi (Suc t) B c * f (H * 2 ^ Suc t + c))
        + (\<Sum>c<2 ^ t. chi (Suc t) B (2 ^ t + c) * f (H * 2 ^ Suc t + (2 ^ t + c)))"
    by (rule sum_pow2_split)
  also have "\<dots> = (\<Sum>c<2 ^ t. chi t B' c * f ((2 * H + 0) * 2 ^ t + c))
        + (\<Sum>c<2 ^ t. (if b = 1 then -1 else 1) * (chi t B' c * f ((2 * H + 1) * 2 ^ t + c)))"
    by (intro arg_cong2[where f = "(+)"] sum.cong refl) (simp_all only: lessThan_iff e0 e1)
  also have "\<dots> = g 0 + (if b = 1 then -1 else 1) * g 1"
    unfolding g_def by (simp only: sum_distrib_left)
  finally have "(\<Sum>c<2 ^ Suc t. chi (Suc t) B c * f (H * 2 ^ Suc t + c)) = g 0 + (if b = 1 then -1 else 1) * g 1" .
  then show ?case using step by simp
qed

corollary hstep_full:
  assumes "a < 2 ^ Suc h"
  shows "(hstep h ^^ Suc h) f a = (\<Sum>c<2 ^ Suc h. chi (Suc h) a c * f c)"
  using hstep_passes[of "Suc h" 0 h a 0 f] assms by simp

end
