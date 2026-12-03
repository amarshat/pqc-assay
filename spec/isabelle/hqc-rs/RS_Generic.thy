theory RS_Generic
  imports "HOL-Computational_Algebra.Polynomial"
begin

text \<open>Reed-Solomon decoding facts over an arbitrary field. A word of length n is a list; its
  polynomial is Poly w (coefficient j is w ! j). The code has roots a^1 .. a^(2t). Positions are
  0 .. n-1, and a has distinct powers a^0 .. a^(n-1).\<close>

section \<open>Words as polynomials\<close>

lemma Poly_map2_plus:
  "length xs = length ys \<Longrightarrow> Poly (map2 (+) xs ys) = Poly xs + Poly ys"
proof (induction xs arbitrary: ys)
  case Nil then show ?case by simp
next
  case (Cons x xs)
  then obtain y ys' where "ys = y # ys'" by (cases ys) auto
  with Cons show ?case by simp
qed

text \<open>S1: syndromes see only the error. r = c + e coefficientwise.\<close>
lemma syndrome_error_only:
  fixes c e :: "'a::field list"
  assumes len: "length e = length c"
    and code: "poly (Poly c) x = 0"
  shows "poly (Poly (map2 (+) c e)) x = poly (Poly e) x"
  using len code by (simp add: Poly_map2_plus)

section \<open>Error locator\<close>

definition locator :: "'a::field \<Rightarrow> nat set \<Rightarrow> 'a poly" where
  "locator a E = (\<Prod>j\<in>E. [:1, - (a ^ j):])"

lemma poly_locator: "poly (locator a E) x = (\<Prod>j\<in>E. 1 - a ^ j * x)"
  by (simp add: locator_def poly_prod mult.commute)

text \<open>S2: with a nonzero and its powers below n distinct, the locator of E \<subseteq> {..<n} vanishes at
  a^-k (k < n) exactly when k \<in> E.\<close>
lemma locator_root_iff:
  fixes a :: "'a::field"
  assumes a: "a \<noteq> 0" and inj: "inj_on (\<lambda>j. a ^ j) {..<n}"
    and E: "E \<subseteq> {..<n}" and k: "k < n"
  shows "poly (locator a E) (inverse (a ^ k)) = 0 \<longleftrightarrow> k \<in> E"
proof -
  have fin: "finite E" using E finite_subset by blast
  have "poly (locator a E) (inverse (a ^ k)) = 0 \<longleftrightarrow> (\<exists>j\<in>E. a ^ j * inverse (a ^ k) = 1)"
    using fin by (simp add: poly_locator prod_zero_iff)
  also have "\<dots> \<longleftrightarrow> (\<exists>j\<in>E. a ^ j = a ^ k)"
    using a by (auto simp: field_simps)
  also have "\<dots> \<longleftrightarrow> k \<in> E"
  proof
    assume "\<exists>j\<in>E. a ^ j = a ^ k"
    then obtain j where j: "j \<in> E" "a ^ j = a ^ k" by blast
    then have "j = k" using inj E k by (auto dest: inj_onD)
    then show "k \<in> E" using j by simp
  qed blast
  finally show ?thesis .
qed

section \<open>Forney's formula in HQC's convention\<close>

abbreviation X :: "'a::field poly" where "X \<equiv> [:0, 1:]"

text \<open>Geometric sum: (1 - b x) (1 + b x + .. + b^(t-1) x^(t-1)) = 1 - b^t x^t.\<close>
definition geo :: "'a::field \<Rightarrow> nat \<Rightarrow> 'a poly" where
  "geo b t = (\<Sum>i<t. smult (b ^ i) (X ^ i))"

lemma geo_telescope: "[:1, - b:] * geo b t = 1 - smult (b ^ t) (X ^ t)"
proof (induction t)
  case 0 then show ?case by (simp add: geo_def)
next
  case (Suc t)
  have e: "[:1, - b:] = 1 - smult b X" by (simp add: one_pCons)
  have "[:1, - b:] * geo b (Suc t) = [:1, - b:] * geo b t + [:1, - b:] * smult (b ^ t) (X ^ t)"
    by (simp add: geo_def distrib_left)
  also have "\<dots> = 1 - smult (b ^ t) (X ^ t) + (1 - smult b X) * smult (b ^ t) (X ^ t)"
    using Suc e by simp
  also have "\<dots> = 1 - smult (b ^ Suc t) (X ^ Suc t)"
    by (simp add: algebra_simps smult_add_right smult_diff_right mult.commute)
  finally show ?case .
qed

lemma locator_split:
  assumes "finite E" "j \<in> E"
  shows "locator a E = [:1, - (a ^ j):] * locator a (E - {j})"
  using assms by (simp add: locator_def prod.remove)

lemma smult_sum_right: "smult c (\<Sum>x\<in>A. f x) = (\<Sum>x\<in>A. smult c (f x))"
  by (induct A rule: infinite_finite_induct) (simp_all add: smult_add_right)

lemma X_mult: "X * p = pCons 0 p"
  by (simp add: mult_pCons_left)

lemma coeff_Xpow_mult_low: "m < n \<Longrightarrow> coeff (X ^ n * p) m = 0"
proof (induction n arbitrary: m)
  case 0 then show ?case by simp
next
  case (Suc n)
  have "X ^ Suc n * p = pCons 0 (X ^ n * p)" by (simp add: X_mult mult.assoc)
  then show ?case using Suc by (cases m) simp_all
qed

text \<open>Syndromes S_i = sum over the error positions j of e_j (a^j)^(i+1), i = 0 .. 2t-1, and the
  truncated syndrome polynomial S_0 + S_1 x + .. + S_(t-1) x^(t-1).\<close>
definition synd :: "'a::field \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a" where
  "synd a E e i = (\<Sum>j\<in>E. e j * (a ^ j) ^ (i + 1))"

definition spoly :: "'a::field \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> nat \<Rightarrow> 'a poly" where
  "spoly a E e t = (\<Sum>i<t. smult (synd a E e i) (X ^ i))"

definition omega :: "'a::field \<Rightarrow> nat set \<Rightarrow> (nat \<Rightarrow> 'a) \<Rightarrow> 'a poly" where
  "omega a E e = (\<Sum>j\<in>E. smult (e j * a ^ j) (locator a (E - {j})))"

lemma spoly_geo: "spoly a E e t = (\<Sum>j\<in>E. smult (e j * a ^ j) (geo (a ^ j) t))"
proof -
  have "spoly a E e t = (\<Sum>i<t. \<Sum>j\<in>E. smult (e j * a ^ j * (a ^ j) ^ i) (X ^ i))"
    by (simp add: spoly_def synd_def smult_sum mult.assoc power_Suc2 mult.commute mult.left_commute)
  also have "\<dots> = (\<Sum>j\<in>E. \<Sum>i<t. smult (e j * a ^ j) (smult ((a ^ j) ^ i) (X ^ i)))"
    by (subst sum.swap) simp
  also have "\<dots> = (\<Sum>j\<in>E. smult (e j * a ^ j) (geo (a ^ j) t))"
    by (simp add: geo_def smult_sum_right)
  finally show ?thesis .
qed

text \<open>Key identity: up to degree t, locator * x * S equals x * omega.\<close>
lemma key_coeff:
  assumes fin: "finite E" and m: "m \<le> t"
  shows "coeff (locator a E * (X * spoly a E e t)) m = coeff (X * omega a E e) m"
proof -
  have tm: "\<And>j. j \<in> E \<Longrightarrow> locator a E * (X * smult (e j * a ^ j) (geo (a ^ j) t))
      = X * smult (e j * a ^ j) (locator a (E - {j}))
        - X ^ Suc t * smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j}))"
  proof -
    fix j assume j: "j \<in> E"
    have "locator a E * (X * smult (e j * a ^ j) (geo (a ^ j) t))
          = X * smult (e j * a ^ j) (locator a (E - {j}) * ([:1, - (a ^ j):] * geo (a ^ j) t))"
      by (simp only: locator_split[OF fin j] mult_smult_right mult_smult_left ac_simps)
    also have "\<dots> = X * smult (e j * a ^ j) (locator a (E - {j}) * (1 - smult ((a ^ j) ^ t) (X ^ t)))"
      by (simp only: geo_telescope)
    also have "\<dots> = X * smult (e j * a ^ j) (locator a (E - {j}))
                    - X ^ Suc t * smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j}))"
      by (simp add: algebra_simps smult_diff_right)
    finally show "locator a E * (X * smult (e j * a ^ j) (geo (a ^ j) t))
      = X * smult (e j * a ^ j) (locator a (E - {j}))
        - X ^ Suc t * smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j}))" .
  qed
  have "locator a E * (X * spoly a E e t)
        = (\<Sum>j\<in>E. locator a E * (X * smult (e j * a ^ j) (geo (a ^ j) t)))"
    by (simp add: spoly_geo sum_distrib_left)
  also have "\<dots> = (\<Sum>j\<in>E. X * smult (e j * a ^ j) (locator a (E - {j}))
                  - X ^ Suc t * smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j})))"
    by (rule sum.cong[OF refl]) (rule tm)
  also have "\<dots> = (\<Sum>j\<in>E. X * smult (e j * a ^ j) (locator a (E - {j})))
                  - (\<Sum>j\<in>E. X ^ Suc t * smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j})))"
    by (rule sum_subtractf)
  also have "(\<Sum>j\<in>E. X ^ Suc t * smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j})))
           = X ^ Suc t * (\<Sum>j\<in>E. smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j})))"
    by (simp only: sum_distrib_left)
  also have "(\<Sum>j\<in>E. X * smult (e j * a ^ j) (locator a (E - {j}))) = X * omega a E e"
    by (simp add: omega_def sum_distrib_left)
  finally have eq: "locator a E * (X * spoly a E e t) = X * omega a E e
                  - X ^ Suc t * (\<Sum>j\<in>E. smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j})))" .
  have z: "coeff (X ^ Suc t * (\<Sum>j\<in>E. smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j})))) m = 0"
    using m by (intro coeff_Xpow_mult_low) simp
  have "coeff (locator a E * (X * spoly a E e t)) m
        = coeff (X * omega a E e) m
          - coeff (X ^ Suc t * (\<Sum>j\<in>E. smult (e j * a ^ j * (a ^ j) ^ t) (locator a (E - {j})))) m"
    by (simp only: eq coeff_diff)
  then show ?thesis using z by simp
qed

text \<open>Evaluation at the inverse locator of an error position k.\<close>

lemma locator_other_zero:
  assumes fin: "finite E" and j: "j \<in> E" and k: "k \<in> E" and jk: "j \<noteq> k" and a: "a \<noteq> 0"
  shows "poly (locator a (E - {j})) (inverse (a ^ k)) = 0"
proof -
  have "k \<in> E - {j}" using k jk by simp
  moreover have "1 - a ^ k * inverse (a ^ k) = (0::'a)" using a by simp
  ultimately show ?thesis using fin by (auto simp: poly_locator prod_zero_iff)
qed

lemma omega_eval:
  assumes fin: "finite E" and k: "k \<in> E" and a: "a \<noteq> 0"
  shows "poly (omega a E e) (inverse (a ^ k)) = e k * a ^ k * poly (locator a (E - {k})) (inverse (a ^ k))"
proof -
  have "poly (omega a E e) (inverse (a ^ k))
        = (\<Sum>j\<in>E. e j * a ^ j * poly (locator a (E - {j})) (inverse (a ^ k)))"
    by (simp add: omega_def poly_sum)
  also have "\<dots> = e k * a ^ k * poly (locator a (E - {k})) (inverse (a ^ k))"
    using fin k by (subst sum.remove[of E k]) (auto simp: locator_other_zero[OF fin _ k _ a] intro!: sum.neutral)
  finally show ?thesis .
qed

lemma rest_nonzero:
  assumes a: "a \<noteq> 0" and inj: "inj_on (\<lambda>j. a ^ j) {..<n}" and E: "E \<subseteq> {..<n}" and k: "k \<in> E"
  shows "poly (locator a (E - {k})) (inverse (a ^ k)) \<noteq> 0"
proof -
  have "k < n" using E k by auto
  then have "poly (locator a (E - {k})) (inverse (a ^ k)) = 0 \<longleftrightarrow> k \<in> E - {k}"
    using locator_root_iff[OF a inj _ \<open>k < n\<close>, of "E - {k}"] E by blast
  then show ?thesis by simp
qed

lemma pderiv_locator_eval:
  assumes fin: "finite E" and k: "k \<in> E" and a: "a \<noteq> 0"
  shows "poly (pderiv (locator a E)) (inverse (a ^ k)) = - (a ^ k) * poly (locator a (E - {k})) (inverse (a ^ k))"
proof -
  have "pderiv (locator a E) = (\<Sum>j\<in>E. locator a (E - {j}) * pderiv [:1, - (a ^ j):])"
    by (simp add: locator_def pderiv_prod)
  then have "poly (pderiv (locator a E)) (inverse (a ^ k))
        = (\<Sum>j\<in>E. - (a ^ j * poly (locator a (E - {j})) (inverse (a ^ k))))"
    by (simp add: poly_sum pderiv_pCons)
  also have "\<dots> = - (a ^ k * poly (locator a (E - {k})) (inverse (a ^ k)))"
    using fin k by (subst sum.remove[of E k]) (auto simp: locator_other_zero[OF fin _ k _ a] intro!: sum.neutral)
  finally show ?thesis by simp
qed

text \<open>Characteristic 2: x times the derivative is the odd part (what HQC's sigma_odd holds).\<close>

definition oddpart :: "'a::zero poly \<Rightarrow> 'a poly" where
  "oddpart p = Poly (map (\<lambda>m. if odd m then coeff p m else 0) [0..<Suc (degree p)])"

lemma coeff_oddpart: "coeff (oddpart p) m = (if odd m then coeff p m else 0)"
proof (cases "m \<le> degree p")
  case True then show ?thesis
    by (simp add: oddpart_def nth_default_def less_Suc_eq_le del: upt_Suc)
next
  case False then show ?thesis
    by (auto simp: oddpart_def nth_default_def coeff_eq_0)
qed

lemma of_nat_char2:
  assumes c2: "(1::'a::comm_ring_1) + 1 = 0"
  shows "(of_nat m :: 'a) = (if odd m then 1 else 0)"
proof (induction m)
  case 0 then show ?case by simp
next
  case (Suc m) then show ?case using c2 by (auto simp: add.commute)
qed

lemma X_pderiv_char2:
  assumes c2: "(1::'a::field) + 1 = 0"
  shows "X * pderiv p = oddpart (p :: 'a poly)"
proof (rule poly_eqI)
  fix m
  show "coeff (X * pderiv p) m = coeff (oddpart p) m"
  proof (cases m)
    case 0 then show ?thesis by (simp add: X_mult coeff_oddpart)
  next
    case (Suc m')
    have "coeff (X * pderiv p) m = of_nat (Suc m') * coeff p (Suc m')"
      using Suc by (simp add: X_mult coeff_pderiv)
    then show ?thesis using Suc of_nat_char2[OF c2, of "Suc m'"] by (simp add: coeff_oddpart)
  qed
qed

lemma neg_char2: assumes c2: "(1::'a::comm_ring_1) + 1 = 0" shows "- y = (y :: 'a)"
proof -
  have "y + y = (1 + 1) * y" by (simp add: algebra_simps)
  then have "y + y = 0" using c2 by simp
  then show ?thesis by (simp add: neg_eq_iff_add_eq_0)
qed

text \<open>Forney's formula, in the form HQC evaluates it: for an error position k, with
  z = locator + x * omega and sigma_odd the odd part of the locator, both at the inverse locator
  a^-k, sigma_odd is nonzero and z = e_k * sigma_odd.\<close>
theorem forney:
  fixes a :: "'a::field"
  assumes c2: "(1::'a) + 1 = 0" and a: "a \<noteq> 0" and inj: "inj_on (\<lambda>j. a ^ j) {..<n}"
    and E: "E \<subseteq> {..<n}" and k: "k \<in> E"
  shows "poly (oddpart (locator a E)) (inverse (a ^ k)) \<noteq> 0"
    and "poly (locator a E + X * omega a E e) (inverse (a ^ k))
         = e k * poly (oddpart (locator a E)) (inverse (a ^ k))"
proof -
  define x where "x = inverse (a ^ k)"
  define P where "P = poly (locator a (E - {k})) x"
  have fin: "finite E" using E finite_subset by blast
  have kn: "k < n" using E k by auto
  have xa: "x * a ^ k = 1" using a by (simp add: x_def)
  have P0: "P \<noteq> 0" unfolding P_def x_def by (rule rest_nonzero[OF a inj E k])
  have L0: "poly (locator a E) x = 0" unfolding x_def using locator_root_iff[OF a inj E kn] k by simp
  have odd: "poly (oddpart (locator a E)) x = P"
  proof -
    have "poly (oddpart (locator a E)) x = poly (X * pderiv (locator a E)) x"
      by (simp only: X_pderiv_char2[OF c2])
    also have "\<dots> = x * (- (a ^ k) * P)"
      by (simp add: P_def x_def pderiv_locator_eval[OF fin k a])
    also have "\<dots> = - P" using xa by (simp add: algebra_simps)
    also have "\<dots> = P" by (rule neg_char2[OF c2])
    finally show ?thesis .
  qed
  show "poly (oddpart (locator a E)) (inverse (a ^ k)) \<noteq> 0" using odd P0 by (simp add: x_def)
  have "poly (locator a E + X * omega a E e) x = x * (e k * a ^ k * P)"
    using L0 by (simp add: P_def x_def omega_eval[OF fin k a])
  also have "\<dots> = e k * P" using xa by (simp add: algebra_simps)
  finally show "poly (locator a E + X * omega a E e) (inverse (a ^ k))
         = e k * poly (oddpart (locator a E)) (inverse (a ^ k))" using odd by (simp add: x_def)
qed

end
