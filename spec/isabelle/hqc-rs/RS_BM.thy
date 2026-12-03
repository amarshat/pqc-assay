theory RS_BM
  imports RS_Generic
begin

text \<open>Berlekamp-Massey over an arbitrary field. A polynomial s with s_0 = 1 and degree at most L
  generates the sequence S on indices L .. N-1 if every one of those terms is determined by the L
  before it: sum_{l <= L} s_l S_(i-l) = 0.\<close>

definition disc :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> 'a poly \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a" where
  "disc S s L i = (\<Sum>l\<le>L. coeff s l * S (i - l))"

definition gen :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> 'a poly \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "gen S s L N \<longleftrightarrow> (\<forall>i. L \<le> i \<longrightarrow> i < N \<longrightarrow> disc S s L i = 0)"

text \<open>Massey's lemma (Massey 1969, Theorem 1): if s (length L) generates S up to N-1 but not at N,
  then every generator t (length L') of S up to N has L + L' > N.\<close>
lemma massey:
  fixes S :: "nat \<Rightarrow> 'a::field"
  assumes s0: "coeff s 0 = 1" and gs: "gen S s L N" and dN: "disc S s L N \<noteq> 0"
    and t0: "coeff t 0 = 1" and gt: "gen S t L' (Suc N)"
  shows "N < L + L'"
proof (rule ccontr)
  assume "\<not> N < L + L'"
  then have le: "L + L' \<le> N" by simp
  have tk: "\<And>k. k \<le> L \<Longrightarrow> S (N - k) = - (\<Sum>l\<in>{1..L'}. coeff t l * S (N - k - l))"
  proof -
    fix k assume k: "k \<le> L"
    have "disc S t L' (N - k) = 0" using gt le k unfolding gen_def by simp
    then have "(\<Sum>l\<le>L'. coeff t l * S (N - k - l)) = 0" by (simp add: disc_def)
    moreover have "(\<Sum>l\<le>L'. coeff t l * S (N - k - l)) = S (N - k) + (\<Sum>l\<in>{1..L'}. coeff t l * S (N - k - l))"
    proof -
      have "{..L'} = insert 0 {1..L'}" by auto
      then show ?thesis using t0 by simp
    qed
    ultimately show "S (N - k) = - (\<Sum>l\<in>{1..L'}. coeff t l * S (N - k - l))"
      by (simp add: eq_neg_iff_add_eq_0)
  qed
  have sl: "\<And>l. l \<in> {1..L'} \<Longrightarrow> (\<Sum>k\<le>L. coeff s k * S (N - (l + k))) = 0"
  proof -
    fix l assume l: "l \<in> {1..L'}"
    then have "L \<le> N - l" "N - l < N" using le by auto
    then have "disc S s L (N - l) = 0" using gs unfolding gen_def by blast
    then show "(\<Sum>k\<le>L. coeff s k * S (N - (l + k))) = 0" by (simp add: disc_def diff_diff_left)
  qed
  have "disc S s L N = (\<Sum>k\<le>L. coeff s k * - (\<Sum>l\<in>{1..L'}. coeff t l * S (N - k - l)))"
    unfolding disc_def by (rule sum.cong[OF refl]) (simp add: tk)
  also have "\<dots> = - (\<Sum>l\<in>{1..L'}. coeff t l * (\<Sum>k\<le>L. coeff s k * S (N - l - k)))"
    by (simp add: sum_distrib_left sum_negf algebra_simps diff_commute sum.swap[of _ "{..L}"])
  also have "\<dots> = 0" by (simp add: sl diff_diff_left)
  finally show False using dN by simp
qed

section \<open>Uniqueness: a short generator of 2t syndromes is the locator\<close>

lemma locator_mult_spoly:
  assumes fin: "finite E"
  shows "locator a E * spoly a E e T
         = omega a E e - X ^ T * (\<Sum>j\<in>E. smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j})))"
proof -
  have tm: "\<And>j. j \<in> E \<Longrightarrow> locator a E * smult (e j * a ^ j) (geo (a ^ j) T)
      = smult (e j * a ^ j) (locator a (E - {j})) - X ^ T * smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j}))"
  proof -
    fix j assume j: "j \<in> E"
    have "locator a E * smult (e j * a ^ j) (geo (a ^ j) T)
          = smult (e j * a ^ j) (locator a (E - {j}) * ([:1, - (a ^ j):] * geo (a ^ j) T))"
      by (simp only: locator_split[OF fin j] mult_smult_right mult_smult_left ac_simps)
    also have "\<dots> = smult (e j * a ^ j) (locator a (E - {j}) * (1 - smult ((a ^ j) ^ T) (X ^ T)))"
      by (simp only: geo_telescope)
    also have "\<dots> = smult (e j * a ^ j) (locator a (E - {j})) - X ^ T * smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j}))"
      by (simp add: algebra_simps smult_diff_right)
    finally show "locator a E * smult (e j * a ^ j) (geo (a ^ j) T)
      = smult (e j * a ^ j) (locator a (E - {j})) - X ^ T * smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j}))" .
  qed
  have "locator a E * spoly a E e T = (\<Sum>j\<in>E. locator a E * smult (e j * a ^ j) (geo (a ^ j) T))"
    by (simp add: spoly_geo sum_distrib_left)
  also have "\<dots> = (\<Sum>j\<in>E. smult (e j * a ^ j) (locator a (E - {j}))
                  - X ^ T * smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j})))"
    by (rule sum.cong[OF refl]) (rule tm)
  also have "\<dots> = omega a E e - (\<Sum>j\<in>E. X ^ T * smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j})))"
    by (simp only: sum_subtractf omega_def)
  also have "(\<Sum>j\<in>E. X ^ T * smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j})))
           = X ^ T * (\<Sum>j\<in>E. smult (e j * a ^ j * (a ^ j) ^ T) (locator a (E - {j})))"
    by (simp only: sum_distrib_left)
  finally show ?thesis .
qed

lemma coeff_X_power: "coeff (X ^ n :: 'a::field poly) i = (if i = n then 1 else 0)"
  by (induction n arbitrary: i) (auto simp: X_mult coeff_pCons split: nat.splits)

lemma coeff_spoly: "coeff (spoly a E e T) i = (if i < T then synd a E e i else 0)"
  by (simp add: spoly_def coeff_sum coeff_X_power if_distrib[of "\<lambda>x. _ * x"] cong: if_cong)

lemma coeff_mult_agree:
  assumes "\<And>j. j < m \<Longrightarrow> coeff p j = coeff q j" and "i < m"
  shows "coeff (r * p) i = coeff (r * q) i"
  using assms by (simp add: coeff_mult)

lemma degree_locator: "finite E \<Longrightarrow> degree (locator a E) \<le> card E"
proof (induction E rule: finite_induct)
  case empty then show ?case by (simp add: locator_def)
next
  case (insert x F)
  have "degree (locator a (insert x F)) = degree ([:1, - (a ^ x):] * locator a F)"
    using insert by (simp add: locator_def)
  also have "\<dots> \<le> degree [:1, - (a ^ x):] + degree (locator a F)" by (rule degree_mult_le)
  also have "\<dots> \<le> 1 + card F"
  proof -
    have "degree [:1, - (a ^ x):] \<le> Suc (degree [:- (a ^ x):])" by (rule degree_pCons_le)
    then have "degree [:1, - (a ^ x):] \<le> 1" by simp
    then show ?thesis using insert.IH by linarith
  qed
  finally show ?case using insert by simp
qed

lemma degree_omega:
  assumes fin: "finite E" and ne: "E \<noteq> {}"
  shows "degree (omega a E e) < card E"
proof -
  have bnd: "\<And>j. j \<in> E \<Longrightarrow> degree (smult (e j * a ^ j) (locator a (E - {j}))) \<le> card E - 1"
  proof -
    fix j assume j: "j \<in> E"
    have "degree (smult (e j * a ^ j) (locator a (E - {j}))) \<le> degree (locator a (E - {j}))"
      by (rule degree_smult_le)
    also have "\<dots> \<le> card (E - {j})" using fin by (intro degree_locator) simp
    also have "\<dots> = card E - 1" using fin j by simp
    finally show "degree (smult (e j * a ^ j) (locator a (E - {j}))) \<le> card E - 1" .
  qed
  have "degree (omega a E e) \<le> card E - 1"
    unfolding omega_def using fin bnd by (intro degree_sum_le) auto
  moreover have "card E > 0" using fin ne by (simp add: card_gt_0_iff)
  ultimately show ?thesis by linarith
qed

lemma coeff_0_locator: "finite E \<Longrightarrow> coeff (locator a E) 0 = 1"
  by (induction E rule: finite_induct) (simp_all add: locator_def coeff_mult_0)

theorem unique_generator:
  fixes a :: "'a::field"
  assumes a: "a \<noteq> 0" and inj: "inj_on (\<lambda>j. a ^ j) {..<n}" and E: "E \<subseteq> {..<n}"
    and enz: "\<And>j. j \<in> E \<Longrightarrow> e j \<noteq> 0" and nu: "card E \<le> t"
    and s0: "coeff s 0 = 1" and dg: "degree s \<le> L" and Lnu: "L \<le> card E"
    and g: "gen (synd a E e) s L (2 * t)"
  shows "s = locator a E"
proof (cases "E = {}")
  case True
  then have "degree s = 0" using dg Lnu by simp
  then have "s = [:1:]" using s0 by (metis degree_0_id)
  then show ?thesis using True by (simp add: locator_def)
next
  case False
  define S where "S = synd a E e"
  define T where "T = 2 * t"
  define Sp where "Sp = spoly a E e T"
  define Lam where "Lam = locator a E"
  define Om where "Om = omega a E e"
  define \<nu> where "\<nu> = card E"
  have fin: "finite E" using E finite_subset by blast
  have nu1: "1 \<le> \<nu>" using False fin by (simp add: \<nu>_def card_gt_0_iff Suc_le_eq)
  \<comment> \<open>(i) s * Sp vanishes on L .. T-1\<close>
  have cSp: "\<And>j. j < T \<Longrightarrow> coeff (s * Sp) j = (\<Sum>l\<le>j. coeff s l * S (j - l))"
  proof -
    fix j assume j: "j < T"
    show "coeff (s * Sp) j = (\<Sum>l\<le>j. coeff s l * S (j - l))"
      unfolding coeff_mult Sp_def coeff_spoly S_def using j by (intro sum.cong) auto
  qed
  have zero_mid: "\<And>j. L \<le> j \<Longrightarrow> j < T \<Longrightarrow> coeff (s * Sp) j = 0"
  proof -
    fix j assume j: "L \<le> j" "j < T"
    have "coeff (s * Sp) j = (\<Sum>l\<le>j. coeff s l * S (j - l))" using cSp j by simp
    also have "\<dots> = (\<Sum>l\<le>L. coeff s l * S (j - l))"
    proof (rule sum.mono_neutral_right)
      show "\<forall>l\<in>{..j} - {..L}. coeff s l * S (j - l) = 0" using dg by (auto simp: coeff_eq_0)
    qed (use j in auto)
    also have "\<dots> = 0" using g j unfolding gen_def disc_def S_def T_def by blast
    finally show "coeff (s * Sp) j = 0" .
  qed
  \<comment> \<open>(ii) the low part of s * Sp\<close>
  define Os where "Os = (\<Sum>i<L. monom (coeff (s * Sp) i) i)"
  have cOs: "\<And>i. coeff Os i = (if i < L then coeff (s * Sp) i else 0)"
    by (simp add: Os_def coeff_sum coeff_monom)
  have dOs: "degree Os \<le> L - 1"
    unfolding Os_def by (intro degree_sum_le) (auto intro: order.trans[OF degree_monom_le])
  \<comment> \<open>(iii) the difference vanishes below T\<close>
  define A where "A = s * Om - Lam * Os"
  have agree1: "\<And>j. j < T \<Longrightarrow> coeff Om j = coeff (Lam * Sp) j"
  proof -
    fix j assume j: "j < T"
    have "Lam * Sp = Om - X ^ T * (\<Sum>i\<in>E. smult (e i * a ^ i * (a ^ i) ^ T) (locator a (E - {i})))"
      unfolding Lam_def Sp_def Om_def by (rule locator_mult_spoly[OF fin])
    then show "coeff Om j = coeff (Lam * Sp) j" using j by (simp add: coeff_Xpow_mult_low)
  qed
  have agree2: "\<And>j. j < T \<Longrightarrow> coeff Os j = coeff (s * Sp) j"
    using zero_mid by (auto simp: cOs)
  have lowA: "\<And>i. i < T \<Longrightarrow> coeff A i = 0"
  proof -
    fix i assume i: "i < T"
    have "coeff (s * Om) i = coeff (s * (Lam * Sp)) i" by (rule coeff_mult_agree[OF agree1 i])
    moreover have "coeff (Lam * Os) i = coeff (Lam * (s * Sp)) i" by (rule coeff_mult_agree[OF agree2 i])
    ultimately show "coeff A i = 0" by (simp add: A_def ac_simps)
  qed
  have dA: "degree A < T"
  proof -
    have "degree (s * Om) \<le> L + (\<nu> - 1)"
      using degree_mult_le[of s Om] dg degree_omega[OF fin False, of a e] by (simp add: Om_def \<nu>_def)
    moreover have "degree (Lam * Os) \<le> \<nu> + (L - 1)"
      using degree_mult_le[of Lam Os] degree_locator[OF fin, of a] dOs by (simp add: Lam_def \<nu>_def)
    moreover have "degree A \<le> max (degree (s * Om)) (degree (Lam * Os))"
      unfolding A_def by (rule degree_diff_le_max)
    ultimately show ?thesis using Lnu nu nu1 by (simp add: T_def \<nu>_def)
  qed
  have A0: "A = 0"
  proof (rule poly_eqI)
    fix i show "coeff A i = coeff 0 i"
      using lowA dA by (cases "i < T") (auto simp: coeff_eq_0)
  qed
  \<comment> \<open>(v) s vanishes at every inverse locator\<close>
  have roots: "\<And>k. k \<in> E \<Longrightarrow> poly s (inverse (a ^ k)) = 0"
  proof -
    fix k assume k: "k \<in> E"
    define x where "x = inverse (a ^ k)"
    have kn: "k < n" using E k by auto
    have "poly s x * poly Om x = poly Lam x * poly Os x"
      using A0 by (simp add: A_def) (metis poly_mult)
    moreover have "poly Lam x = 0" unfolding Lam_def x_def using locator_root_iff[OF a inj E kn] k by simp
    moreover have "poly Om x \<noteq> 0"
    proof -
      have "poly Om x = e k * a ^ k * poly (locator a (E - {k})) x"
        unfolding Om_def x_def by (rule omega_eval[OF fin k a])
      moreover have "poly (locator a (E - {k})) x \<noteq> 0" unfolding x_def by (rule rest_nonzero[OF a inj E k])
      ultimately show ?thesis using enz[OF k] a by simp
    qed
    ultimately show "poly s (inverse (a ^ k)) = 0" by (simp add: x_def)
  qed
  \<comment> \<open>(vi) agreement on 0 and the nu inverse locators\<close>
  define P where "P = insert 0 ((\<lambda>k. inverse (a ^ k)) ` E)"
  have injinv: "inj_on (\<lambda>k. inverse (a ^ k)) E"
  proof (rule inj_onI)
    fix j k assume "j \<in> E" "k \<in> E" "inverse (a ^ j) = inverse (a ^ k)"
    then show "j = k" using inj E by (auto dest: inj_onD)
  qed
  have cardP: "card P = \<nu> + 1"
  proof -
    have "0 \<notin> (\<lambda>k. inverse (a ^ k)) ` E" using a by auto
    then show ?thesis using fin injinv by (simp add: P_def card_image \<nu>_def)
  qed
  show "s = locator a E"
  proof (rule poly_eqI_degree[of P])
    fix x assume "x \<in> P"
    then show "poly s x = poly (locator a E) x"
      using roots locator_root_iff[OF a inj E] E s0 coeff_0_locator[OF fin]
      by (auto simp: P_def poly_0_coeff_0)
  next
    show "degree s < card P" using dg Lnu cardP by (simp add: \<nu>_def)
  next
    show "degree (locator a E) < card P" using degree_locator[OF fin, of a] cardP by (simp add: \<nu>_def less_Suc_eq_le)
  qed
qed

section \<open>Lemmas on discrepancies\<close>

lemma disc_diff: "disc S (p - q) M i = disc S p M i - disc S q M i"
  by (simp add: disc_def algebra_simps sum_subtractf)

lemma disc_smult: "disc S (smult c p) M i = c * disc S p M i"
  by (simp add: disc_def sum_distrib_left mult.assoc)

lemma disc_len_mono:
  assumes "degree p \<le> L" "L \<le> M"
  shows "disc S p M i = disc S p L i"
  unfolding disc_def
proof (rule sum.mono_neutral_right)
  show "\<forall>l\<in>{..M} - {..L}. coeff p l * S (i - l) = 0" using assms by (auto simp: coeff_eq_0)
qed (use assms in auto)

lemma coeff_Xpow_mult: "coeff (X ^ k * p) l = (if l < k then 0 else coeff p (l - k))"
proof (induction k arbitrary: l)
  case 0 then show ?case by simp
next
  case (Suc k)
  have "X ^ Suc k * p = pCons 0 (X ^ k * p)" by (simp add: X_mult mult.assoc)
  then show ?case using Suc by (cases l) auto
qed

lemma disc_shift:
  assumes k: "k \<le> i" and d: "degree p + k \<le> M"
  shows "disc S (X ^ k * p) M i = disc S p (M - k) (i - k)"
proof -
  have "disc S (X ^ k * p) M i = (\<Sum>l\<in>{k..M}. coeff p (l - k) * S (i - l))"
    unfolding disc_def coeff_Xpow_mult
    by (rule sum.mono_neutral_cong_right) auto
  also have "\<dots> = (\<Sum>m\<le>M - k. coeff p m * S (i - k - m))"
  proof (rule sum.reindex_bij_witness[where i = "\<lambda>m. m + k" and j = "\<lambda>l. l - k"])
  qed (use k d in auto)
  finally show ?thesis by (simp add: disc_def)
qed

text \<open>The locator generates the whole syndrome sequence, with length |E|.\<close>
lemma locator_gen:
  fixes a :: "'a::field"
  assumes a: "a \<noteq> 0" and inj: "inj_on (\<lambda>j. a ^ j) {..<n}" and E: "E \<subseteq> {..<n}"
  shows "gen (synd a E e) (locator a E) (card E) N"
  unfolding gen_def
proof (intro allI impI)
  fix i assume i: "card E \<le> i"
  have fin: "finite E" using E finite_subset by blast
  have dg: "degree (locator a E) \<le> card E" by (rule degree_locator[OF fin])
  have pw: "\<And>j l. l \<le> card E \<Longrightarrow> (a ^ j) ^ (i - l + 1) = (a ^ j) ^ (i + 1) * inverse (a ^ j) ^ l"
  proof -
    fix j l :: nat assume "l \<le> card E"
    then have li: "l \<le> i" using i by simp
    have e1: "(a ^ j) ^ (i + 1) = (a ^ j) ^ (i - l + 1) * (a ^ j) ^ l"
      using li by (simp add: power_add[symmetric])
    have e2: "(a ^ j) ^ l * inverse (a ^ j) ^ l = 1"
      using a by (simp add: power_mult_distrib[symmetric])
    have "(a ^ j) ^ (i + 1) * inverse (a ^ j) ^ l
          = (a ^ j) ^ (i - l + 1) * ((a ^ j) ^ l * inverse (a ^ j) ^ l)"
      by (simp only: e1 mult.assoc)
    then show "(a ^ j) ^ (i - l + 1) = (a ^ j) ^ (i + 1) * inverse (a ^ j) ^ l"
      by (simp only: e2 mult_1_right)
  qed
  have "disc (synd a E e) (locator a E) (card E) i
        = (\<Sum>l\<le>card E. \<Sum>j\<in>E. coeff (locator a E) l * (e j * ((a ^ j) ^ (i + 1) * inverse (a ^ j) ^ l)))"
  proof -
    have pw': "\<And>j l. l \<le> card E \<Longrightarrow> a ^ j * (a ^ j) ^ (i - l) = a ^ j * (a ^ j) ^ i * inverse (a ^ j) ^ l"
      using pw by simp
    show ?thesis unfolding disc_def synd_def
      by (simp add: sum_distrib_left) (intro sum.cong refl, simp add: pw' mult.assoc)
  qed
  also have "\<dots> = (\<Sum>j\<in>E. e j * (a ^ j) ^ (i + 1) * (\<Sum>l\<le>card E. coeff (locator a E) l * inverse (a ^ j) ^ l))"
    by (subst sum.swap) (simp add: sum_distrib_left ac_simps)
  also have "\<dots> = (\<Sum>j\<in>E. e j * (a ^ j) ^ (i + 1) * poly (locator a E) (inverse (a ^ j)))"
    using dg by (simp add: poly_altdef sum.mono_neutral_right[of "{..card E}" "{..degree (locator a E)}"] coeff_eq_0)
  also have "\<dots> = 0"
  proof (rule sum.neutral, rule ballI)
    fix j assume j: "j \<in> E"
    then have "j < n" using E by auto
    then have "poly (locator a E) (inverse (a ^ j)) = 0" using locator_root_iff[OF a inj E] j by simp
    then show "e j * (a ^ j) ^ (i + 1) * poly (locator a E) (inverse (a ^ j)) = 0" by simp
  qed
  finally show "disc (synd a E e) (locator a E) (card E) i = 0" .
qed

end
