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

section \<open>The Berlekamp iteration (abstract) and its invariant\<close>

text \<open>The state of HQC's compute_error_locator_polynomial, over a field and with branches in place
  of masks: sg = sigma, len = deg_sigma, bb = x_sigma_rho, lb = deg_sigma_rho, rr = rho (-1 at the
  start), dr = d_rho, dm = d_mu (the discrepancy of sigma at the current index).\<close>
record (overloaded) ('a::zero) bmst =
  sg :: "'a poly"
  len :: nat
  bb :: "'a poly"
  lb :: nat
  rr :: int
  dr :: 'a
  dm :: 'a

definition bm_step :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat \<Rightarrow> 'a bmst \<Rightarrow> 'a bmst" where
  "bm_step S mu st = (let
      degX = nat (int mu - rr st) + lb st;
      pr = (dm st \<noteq> 0 \<and> len st < degX);
      s' = sg st - smult (dm st / dr st) (bb st);
      L' = (if pr then degX else len st)
    in \<lparr>sg = s', len = L', bb = X * (if pr then sg st else bb st),
        lb = (if pr then len st else lb st), rr = (if pr then int mu else rr st),
        dr = (if pr then dm st else dr st), dm = disc S s' L' (Suc mu)\<rparr>)"

definition bm_init :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> 'a bmst" where
  "bm_init S = \<lparr>sg = 1, len = 0, bb = X, lb = 0, rr = -1, dr = 1, dm = S 0\<rparr>"

fun bm_run :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat \<Rightarrow> 'a bmst" where
  "bm_run S 0 = bm_init S"
| "bm_run S (Suc m) = bm_step S m (bm_run S m)"

definition bm_inv :: "(nat \<Rightarrow> 'a::field) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'a bmst \<Rightarrow> bool" where
  "bm_inv S \<nu> mu st \<longleftrightarrow>
     coeff (sg st) 0 = 1 \<and> degree (sg st) \<le> len st \<and> gen S (sg st) (len st) mu
     \<and> dm st = disc S (sg st) (len st) mu \<and> dr st \<noteq> 0
     \<and> int (len st) = rr st + 1 - int (lb st) \<and> -1 \<le> rr st \<and> rr st < int mu
     \<and> (\<exists>sr. bb st = X ^ nat (int mu - rr st) * sr \<and> coeff sr 0 = 1 \<and> degree sr \<le> lb st
            \<and> (rr st = -1 \<longrightarrow> sr = 1 \<and> lb st = 0 \<and> dr st = 1)
            \<and> (0 \<le> rr st \<longrightarrow> gen S sr (lb st) (nat (rr st)) \<and> disc S sr (lb st) (nat (rr st)) = dr st))
     \<and> len st \<le> \<nu>"

lemma bm_inv_init: "bm_inv S \<nu> 0 (bm_init S)"
  by (auto simp: bm_inv_def bm_init_def gen_def disc_def)

lemma degree_Xpow_mult: "degree (X ^ k * p) \<le> k + degree (p :: 'a::field poly)"
proof -
  have "degree (X ^ k * p) \<le> degree (X ^ k :: 'a poly) + degree p" by (rule degree_mult_le)
  moreover have "degree (X ^ k :: 'a poly) \<le> k"
    by (rule order.trans[OF degree_power_le]) simp
  ultimately show ?thesis by linarith
qed

text \<open>The core of the step: with a nonzero discrepancy, the corrected sigma generates one more term,
  for any length L' at least deg_sigma and at least the degree of the correction.\<close>
lemma step_gen:
  fixes S :: "nat \<Rightarrow> 'a::field"
  assumes inv: "bm_inv S \<nu> mu st" and dmz: "dm st \<noteq> 0"
    and k: "k = nat (int mu - rr st)" and L1: "len st \<le> L'" and L2: "k + lb st \<le> L'"
  shows "gen S (sg st - smult (dm st / dr st) (bb st)) L' (Suc mu)"
proof -
  from inv obtain sr where
    dgs: "degree (sg st) \<le> len st" and gs: "gen S (sg st) (len st) mu"
    and dmd: "dm st = disc S (sg st) (len st) mu" and dr0: "dr st \<noteq> 0"
    and rlo: "-1 \<le> rr st" and rhi: "rr st < int mu"
    and bbe: "bb st = X ^ nat (int mu - rr st) * sr" and dsr: "degree sr \<le> lb st"
    and rpos: "0 \<le> rr st \<Longrightarrow> gen S sr (lb st) (nat (rr st)) \<and> disc S sr (lb st) (nat (rr st)) = dr st"
    unfolding bm_inv_def by blast
  show ?thesis unfolding gen_def
  proof (intro allI impI)
    fix i assume i1: "L' \<le> i" and i2: "i < Suc mu"
    have ki: "k \<le> i" using i1 L2 by simp
    have r0: "0 \<le> rr st"
    proof (rule ccontr)
      assume "\<not> 0 \<le> rr st"
      then have "rr st = -1" using rlo by simp
      then have "k = Suc mu" using k by simp
      then show False using ki i2 by simp
    qed
    have kr: "k + nat (rr st) = mu" using k r0 rhi by simp
    have db: "disc S (bb st) L' i = disc S sr (lb st) (i - k)"
    proof -
      have "disc S (bb st) L' i = disc S sr (L' - k) (i - k)"
        unfolding bbe k[symmetric] by (rule disc_shift[OF ki]) (use dsr L2 in simp)
      also have "\<dots> = disc S sr (lb st) (i - k)" by (rule disc_len_mono) (use dsr L2 in simp_all)
      finally show ?thesis .
    qed
    have ds: "disc S (sg st) L' i = disc S (sg st) (len st) i" by (rule disc_len_mono[OF dgs L1])
    show "disc S (sg st - smult (dm st / dr st) (bb st)) L' i = 0"
    proof (cases "i < mu")
      case True
      have "disc S (sg st) (len st) i = 0" using gs i1 L1 True unfolding gen_def by simp
      moreover have "disc S sr (lb st) (i - k) = 0"
        using rpos[OF r0] i1 L2 True kr unfolding gen_def by auto
      ultimately show ?thesis by (simp add: disc_diff disc_smult db ds)
    next
      case False
      then have im: "i = mu" using i2 by simp
      then have "i - k = nat (rr st)" using kr by simp
      then have d2: "disc S sr (lb st) (i - k) = dr st" using rpos[OF r0] by simp
      have d1: "disc S (sg st) (len st) i = dm st" using dmd im by simp
      have "disc S (sg st - smult (dm st / dr st) (bb st)) L' i
            = disc S (sg st) (len st) i - dm st / dr st * disc S sr (lb st) (i - k)"
        by (simp only: disc_diff disc_smult db ds)
      then show ?thesis using d1 d2 dr0 by simp
    qed
  qed
qed

lemma bm_inv_step:
  fixes S :: "nat \<Rightarrow> 'a::field"
  assumes inv: "bm_inv S \<nu> mu st" and lam0: "coeff Lam 0 = 1" and lamgen: "\<And>N. gen S Lam \<nu> N"
  shows "bm_inv S \<nu> (Suc mu) (bm_step S mu st)"
proof -
  from inv obtain sr where
    s0: "coeff (sg st) 0 = 1" and dgs: "degree (sg st) \<le> len st" and gs: "gen S (sg st) (len st) mu"
    and dmd: "dm st = disc S (sg st) (len st) mu" and dr0: "dr st \<noteq> 0"
    and leq: "int (len st) = rr st + 1 - int (lb st)" and rlo: "-1 \<le> rr st" and rhi: "rr st < int mu"
    and bbe: "bb st = X ^ nat (int mu - rr st) * sr" and sr0: "coeff sr 0 = 1" and dsr: "degree sr \<le> lb st"
    and rneg: "rr st = -1 \<longrightarrow> sr = 1 \<and> lb st = 0 \<and> dr st = 1"
    and rpos: "0 \<le> rr st \<longrightarrow> gen S sr (lb st) (nat (rr st)) \<and> disc S sr (lb st) (nat (rr st)) = dr st"
    and lnu: "len st \<le> \<nu>"
    unfolding bm_inv_def by blast
  define k where "k = nat (int mu - rr st)"
  define degX where "degX = k + lb st"
  define c where "c = dm st / dr st"
  define s' where "s' = sg st - smult c (bb st)"
  define pr where "pr = (dm st \<noteq> 0 \<and> len st < degX)"
  define L' where "L' = (if pr then degX else len st)"
  have k1: "1 \<le> k" using rhi by (simp add: k_def)
  have kint: "int k = int mu - rr st" using rhi by (simp add: k_def)
  have sum: "degX + len st = Suc mu" using leq kint by (simp add: degX_def)
  have kSuc: "nat (int (Suc mu) - rr st) = Suc k" using rhi by (simp add: k_def)
  have dbb: "degree (bb st) \<le> degX"
    using degree_Xpow_mult[of k sr] dsr by (simp add: bbe k_def[symmetric] degX_def)
  have cbb: "coeff (bb st) 0 = 0" using k1 by (simp add: bbe k_def[symmetric] coeff_Xpow_mult)
  have st': "bm_step S mu st = \<lparr>sg = s', len = L', bb = X * (if pr then sg st else bb st),
        lb = (if pr then len st else lb st), rr = (if pr then int mu else rr st),
        dr = (if pr then dm st else dr st), dm = disc S s' L' (Suc mu)\<rparr>"
    by (simp add: bm_step_def Let_def k_def degX_def c_def s'_def pr_def L'_def)
  \<comment> \<open>B after a step without a length change\<close>
  have bb_keep: "X * bb st = X ^ nat (int (Suc mu) - rr st) * sr"
  proof -
    have "X * bb st = X ^ Suc k * sr" unfolding bbe k_def[symmetric] by (simp only: power_Suc mult.assoc)
    then show ?thesis by (simp only: kSuc)
  qed
  show ?thesis
  proof (cases "dm st = 0")
    case True
    then have npr: "\<not> pr" and s'e: "s' = sg st" and L'e: "L' = len st"
      by (simp_all add: pr_def s'_def c_def L'_def)
    have g': "gen S (sg st) (len st) (Suc mu)"
      using gs True dmd unfolding gen_def by (auto simp: less_Suc_eq)
    show ?thesis unfolding st' bm_inv_def
      using s0 dgs g' dr0 leq rlo rhi bb_keep sr0 dsr rneg rpos lnu npr s'e L'e
      by (auto intro!: exI[of _ sr])
  next
    case False
    have mas: "mu < len st + \<nu>"
      by (rule massey[OF s0 gs _ lam0 lamgen]) (use False dmd in simp)
    have dX: "degX \<le> \<nu>" using sum mas by linarith
    have L1: "len st \<le> L'" and L2: "k + lb st \<le> L'" and L'nu: "L' \<le> \<nu>"
      using lnu dX by (auto simp: L'_def pr_def degX_def False)
    have g': "gen S s' L' (Suc mu)"
      unfolding s'_def c_def by (rule step_gen[OF inv False k_def L1 L2])
    have ds': "degree s' \<le> L'"
    proof -
      have "degree (smult c (bb st)) \<le> L'" using dbb L2 by (simp add: degX_def order.trans[OF degree_smult_le])
      then show ?thesis using dgs L1 unfolding s'_def
        by (meson degree_diff_le le_trans)
    qed
    have s'0: "coeff s' 0 = 1" using s0 cbb by (simp add: s'_def)
    show ?thesis
    proof (cases "len st < degX")
      case True
      then have prt: pr and L'e: "L' = degX" using False by (simp_all add: pr_def L'_def)
      have Xs: "X * sg st = X ^ nat (int (Suc mu) - int mu) * sg st" by simp
      show ?thesis unfolding st' bm_inv_def
        using s'0 ds' g' False sum L'nu prt L'e s0 dgs gs dmd
        by (auto intro!: exI[of _ "sg st"])
    next
      case nT: False
      then have npr: "\<not> pr" and L'e: "L' = len st" by (simp_all add: pr_def L'_def)
      show ?thesis unfolding st' bm_inv_def
        using s'0 ds' g' dr0 leq rlo rhi bb_keep sr0 dsr rneg rpos L'nu npr L'e
        by (auto intro!: exI[of _ sr])
    qed
  qed
qed

lemma bm_inv_run:
  fixes S :: "nat \<Rightarrow> 'a::field"
  assumes lam0: "coeff Lam 0 = 1" and lamgen: "\<And>N. gen S Lam \<nu> N"
  shows "bm_inv S \<nu> m (bm_run S m)"
proof (induction m)
  case 0 then show ?case by (simp add: bm_inv_init)
next
  case (Suc m) then show ?case by (simp add: bm_inv_step[OF _ lam0 lamgen])
qed

text \<open>Berlekamp returns the error locator: after 2t iterations on the syndromes of an error with at
  most t nonzero positions, sigma is the locator.\<close>
theorem bm_correct:
  fixes a :: "'a::field"
  assumes a: "a \<noteq> 0" and inj: "inj_on (\<lambda>j. a ^ j) {..<n}" and E: "E \<subseteq> {..<n}"
    and enz: "\<And>j. j \<in> E \<Longrightarrow> e j \<noteq> 0" and nu: "card E \<le> t"
  shows "sg (bm_run (synd a E e) (2 * t)) = locator a E"
proof -
  have fin: "finite E" using E finite_subset by blast
  have inv: "bm_inv (synd a E e) (card E) (2 * t) (bm_run (synd a E e) (2 * t))"
    by (rule bm_inv_run[OF coeff_0_locator[OF fin] locator_gen[OF a inj E]])
  show ?thesis
  proof (rule unique_generator[OF a inj E enz nu])
    show "coeff (sg (bm_run (synd a E e) (2 * t))) 0 = 1" using inv by (simp add: bm_inv_def)
    show "degree (sg (bm_run (synd a E e) (2 * t))) \<le> len (bm_run (synd a E e) (2 * t))" using inv by (simp add: bm_inv_def)
    show "len (bm_run (synd a E e) (2 * t)) \<le> card E" using inv by (simp add: bm_inv_def)
    show "gen (synd a E e) (sg (bm_run (synd a E e) (2 * t))) (len (bm_run (synd a E e) (2 * t))) (2 * t)"
      using inv by (simp add: bm_inv_def)
  qed
qed

end
