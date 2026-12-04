theory RS_GF8
  imports RS_BM HQC_GF8.GF8_Alpha
begin

text \<open>The generic Reed-Solomon theorems at HQC v5.1.0's field: gf8 (GF(2^8) mod 0x11B) and alpha = 3,
  for any code length n <= 255 (HQC uses n1 = 46, 56, 90).\<close>

lemma alpha_inj_n: "n \<le> 255 \<Longrightarrow> inj_on (\<lambda>j. alpha ^ j) {..<n}"
  by (rule inj_on_subset[OF alpha_inj]) auto

corollary bm_correct_gf8:
  fixes e :: "nat \<Rightarrow> gf8"
  assumes n: "n \<le> 255" and E: "E \<subseteq> {..<n}" and enz: "\<And>j. j \<in> E \<Longrightarrow> e j \<noteq> 0" and nu: "card E \<le> t"
  shows "sg (bm_run (synd alpha E e) (2 * t)) = locator alpha E"
  by (rule bm_correct[OF alpha_nz alpha_inj_n[OF n] E enz nu])

corollary locator_root_gf8:
  assumes n: "n \<le> 255" and E: "E \<subseteq> {..<n}" and k: "k < n"
  shows "poly (locator alpha E) (inverse (alpha ^ k)) = 0 \<longleftrightarrow> k \<in> E"
  by (rule locator_root_iff[OF alpha_nz alpha_inj_n[OF n] E k])

corollary forney_gf8:
  fixes e :: "nat \<Rightarrow> gf8"
  assumes n: "n \<le> 255" and E: "E \<subseteq> {..<n}" and k: "k \<in> E"
  shows "poly (oddpart (locator alpha E)) (inverse (alpha ^ k)) \<noteq> 0"
    and "poly (locator alpha E + X * omega alpha E e) (inverse (alpha ^ k))
         = e k * poly (oddpart (locator alpha E)) (inverse (alpha ^ k))"
  using forney[OF gf8_char2 alpha_nz alpha_inj_n[OF n] E k] by blast+

end
