theory BMDec51
  imports Syn51 BM51
begin

text \<open>Syndromes then Berlekamp-Massey, on the lifted v5.1.0 model: for a received word that differs from
  a Reed-Solomon codeword in at most t positions, bm (syndromes 0 r) 0 is the locator of those positions.\<close>

definition rsv :: "('n::len, (8, bool) seq) seq \<Rightarrow> gf8 list" where
  "rsv w = map (Abs_gf8 \<circ> seq_to_word) (seq_to_list w)"

definition errset :: "gf8 list \<Rightarrow> gf8 list \<Rightarrow> nat set" where
  "errset rv cv = {j. j < length rv \<and> rv ! j \<noteq> cv ! j}"

context includes cryptol_syntax begin

theorem bm_syndromes51:
  fixes r :: "('n1::len, (8, bool) seq) seq" and cv :: "gf8 list"
  assumes N: "LEN('n1) \<le> 255" and T: "LEN('t::len) \<le> 32"
    and lc: "length cv = LEN('n1)" and code: "\<And>i. i < 2 * LEN('t) \<Longrightarrow> poly (Poly cv) (alpha ^ (i + 1)) = 0"
    and nu: "card (errset (rsv r) cv) \<le> LEN('t)"
  shows "\<forall>i\<le>LEN('t). byte (seq_to_word (seq_to_list (bm`{'t} (syndromes`{'n1,'t} 0 r) 0) ! i))
           \<and> g8 (seq_to_word (seq_to_list (bm`{'t} (syndromes`{'n1,'t} 0 r) 0) ! i))
             = coeff (locator alpha (errset (rsv r) cv)) i"
proof -
  define E where "E = errset (rsv r) cv"
  define e where "e j = rsv r ! j - cv ! j" for j
  have lr: "length (rsv r) = LEN('n1)" by (simp add: rsv_def)
  have E: "E \<subseteq> {..<LEN('n1)}" by (auto simp: E_def errset_def lr)
  have enz: "\<And>j. j \<in> E \<Longrightarrow> e j \<noteq> 0" by (auto simp: E_def errset_def e_def)
  have SY: "\<forall>i<2 * LEN('t). byte (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 r) ! i))
            \<and> g8 (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 r) ! i)) = synd alpha E e i"
  proof (intro allI impI conjI)
    fix i assume i: "i < 2 * LEN('t)"
    show "byte (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 r) ! i))" by (rule syn51(1)[OF N T i])
    have "g8 (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 r) ! i)) = poly (Poly (rsv r)) (alpha ^ (i + 1))"
      using syn51(2)[OF N T i] by (simp add: rsv_def)
    also have "\<dots> = (\<Sum>j\<in>E. e j * (alpha ^ (i + 1)) ^ j)"
      unfolding E_def errset_def e_def lr by (rule syn_error[OF lr lc code[OF i]])
    also have "\<dots> = synd alpha E e i"
      unfolding synd_def by (rule sum.cong[OF refl]) (simp only: power_mult[symmetric] mult.commute)
    finally show "g8 (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 r) ! i)) = synd alpha E e i" .
  qed
  show ?thesis using bm51_locator[OF T N E enz nu[folded E_def] SY] by (simp add: E_def)
qed

end
end
