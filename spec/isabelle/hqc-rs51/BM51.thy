theory BM51
  imports BM_List BM_Step
begin

text \<open>The lifted v5.1.0 Berlekamp-Massey (RSDec51.bm, the model SAW proves the C equal to), run on syndromes
  of an error with at most t nonzero positions, returns the error locator: every coefficient of its
  output, read as gf8, is the corresponding coefficient of locator alpha E.\<close>

context includes cryptol_syntax begin

theorem bm51_locator:
  fixes e :: "nat \<Rightarrow> gf8" and E :: "nat set" and n :: nat
  assumes T: "LEN('t::len) \<le> 32" and n: "n \<le> 255" and E: "E \<subseteq> {..<n}"
    and enz: "\<And>j. j \<in> E \<Longrightarrow> e j \<noteq> 0" and nu: "card E \<le> LEN('t)"
    and SY: "\<forall>i<2 * LEN('t). byte (seq_to_word (seq_to_list syn ! i))
                             \<and> g8 (seq_to_word (seq_to_list syn ! i)) = synd alpha E e i"
  shows "\<forall>i\<le>LEN('t). byte (seq_to_word (seq_to_list (bm`{'t} syn 0) ! i))
           \<and> g8 (seq_to_word (seq_to_list (bm`{'t} syn 0) ! i)) = coeff (locator alpha E) i"
proof -
  define synL where "synL = map seq_to_word (seq_to_list syn)"
  have ls: "length synL = 2 * LEN('t)" by (simp add: synL_def)
  have SY': "\<forall>i<2 * LEN('t). byte (synL ! i) \<and> g8 (synL ! i) = synd alpha E e i"
    using SY by (simp add: synL_def)
  have T1: "1 \<le> LEN('t)" by (simp add: len_ge1)
  note R = runW_locator[OF n E enz nu T1 T ls SY']
  have W: "map seq_to_word (seq_to_list (bm`{'t} syn 0)) = fst (runW LEN('t) synL (2 * LEN('t)))"
    unfolding synL_def by (rule bm_W[OF T])
  have l: "length (seq_to_list (bm`{'t} syn 0)) = Suc LEN('t)" by simp
  show ?thesis
  proof (intro allI impI)
    fix i assume i: "i \<le> LEN('t)"
    have "seq_to_word (seq_to_list (bm`{'t} syn 0) ! i) = fst (runW LEN('t) synL (2 * LEN('t))) ! i"
    proof -
      have "map seq_to_word (seq_to_list (bm`{'t} syn 0)) ! i = seq_to_word (seq_to_list (bm`{'t} syn 0) ! i)"
        using i l by (simp only: nth_map)
      then show ?thesis using W by metis
    qed
    then show "byte (seq_to_word (seq_to_list (bm`{'t} syn 0) ! i))
           \<and> g8 (seq_to_word (seq_to_list (bm`{'t} syn 0) ! i)) = coeff (locator alpha E) i"
      using R(2) i by simp
  qed
qed

end
end
