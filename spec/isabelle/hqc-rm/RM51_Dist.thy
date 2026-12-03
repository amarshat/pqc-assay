theory RM51_Dist
  imports RM51_Bridge
begin

text \<open>v5.1.0 Reed-Muller distance. brev64 reverses the bits of each byte (bit b to bit pflip b); the
  distance of a block to the v5.1.0 codeword (rmWords51, what the v5.1.0 encoder writes) equals the
  distance of its byte-reversed form to the v5.0.0 codeword (rmdist_brev). So rm_decode51_correct holds
  with the hypothesis on the distance to the v5.1.0 codeword (rm_decode51_correct_dist).\<close>

context includes cryptol_syntax begin

definition pflip :: "nat \<Rightarrow> nat" where
  "pflip b = 8 * (b div 8) + (7 - b mod 8)"

lemma concat_uniform_nth:
  "\<forall>c\<in>set cs. length c = n \<Longrightarrow> i < n * length cs \<Longrightarrow> concat cs ! i = cs ! (i div n) ! (i mod n)"
proof (induction cs arbitrary: i)
  case Nil then show ?case by simp
next
  case (Cons c cs)
  have lc: "length c = n" using Cons.prems by simp
  show ?case
  proof (cases "i < n")
    case True then show ?thesis using lc by (simp add: nth_append)
  next
    case False
    then have n0: "0 < n" using Cons.prems(2) by (cases n) auto
    have "concat cs ! (i - n) = cs ! ((i - n) div n) ! ((i - n) mod n)"
      using Cons False by (auto simp: algebra_simps)
    moreover have "(i - n) div n = i div n - 1" "(i - n) mod n = i mod n"
      using False n0 by (simp_all add: le_div_geq le_mod_geq)
    moreover have "i div n \<noteq> 0" using False n0 by (simp add: div_eq_0_iff)
    ultimately show ?thesis using lc False by (simp add: nth_append nth_Cons')
  qed
qed

lemma group_list_props:
  assumes "length xs = 64"
  shows "length (group_list 8 8 xs) = 8" "\<forall>c\<in>set (group_list 8 8 xs). length c = 8"
  using assms by (auto simp: in_set_conv_nth group_list_nth)

lemma pflip_arith:
  assumes b: "b < (64::nat)"
  shows "(63 - b) div 8 < 8" "(63 - b) mod 8 < 8"
    and "8 * ((63 - b) div 8) + (7 - (63 - b) mod 8) = 63 - pflip b"
proof -
  define q where "q = b div 8"
  define r where "r = b mod 8"
  have br: "b = 8 * q + r" by (simp add: q_def r_def)
  have r8: "r < 8" by (simp add: r_def)
  have q8: "q < 8" using b by (simp add: q_def)
  have e: "63 - b = (7 - r) + 8 * (7 - q)" using br r8 q8 by simp
  have d: "(63 - b) div 8 = 7 - q" unfolding e using r8 by simp
  have m: "(63 - b) mod 8 = 7 - r"
  proof -
    have "((7 - r) + 8 * (7 - q)) mod 8 = (7 - r) mod 8" by (rule mod_mult_self2)
    then show ?thesis using e r8 by simp
  qed
  show "(63 - b) div 8 < 8" "(63 - b) mod 8 < 8" using d m by simp_all
  have p: "pflip b = 8 * q + (7 - r)" by (simp add: pflip_def q_def r_def)
  show "8 * ((63 - b) div 8) + (7 - (63 - b) mod 8) = 63 - pflip b"
    unfolding d m p using r8 q8 by simp
qed

lemma brev64_bit:
  assumes b: "b < 64"
  shows "bit (seq_to_word (brev64 x)) b = bit (seq_to_word x) (pflip b)"
proof -
  define X where "X = seq_to_list x"
  have lX: "length X = 64" by (simp add: X_def)
  define G where "G = group_list 8 8 X"
  have lG: "length G = 8" and lg: "\<forall>c\<in>set G. length c = 8"
    using group_list_props[OF lX] by (simp_all add: G_def)
  have L0: "seq_to_list (brev64 x) = concat (map (\<lambda>c. rev (seq_to_list (list_to_seq c :: (8, bool) seq))) G)"
    unfolding brev64_def G_def X_def
    by (simp add: seq_to_list.join' seq_to_list.map_seq seq_to_list.groupBy rev_seq.rep_eq comp_def)
  have M: "map (\<lambda>c. rev (seq_to_list (list_to_seq c :: (8, bool) seq))) G = map rev G"
    using lg by (intro map_cong) (auto simp: s2l_l2s)
  have L: "seq_to_list (brev64 x) = concat (map rev G)" by (simp only: L0 M)
  have ml: "map length G = map (\<lambda>_. 8) G" using lg by (intro map_cong) auto
  have lL: "length (concat (map rev G)) = 64"
    using lG by (simp add: length_concat o_def ml sum_list_triv)
  define c where "c = (63 - b) div 8"
  define w where "w = (63 - b) mod 8"
  have c8: "c < 8" unfolding c_def by (rule pflip_arith(1)[OF b])
  have w8: "w < 8" unfolding w_def by (rule pflip_arith(2)[OF b])
  have cw: "8 * c + (7 - w) = 63 - pflip b" unfolding c_def w_def by (rule pflip_arith(3)[OF b])
  have bd: "b div 8 \<le> 7" using b by simp
  have pf: "pflip b < 64" using bd unfolding pflip_def by linarith
  have "bit (seq_to_word (brev64 x)) b = rev (concat (map rev G)) ! b"
    using b lL by (simp add: seq_to_word_def2 test_bit_of_bl L)
  also have "\<dots> = concat (map rev G) ! (63 - b)" using b lL by (simp add: rev_nth)
  also have "\<dots> = map rev G ! c ! w"
  proof -
    have B: "63 - b < 8 * length (map rev G)" using lG by simp
    have A: "\<forall>c\<in>set (map rev G). length c = 8" using lg by auto
    show ?thesis unfolding c_def w_def by (rule concat_uniform_nth[OF A B])
  qed
  also have "\<dots> = G ! c ! (7 - w)"
    using c8 w8 lG lg by (simp add: rev_nth)
  also have "\<dots> = X ! (8 * c + (7 - w))"
    using c8 w8 lX by (simp add: G_def group_list_nth)
  also have "\<dots> = rev X ! pflip b" using cw pf lX by (simp add: rev_nth)
  also have "\<dots> = bit (seq_to_word x) (pflip b)"
    using pf lX by (simp add: seq_to_word_def2 test_bit_of_bl X_def)
  finally show ?thesis .
qed

text \<open>rmWords m holds the codeword little-endian: bit k of the 128-bit codeword is bit (k mod 64) of
  word (k div 64).\<close>
lemma rmWords_bit:
  assumes k: "k < 128"
  shows "rbitL (seq_to_list (rmWords m)) 0 k = bit (seq_to_word (rmCodeword m)) k"
proof -
  define C where "C = seq_to_list (rmCodeword m)"
  have lC: "length C = 128" by (simp add: C_def)
  have g: "group_list 2 64 C = [take 64 C, take 64 (drop 64 C)]"
    using lC by (intro nth_equalityI) (auto simp: group_list_nth less_2_cases_iff)
  have W: "seq_to_list (rmWords m) = [list_to_seq (take 64 (drop 64 C)), list_to_seq (take 64 C)]"
    by (simp add: rmWords_def seq_to_list.groupBy rev_seq.rep_eq C_def[symmetric] g)
  have rhs: "bit (seq_to_word (rmCodeword m)) k = C ! (127 - k)"
    using k lC by (simp add: seq_to_word_def2 test_bit_of_bl rev_nth C_def[symmetric])
  show ?thesis
  proof (cases "k < 64")
    case True
    have "rbitL (seq_to_list (rmWords m)) 0 k = rev (take 64 (drop 64 C)) ! k"
      using True lC by (simp add: rbitL_def W seq_to_word_def2 test_bit_of_bl s2l_l2s)
    also have "\<dots> = C ! (127 - k)" using True lC by (simp add: rev_nth)
    finally show ?thesis using rhs by simp
  next
    case False
    have "rbitL (seq_to_list (rmWords m)) 0 k = rev (take 64 C) ! (k mod 64)"
      using False k lC by (simp add: rbitL_def W seq_to_word_def2 test_bit_of_bl s2l_l2s)
    also have "\<dots> = C ! (127 - k)" using False k lC by (simp add: rev_nth le_mod_geq)
    finally show ?thesis using rhs by simp
  qed
qed

lemma pflip_split:
  "pflip k div 64 = k div 64" "pflip k mod 64 = pflip (k mod 64)" "pflip (pflip k) = k"
proof -
  define a where "a = k div 64"
  define q where "q = k mod 64 div 8"
  define r where "r = k mod 8"
  have k1: "k = 64 * a + k mod 64" by (simp add: a_def)
  have k2: "k mod 64 = 8 * q + k mod 64 mod 8" by (simp add: q_def)
  have k3: "k mod 64 mod 8 = r" unfolding r_def by (rule mod_mod_cancel) simp
  have kk: "k = 64 * a + 8 * q + r" using k1 k2 k3 by simp
  have r8: "r < 8" by (simp add: r_def)
  have q8: "q < 8" by (simp add: q_def less_mult_imp_div_less)
  have d8: "k div 8 = 8 * a + q" unfolding kk using r8 q8 by simp
  have m8: "k mod 8 = r" by (simp add: r_def)
  have p: "pflip k = 64 * a + 8 * q + (7 - r)" by (simp add: pflip_def d8 m8)
  have lt: "8 * q + r < 64" using r8 q8 by linarith
  have km: "k mod 64 = 8 * q + r"
  proof -
    have "k mod 64 = ((8 * q + r) + 64 * a) mod 64" using kk by (simp add: algebra_simps)
    also have "\<dots> = (8 * q + r) mod 64" by (rule mod_mult_self2)
    finally show ?thesis using lt by simp
  qed
  show "pflip k div 64 = k div 64" unfolding p a_def[symmetric] using r8 q8 by simp
  have pkm: "pflip (k mod 64) = 8 * q + (7 - r)"
  proof -
    have "(8 * q + r) div 8 = q" "(8 * q + r) mod 8 = r" using r8 by simp_all
    then show ?thesis unfolding km pflip_def by simp
  qed
  have "pflip k mod 64 = ((8 * q + (7 - r)) + 64 * a) mod 64" unfolding p by (simp add: algebra_simps)
  also have "\<dots> = (8 * q + (7 - r)) mod 64" by (rule mod_mult_self2)
  also have "\<dots> = 8 * q + (7 - r)" using r8 q8 by simp
  finally show "pflip k mod 64 = pflip (k mod 64)" using pkm by simp
  have pf8: "\<And>X s. s < 8 \<Longrightarrow> pflip (8 * X + s) = 8 * X + (7 - s)"
  proof -
    fix X s :: nat assume "s < 8"
    then have "(8 * X + s) div 8 = X" "(8 * X + s) mod 8 = s" by simp_all
    then show "pflip (8 * X + s) = 8 * X + (7 - s)" unfolding pflip_def by simp
  qed
  have e1: "pflip k = 8 * (8 * a + q) + (7 - r)" using p by simp
  have e2: "pflip (8 * (8 * a + q) + (7 - r)) = 8 * (8 * a + q) + (7 - (7 - r))"
    by (rule pf8) (use r8 in simp)
  have "pflip (pflip k) = 8 * (8 * a + q) + (7 - (7 - r))" unfolding e1 by (rule e2)
  then show "pflip (pflip k) = k" using kk r8 by simp
qed

lemma pflip_lt:
  assumes k: "k < 128" shows "pflip k < 128"
proof -
  have "k div 8 \<le> 15" using k by simp
  then show ?thesis unfolding pflip_def by linarith
qed

lemma rbitL_brev:
  assumes "2 * j + k div 64 < length xs"
  shows "rbitL (map brev64 xs) j k = rbitL xs j (pflip k)"
  using assms by (simp add: rbitL_def brev64_bit pflip_split)

definition rmdist51 :: "nat \<Rightarrow> w64s list \<Rightarrow> (8, bool) seq \<Rightarrow> int" where
  "rmdist51 M xs m = (\<Sum>j<M. \<Sum>k<128. of_bool (rbitL xs j k \<noteq> rbitL (seq_to_list (rmWords51 m)) 0 k))"

lemma rmWords51_bit:
  assumes k: "k < 128"
  shows "rbitL (seq_to_list (rmWords51 m)) 0 k = bit (seq_to_word (rmCodeword m)) (pflip k)"
proof -
  have "seq_to_list (rmWords51 m) = map brev64 (seq_to_list (rmWords m))"
    by (simp add: rmWords51_def seq_to_list.map_seq)
  then have "rbitL (seq_to_list (rmWords51 m)) 0 k = rbitL (seq_to_list (rmWords m)) 0 (pflip k)"
    using k by (simp add: rbitL_brev)
  also have "\<dots> = bit (seq_to_word (rmCodeword m)) (pflip k)" by (rule rmWords_bit[OF pflip_lt[OF k]])
  finally show ?thesis .
qed

text \<open>Distance to the v5.1.0 codeword (the words the v5.1.0 encoder writes) equals the distance of
  the byte-reversed block to the v5.0.0 codeword.\<close>
theorem rmdist_brev:
  assumes l: "2 * M \<le> length xs"
  shows "rmdist M (map brev64 xs) m = rmdist51 M xs m"
proof -
  have inner: "\<And>j. j < M \<Longrightarrow>
     (\<Sum>k<128. of_bool (rbitL (map brev64 xs) j k \<noteq> bit (seq_to_word (rmCodeword m)) k) :: int)
     = (\<Sum>k<128. of_bool (rbitL xs j k \<noteq> rbitL (seq_to_list (rmWords51 m)) 0 k))"
  proof -
    fix j assume j: "j < M"
    have ix: "\<And>k. k < 128 \<Longrightarrow> 2 * j + k div 64 < length xs"
    proof -
      fix k :: nat assume "k < 128"
      then have "k div 64 \<le> 1" by simp
      then show "2 * j + k div 64 < length xs" using j l by linarith
    qed
    have "(\<Sum>k<128. of_bool (rbitL (map brev64 xs) j k \<noteq> bit (seq_to_word (rmCodeword m)) k) :: int)
          = (\<Sum>k<128. of_bool (rbitL xs j (pflip k) \<noteq> bit (seq_to_word (rmCodeword m)) k))"
      by (intro sum.cong refl) (simp add: rbitL_brev ix)
    also have "\<dots> = (\<Sum>k<128. of_bool (rbitL xs j k \<noteq> bit (seq_to_word (rmCodeword m)) (pflip k)))"
      by (rule sum.reindex_bij_witness[where i = pflip and j = pflip]) (auto simp: pflip_split pflip_lt)
    also have "\<dots> = (\<Sum>k<128. of_bool (rbitL xs j k \<noteq> rbitL (seq_to_list (rmWords51 m)) 0 k))"
      by (intro sum.cong refl) (simp add: rmWords51_bit)
    finally show "(\<Sum>k<128. of_bool (rbitL (map brev64 xs) j k \<noteq> bit (seq_to_word (rmCodeword m)) k) :: int)
     = (\<Sum>k<128. of_bool (rbitL xs j k \<noteq> rbitL (seq_to_list (rmWords51 m)) 0 k))" .
  qed
  show ?thesis unfolding rmdist_def rmdist51_def
  proof (rule sum.cong[OF refl])
    fix j assume "j \<in> {..<M}"
    then show "(\<Sum>k<128. of_bool (rbitL (map brev64 xs) j k \<noteq> bit (seq_to_word (rmCodeword m)) k) :: int)
     = (\<Sum>k<128. of_bool (rbitL xs j k \<noteq> rbitL (seq_to_list (rmWords51 m)) 0 k))"
      by (intro inner) simp
  qed
qed

text \<open>The v5.1.0 error-correction theorem, with distance measured to the v5.1.0 codeword.\<close>
theorem rm_decode51_correct_dist:
  fixes msg :: "('n1::len, (8, bool) seq) seq"
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16"
    and dist: "\<And>i. i < LEN('n1) \<Longrightarrow>
      rmdist51 LEN('mult) (take (2 * LEN('mult)) (drop (2 * LEN('mult) * i) (seq_to_list w)))
        (seq_to_list msg ! i) < 32 * int LEN('mult)"
  shows "rmDecode51`{'n1,'mult} w = msg"
proof (rule rm_decode51_correct[OF M1 M2])
  fix i assume i: "i < LEN('n1)"
  have lw: "length (seq_to_list w) = LEN('n1) * (2 * LEN('mult))" by simp
  have "2 * LEN('mult) \<le> length (take (2 * LEN('mult)) (drop (2 * LEN('mult) * i) (seq_to_list w)))"
  proof -
    have "2 * LEN('mult) * i + 2 * LEN('mult) \<le> LEN('n1) * (2 * LEN('mult))"
      using i by (metis add.commute mult.commute mult_Suc_right mult_le_mono2 Suc_leI)
    then show ?thesis using lw by simp
  qed
  then show "rmdist LEN('mult) (take (2 * LEN('mult)) (drop (2 * LEN('mult) * i) (map brev64 (seq_to_list w))))
        (seq_to_list msg ! i) < 32 * int LEN('mult)"
    using dist[OF i] by (simp add: take_map drop_map rmdist_brev)
qed

end
end
