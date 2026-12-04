theory RMNoise
  imports Decode51_Full
begin

text \<open>The v5.1.0 Reed-Muller codeword plus a noise word: block i is at distance (rmdist51) exactly
  the Hamming weight of the noise in block i, so the bad blocks are the heavy noise blocks.\<close>

context includes cryptol_syntax begin

lemma enc51_list:
  "seq_to_list (rmEncode51`{'n1::len,'mult::len} c)
   = concat (map (\<lambda>b. concat (replicate LEN('mult) (seq_to_list (rmWords51 b)))) (seq_to_list c))"
  unfolding rmEncode51_def RM.rmEncode_def rmWords51_def
  apply (simp add: seq_to_list comp_def coerce_seq_len.rep_eq map_concat)
  apply (simp add: length_concat map_replicate sum_list_replicate mult.commute)
  apply (simp add: map_concat map_replicate)
  done

lemma rbitL_blk:
  assumes j: "j < M" and k: "k < 128" and l: "2 * M * i \<le> length ws"
  shows "rbitL (blk M i ws) j k = bit (seq_to_word (ws ! (2 * M * i + (2 * j + k div 64)))) (k mod 64)"
proof -
  have "2 * j + k div 64 < 2 * M" using j k by linarith
  then show ?thesis using l by (simp add: rbitL_def blk_def)
qed

lemma enc51_bit:
  assumes i: "i < LEN('n1::len)" and j: "j < LEN('mult::len)" and k: "k < 128"
  shows "rbitL (blk LEN('mult) i (seq_to_list (rmEncode51`{'n1,'mult} c))) j k
       = rbitL (seq_to_list (rmWords51 (seq_to_list c ! i))) 0 k"
proof -
  define M where "M = LEN('mult)"
  define L where "L b = seq_to_list (rmWords51 b)" for b
  have lL: "\<And>b. length (L b) = 2" by (simp add: L_def)
  have q: "2 * j + k div 64 < 2 * M" using j k by (simp add: M_def)
  have lw: "2 * LEN('mult) * i \<le> length (seq_to_list (rmEncode51`{'n1,'mult} c))"
    using i by (simp add: mult.commute mult.left_commute)
  have chunks: "\<forall>x\<in>set (map (\<lambda>b. concat (replicate M (L b))) (seq_to_list c)). length x = 2 * M"
    by (auto simp: lL length_concat map_replicate sum_list_replicate)
  have "seq_to_list (rmEncode51`{'n1,'mult} c) ! (2 * M * i + (2 * j + k div 64))
      = concat (replicate M (L (seq_to_list c ! i))) ! (2 * j + k div 64)"
  proof -
    have lt: "2 * M * i + (2 * j + k div 64) < 2 * M * length (map (\<lambda>b. concat (replicate M (L b))) (seq_to_list c))"
    proof -
      have "Suc i \<le> LEN('n1)" using i by simp
      then have "2 * M * Suc i \<le> 2 * M * LEN('n1)" by (rule mult_le_mono2)
      then show ?thesis using q by simp
    qed
    have d: "(2 * M * i + (2 * j + k div 64)) div (2 * M) = i" "(2 * M * i + (2 * j + k div 64)) mod (2 * M) = 2 * j + k div 64"
      using q by simp_all
    show ?thesis unfolding enc51_list M_def[symmetric] L_def[symmetric]
      using concat_uniform_nth[OF chunks lt] d i by simp
  qed
  also have "\<dots> = L (seq_to_list c ! i) ! (k div 64)"
  proof -
    have ch: "\<forall>x\<in>set (replicate M (L (seq_to_list c ! i))). length x = 2" by (simp add: lL)
    have lt: "2 * j + k div 64 < 2 * length (replicate M (L (seq_to_list c ! i)))" using q by simp
    show ?thesis using concat_uniform_nth[OF ch lt] j k by (simp add: M_def)
  qed
  finally show ?thesis
    using rbitL_blk[OF j k lw] k
    by (simp add: M_def L_def rbitL_def)
qed

definition nwt :: "nat \<Rightarrow> w64s list \<Rightarrow> nat \<Rightarrow> int" where
  "nwt M e i = (\<Sum>j<M. \<Sum>k<128. of_bool (rbitL (blk M i e) j k))"

theorem bad51_noise:
  fixes c :: "('n1::len, (8, bool) seq) seq" and w e :: "w64s list"
  assumes lw: "length w = LEN('n1) * (2 * LEN('mult::len))" and le: "length e = LEN('n1) * (2 * LEN('mult))"
    and hw: "\<And>q. q < LEN('n1) * (2 * LEN('mult)) \<Longrightarrow>
              seq_to_word (w ! q) = Bit_Operations.xor (seq_to_word (seq_to_list (rmEncode51`{'n1,'mult} c) ! q)) (seq_to_word (e ! q))"
  shows "bad51 LEN('mult) w (seq_to_list c) = {i. i < LEN('n1) \<and> 32 * int LEN('mult) \<le> nwt LEN('mult) e i}"
proof -
  define M where "M = LEN('mult)"
  have d: "rmdist51 M (blk M i w) (seq_to_list c ! i) = nwt M e i" if i: "i < LEN('n1)" for i
    unfolding rmdist51_def nwt_def
  proof (intro sum.cong refl)
    fix j k :: nat assume j: "j \<in> {..<M}" and k: "k \<in> {..<128}"
    then have j': "j < M" and k': "k < 128" by auto
    define q where "q = 2 * M * i + (2 * j + k div 64)"
    have ql: "q < LEN('n1) * (2 * LEN('mult))"
    proof -
      have "2 * j + k div 64 < 2 * M" using j' k' by simp
      moreover have "Suc i \<le> LEN('n1)" using i by simp
      then have "2 * M * Suc i \<le> 2 * M * LEN('n1)" by (rule mult_le_mono2)
      ultimately show ?thesis by (simp add: q_def M_def mult.commute mult.left_commute)
    qed
    have l1: "2 * M * i \<le> length w" "2 * M * i \<le> length e"
      using i lw le by (simp_all add: M_def mult.commute mult.left_commute)
    have bw: "rbitL (blk M i w) j k = (rbitL (blk M i (seq_to_list (rmEncode51`{'n1,'mult} c))) j k \<noteq> rbitL (blk M i e) j k)"
    proof -
      have l3: "2 * M * i \<le> length (seq_to_list (rmEncode51`{'n1,'mult} c))" using l1 lw by simp
      show ?thesis
        unfolding rbitL_blk[OF j' k' l1(1)] rbitL_blk[OF j' k' l1(2)] rbitL_blk[OF j' k' l3]
        using hw[OF ql[unfolded q_def]] by (simp add: bit_simps)
    qed
    show "of_bool (rbitL (blk M i w) j k \<noteq> rbitL (seq_to_list (rmWords51 (seq_to_list c ! i))) 0 k)
        = (of_bool (rbitL (blk M i e) j k) :: int)"
      using bw enc51_bit[OF i, of j k c] j' k' by (simp add: M_def)
  qed
  show ?thesis using d by (auto simp: bad51_def M_def)
qed

text \<open>Decryption at the model level: the received word is the v5.1.0 encoding of a Reed-Solomon codeword
  cs plus a noise word e. If at most t Reed-Muller blocks of e have weight 32 * mult or more, the
  lifted decoder returns the top k bytes of cs.\<close>

theorem decode51_noise:
  fixes cs :: "('n1::len, (8, bool) seq) seq" and r :: "('n1 * (2 * 'mult::len), (64, bool) seq) seq"
    and e :: "w64s list"
  assumes M1: "1 \<le> LEN('mult)" and M2: "LEN('mult) \<le> 16"
    and N: "LEN('n1) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and rs: "isRS`{'n1,'t} cs"
    and le: "length e = LEN('n1) * (2 * LEN('mult))"
    and hw: "\<And>q. q < LEN('n1) * (2 * LEN('mult)) \<Longrightarrow>
              seq_to_word (seq_to_list r ! q) = Bit_Operations.xor (seq_to_word (seq_to_list (rmEncode51`{'n1,'mult} cs) ! q)) (seq_to_word (e ! q))"
    and nb: "card {i. i < LEN('n1) \<and> 32 * int LEN('mult) \<le> nwt LEN('mult) e i} \<le> LEN('t)"
  shows "seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} r)) = drop (LEN('n1) - LEN('k)) (seq_to_list cs)"
proof -
  have lr: "length (seq_to_list r) = LEN('n1) * (2 * LEN('mult))" by simp
  have b: "bad51 LEN('mult) (seq_to_list r) (seq_to_list cs) = {i. i < LEN('n1) \<and> 32 * int LEN('mult) \<le> nwt LEN('mult) e i}"
    by (rule bad51_noise[OF lr le hw])
  show ?thesis by (rule code_decode51_correct_full[OF M1 M2 N K T rs]) (use nb b in simp)
qed

end
end
