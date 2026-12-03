theory Decode51
  imports HQC_RM.RM51_Dist
begin

text \<open>v5.1.0 code_decode at the model level: rmDecode51 (RM51.cry, the model SAW proves
  reed_muller_decode equal to), then a Reed-Solomon decoder. The bad blocks are those at distance
  32 * mult or more from the v5.1.0 Reed-Muller codeword of the byte the Reed-Solomon codeword has
  there; only they can decode to a wrong byte (rm51_wrong_in_bad).\<close>

context includes cryptol_syntax begin

definition blk :: "nat \<Rightarrow> nat \<Rightarrow> w64s list \<Rightarrow> w64s list" where
  "blk M i ws = take (2 * M) (drop (2 * M * i) ws)"

definition bad51 :: "nat \<Rightarrow> w64s list \<Rightarrow> (8, bool) seq list \<Rightarrow> nat set" where
  "bad51 M ws c = {i. i < length c \<and> 32 * int M \<le> rmdist51 M (blk M i ws) (c ! i)}"

definition wrong :: "(8, bool) seq list \<Rightarrow> (8, bool) seq list \<Rightarrow> nat set" where
  "wrong r c = {i. i < length c \<and> r ! i \<noteq> c ! i}"

lemma blk_length:
  assumes i: "i < N" and lw: "length ws = N * (2 * M)"
  shows "length (blk M i ws) = 2 * M"
proof -
  have "2 * M * i + 2 * M \<le> N * (2 * M)"
    using i by (metis add.commute mult.commute mult_Suc_right mult_le_mono2 Suc_leI)
  then show ?thesis using lw by (simp add: blk_def)
qed

lemma rm51_decode_nth:
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16" and i: "i < LEN('n1::len)"
  shows "seq_to_list (rmDecode51`{'n1,'mult} w) ! i
           = rmDecodeBlock`{'mult} (list_to_seq (blk LEN('mult) i (map brev64 (seq_to_list w))))"
proof -
  define M where "M = LEN('mult)"
  define ws where "ws = map brev64 (seq_to_list w)"
  have "seq_to_list (rmDecode51`{'n1,'mult} w) = map (rmDecodeBlock`{'mult} \<circ> list_to_seq) (group_list LEN('n1) (2 * M) ws)"
    using M1 M2 by (simp add: rmDecode51_def rmDecode_def seq_to_list.map_seq seq_to_list.groupBy width_le16 M_def ws_def)
  moreover have "group_list LEN('n1) (2 * M) ws ! i = blk M i ws"
    using i by (simp add: group_list_nth blk_def)
  ultimately show ?thesis using i by (simp add: M_def ws_def)
qed

text \<open>A block outside the bad set decodes to its byte; so every wrong byte is a bad block.\<close>
theorem rm51_wrong_in_bad:
  fixes c :: "(8, bool) seq list"
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16" and lc: "length c = LEN('n1::len)"
  shows "wrong (seq_to_list (rmDecode51`{'n1,'mult} w)) c \<subseteq> bad51 LEN('mult) (seq_to_list w) c"
proof
  fix i assume "i \<in> wrong (seq_to_list (rmDecode51`{'n1,'mult} w)) c"
  then have i: "i < LEN('n1)" and ne: "seq_to_list (rmDecode51`{'n1,'mult} w) ! i \<noteq> c ! i"
    using lc by (auto simp: wrong_def)
  show "i \<in> bad51 LEN('mult) (seq_to_list w) c"
  proof (rule ccontr)
    assume "i \<notin> bad51 LEN('mult) (seq_to_list w) c"
    then have d: "rmdist51 LEN('mult) (blk LEN('mult) i (seq_to_list w)) (c ! i) < 32 * int LEN('mult)"
      using i lc by (auto simp: bad51_def)
    have lb: "length (blk LEN('mult) i (seq_to_list w)) = 2 * LEN('mult)"
      by (rule blk_length[OF i]) simp
    have bm: "blk LEN('mult) i (map brev64 (seq_to_list w)) = map brev64 (blk LEN('mult) i (seq_to_list w))"
      by (simp add: blk_def take_map drop_map)
    have d': "rmdist LEN('mult) (blk LEN('mult) i (map brev64 (seq_to_list w))) (c ! i) < 32 * int LEN('mult)"
      unfolding bm using d lb by (simp add: rmdist_brev)
    have lx: "length (blk LEN('mult) i (map brev64 (seq_to_list w))) = 2 * LEN('mult)"
      using lb bm by simp
    have "rmDecodeBlock`{'mult} (list_to_seq (blk LEN('mult) i (map brev64 (seq_to_list w)))) = c ! i"
      by (rule rm_decode_block_correct'[OF M1 M2]) (use d' lx in \<open>simp add: s2l_l2s\<close>)
    then show False using ne rm51_decode_nth[OF M1 M2 i] by simp
  qed
qed

corollary rm51_wrong_card:
  fixes c :: "(8, bool) seq list"
  assumes "1 \<le> LEN('mult::len)" "LEN('mult) \<le> 16" "length c = LEN('n1::len)"
  shows "card (wrong (seq_to_list (rmDecode51`{'n1,'mult} w)) c) \<le> card (bad51 LEN('mult) (seq_to_list w) c)"
proof -
  have "finite (bad51 LEN('mult) (seq_to_list w) c)" by (simp add: bad51_def)
  then show ?thesis by (rule card_mono) (rule rm51_wrong_in_bad[OF assms])
qed

end

text \<open>The Reed-Solomon obligation: dec corrects up to delta wrong bytes of a codeword. Discharged later
  by the lifted RSDec51 model; until then every theorem below carries it as a hypothesis.\<close>
locale rs_decoder =
  fixes dec :: "(8, bool) seq list \<Rightarrow> (8, bool) seq list"
    and codeword :: "(8, bool) seq list \<Rightarrow> bool"
    and msg :: "(8, bool) seq list \<Rightarrow> (8, bool) seq list"
    and delta :: nat
  assumes rs_corrects: "codeword c \<Longrightarrow> length r = length c \<Longrightarrow> card (wrong r c) \<le> delta \<Longrightarrow> dec r = msg c"

context rs_decoder begin
context includes cryptol_syntax begin

text \<open>code_decode (v5.1.0) at the model level: if at most delta blocks are bad, the message comes back.\<close>
theorem code_decode51_correct:
  fixes c :: "(8, bool) seq list"
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16" and lc: "length c = LEN('n1::len)"
    and cw: "codeword c"
    and nb: "card (bad51 LEN('mult) (seq_to_list w) c) \<le> delta"
  shows "dec (seq_to_list (rmDecode51`{'n1,'mult} w)) = msg c"
proof (rule rs_corrects[OF cw])
  show "length (seq_to_list (rmDecode51`{'n1,'mult} w)) = length c" using lc by simp
  show "card (wrong (seq_to_list (rmDecode51`{'n1,'mult} w)) c) \<le> delta"
    using rm51_wrong_card[OF M1 M2 lc, of w] nb by simp
qed

end
end

end
