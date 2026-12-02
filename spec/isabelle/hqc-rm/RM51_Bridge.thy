theory RM51_Bridge
  imports RM51 RM_Bridge
begin

text \<open>v5.1.0's Reed-Muller decoder is the v5.0.0 one after brev64, the bit reversal within each byte
  (RM51.cry, lifted). So rm_decode_correct carries over with the hypothesis on the reversed input.\<close>

context includes cryptol_syntax begin

theorem rm_decode51_correct:
  fixes msg :: "('n1::len, (8, bool) seq) seq"
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16"
    and dist: "\<And>i. i < LEN('n1) \<Longrightarrow>
      rmdist LEN('mult) (take (2 * LEN('mult)) (drop (2 * LEN('mult) * i)
        (map brev64 (seq_to_list w)))) (seq_to_list msg ! i) < 32 * int LEN('mult)"
  shows "rmDecode51`{'n1,'mult} w = msg"
  unfolding rmDecode51_def
  using M1 M2
  apply (simp add: width_le16)
  apply (rule rm_decode_correct[OF M1 M2])
  using dist by (simp add: seq_to_list.map_seq)

end
end
