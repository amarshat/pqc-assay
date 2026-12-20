theory Goal51_Close
  imports Inst51_Close Goal51
begin

text \<open>The round trip stated on the one named goal of model/cryptol/hqc51/Goal51.cry (lifted as Goal51).
  roundtrip51_<p>.saw states its postcondition as m_out == rtGoal51_<p> msg x y h r1 r2 e over the sampler
  terms; the theorems below conclude rtGoal51_<p> msg x y h r1 r2 e = msg with all seven arguments
  universally quantified (fixes), so the C-level result is their instance at the SAW terms.
  scripts/hqc51_goal_check.py checks the shape of both statements; the join gate in Final_Gate checks the
  theorems' terms.\<close>

context includes cryptol_syntax begin

theorem rt51_goal_hqc1:
  fixes r1 r2 e h x y :: "(277, (64, bool) seq) seq" and msg :: "(16, (8, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 17669"
    and dy: "degree (Pl (L y)) < 17669" and dr1: "degree (Pl (L r1)) < 17669"
    and dr2: "degree (Pl (L r2)) < 17669" and dh: "degree (Pl (L h)) < 17669"
    and de: "degree (Pl (L e)) < 17669"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} (cw51_1 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 17669 - 1)) mod monom (1 :: gf2) (64 * 276) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list (cw51_1 msg))) \<le> 15"
  shows "rtGoal51_1 msg x y h r1 r2 e = msg"
  using rt51_inst_hqc1[OF assms] by (simp add: rtGoal51_1_def)

theorem rt51_goal_hqc3:
  fixes r1 r2 e h x y :: "(561, (64, bool) seq) seq" and msg :: "(24, (8, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 35851"
    and dy: "degree (Pl (L y)) < 35851" and dr1: "degree (Pl (L r1)) < 35851"
    and dr2: "degree (Pl (L r2)) < 35851" and dh: "degree (Pl (L h)) < 35851"
    and de: "degree (Pl (L e)) < 35851"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} (cw51_3 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 35851 - 1)) mod monom (1 :: gf2) (64 * 560) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list (cw51_3 msg))) \<le> 16"
  shows "rtGoal51_3 msg x y h r1 r2 e = msg"
  using rt51_inst_hqc3[OF assms] by (simp add: rtGoal51_3_def)

theorem rt51_goal_hqc5:
  fixes r1 r2 e h x y :: "(901, (64, bool) seq) seq" and msg :: "(32, (8, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 57637"
    and dy: "degree (Pl (L y)) < 57637" and dr1: "degree (Pl (L r1)) < 57637"
    and dr2: "degree (Pl (L r2)) < 57637" and dh: "degree (Pl (L h)) < 57637"
    and de: "degree (Pl (L e)) < 57637"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} (cw51_5 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 57637 - 1)) mod monom (1 :: gf2) (64 * 900) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list (cw51_5 msg))) \<le> 29"
  shows "rtGoal51_5 msg x y h r1 r2 e = msg"
  using rt51_inst_hqc5[OF assms] by (simp add: rtGoal51_5_def)

end

end
