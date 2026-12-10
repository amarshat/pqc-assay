theory Inst51_Close
  imports Ser51_Close Inst51
begin

text \<open>The round trip stated on the named instantiations of model/cryptol/hqc51/Inst51.cry (lifted as
  Inst51), which are the terms the SAW postconditions of decrypt51, encrypt51 and roundtrip51_<p>.saw
  use. The size coercions (276 = 46 * (2 * 3) and the like) are inside the lifted definitions, and the
  lemmas dec<p>, cw<p>, enc<p> unfold them to the forms Ser51_Close uses; so the conclusion below is
  the SAW term itself, with no coercion matched by reading.\<close>

context includes cryptol_syntax begin

lemma dec1: "dec51_1 = (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r)))"
  by (rule ext) (simp add: dec51_1_def)

lemma cw1: "cw51_1 msg = rsEnc51`{46,16} (coerce_seq_len rsGen51_1) msg"
  by (simp add: cw51_1_def)

lemma enc1: "enc51_1 msg = coerce_seq_len (rmEncode51`{46,3} (cw51_1 msg))"
  by (simp add: enc51_1_def)

theorem rt51_inst_hqc1:
  fixes r1 r2 e h x y :: "(277, (64, bool) seq) seq" and msg :: "(16, (8, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 17669"
    and dy: "degree (Pl (L y)) < 17669" and dr1: "degree (Pl (L r1)) < 17669"
    and dr2: "degree (Pl (L r2)) < 17669" and dh: "degree (Pl (L h)) < 17669"
    and de: "degree (Pl (L e)) < 17669"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} (cw51_1 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 17669 - 1)) mod monom (1 :: gf2) (64 * 276) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list (cw51_1 msg))) \<le> 15"
  shows "rtS51`{276,277,16} dec51_1 KM1.vmul (enc51_1 msg) y h r1 r2 e (serS51`{277,2209} (logic_class.xor x (KM1.vmul y h))) = msg"
proof -
  have "seq_to_list (rtS51`{276,277,16} (\<lambda>r. rsDecode`{46,16,15} (rmDecode51`{46,3} (coerce_seq_len r)))
            KM1.vmul (coerce_seq_len (rmEncode51`{46,3} (cw51_1 msg))) y h r1 r2 e (serS51`{277,2209} (logic_class.xor x (KM1.vmul y h)))) = seq_to_list msg"
    unfolding cw1 by (rule Ser51_Close.rt51_enc_hqc1) (use dx dy dr1 dr2 dh de nb[unfolded cw1] in simp_all)
  then show ?thesis unfolding dec1 enc1 by (simp add: seq_to_list_inject)
qed

lemma dec3: "dec51_3 = (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r)))"
  by (rule ext) (simp add: dec51_3_def)

lemma cw3: "cw51_3 msg = rsEnc51`{56,24} (coerce_seq_len rsGen51_3) msg"
  by (simp add: cw51_3_def)

lemma enc3: "enc51_3 msg = coerce_seq_len (rmEncode51`{56,5} (cw51_3 msg))"
  by (simp add: enc51_3_def)

theorem rt51_inst_hqc3:
  fixes r1 r2 e h x y :: "(561, (64, bool) seq) seq" and msg :: "(24, (8, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 35851"
    and dy: "degree (Pl (L y)) < 35851" and dr1: "degree (Pl (L r1)) < 35851"
    and dr2: "degree (Pl (L r2)) < 35851" and dh: "degree (Pl (L h)) < 35851"
    and de: "degree (Pl (L e)) < 35851"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} (cw51_3 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 35851 - 1)) mod monom (1 :: gf2) (64 * 560) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list (cw51_3 msg))) \<le> 16"
  shows "rtS51`{560,561,24} dec51_3 KM3.vmul (enc51_3 msg) y h r1 r2 e (serS51`{561,4482} (logic_class.xor x (KM3.vmul y h))) = msg"
proof -
  have "seq_to_list (rtS51`{560,561,24} (\<lambda>r. rsDecode`{56,24,16} (rmDecode51`{56,5} (coerce_seq_len r)))
            KM3.vmul (coerce_seq_len (rmEncode51`{56,5} (cw51_3 msg))) y h r1 r2 e (serS51`{561,4482} (logic_class.xor x (KM3.vmul y h)))) = seq_to_list msg"
    unfolding cw3 by (rule Ser51_Close.rt51_enc_hqc3) (use dx dy dr1 dr2 dh de nb[unfolded cw3] in simp_all)
  then show ?thesis unfolding dec3 enc3 by (simp add: seq_to_list_inject)
qed

lemma dec5: "dec51_5 = (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r)))"
  by (rule ext) (simp add: dec51_5_def)

lemma cw5: "cw51_5 msg = rsEnc51`{90,32} (coerce_seq_len rsGen51_5) msg"
  by (simp add: cw51_5_def)

lemma enc5: "enc51_5 msg = coerce_seq_len (rmEncode51`{90,5} (cw51_5 msg))"
  by (simp add: enc51_5_def)

theorem rt51_inst_hqc5:
  fixes r1 r2 e h x y :: "(901, (64, bool) seq) seq" and msg :: "(32, (8, bool) seq) seq"
  assumes dx: "degree (Pl (L x)) < 57637"
    and dy: "degree (Pl (L y)) < 57637" and dr1: "degree (Pl (L r1)) < 57637"
    and dr2: "degree (Pl (L r2)) < 57637" and dh: "degree (Pl (L h)) < 57637"
    and de: "degree (Pl (L e)) < 57637"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} (cw51_5 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 57637 - 1)) mod monom (1 :: gf2) (64 * 900) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list (cw51_5 msg))) \<le> 29"
  shows "rtS51`{900,901,32} dec51_5 KM5.vmul (enc51_5 msg) y h r1 r2 e (serS51`{901,7205} (logic_class.xor x (KM5.vmul y h))) = msg"
proof -
  have "seq_to_list (rtS51`{900,901,32} (\<lambda>r. rsDecode`{90,32,29} (rmDecode51`{90,5} (coerce_seq_len r)))
            KM5.vmul (coerce_seq_len (rmEncode51`{90,5} (cw51_5 msg))) y h r1 r2 e (serS51`{901,7205} (logic_class.xor x (KM5.vmul y h)))) = seq_to_list msg"
    unfolding cw5 by (rule Ser51_Close.rt51_enc_hqc5) (use dx dy dr1 dr2 dh de nb[unfolded cw5] in simp_all)
  then show ?thesis unfolding dec5 enc5 by (simp add: seq_to_list_inject)
qed

end

end
