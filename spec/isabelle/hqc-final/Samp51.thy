theory Samp51
  imports Inst51_Close
begin

text \<open>Hypothesis (i) of rt51_inst_hqc<p> from the samplers. samp51_<p>.saw proves that the C
  samplers (vect_set_random, vect_sample_fixed_weight2, and vect_sample_fixed_weight1 from an assumed
  bound on vect_generate_random_support1) leave hiZero51 vectors for any XOF output. hi_deg turns
  hiZero51 into the degree bound, and rt51_samp_hqc<p> restates the round trip with hiZero51
  hypotheses on x, y, r1, r2, e, h.\<close>

context includes cryptol_syntax begin

lemma hi_deg:
  fixes s :: "('nw::len, (64, bool) seq) seq"
  assumes h: "shiftr (seq_to_word (nth_seq s (LEN('nw) - 1))) r = 0" and r: "0 < r"
  shows "degree (Pl (L s)) < 64 * (LEN('nw) - 1) + r"
proof -
  have w: "seq_to_word (nth_seq s (LEN('nw) - 1)) = L s ! (LEN('nw) - 1)"
    by (simp add: L_def seq_to_list.nth_seq)
  have "degree (Pl (L s)) \<le> 64 * (LEN('nw) - 1) + r - 1"
  proof (rule degree_le, intro allI impI)
    fix j assume j: "64 * (LEN('nw) - 1) + r - 1 < j"
    show "coeff (Pl (L s)) j = 0"
    proof (cases "bitsof (L s) j")
      case False then show ?thesis by (simp add: coeff_Pl)
    next
      case True
      then have lt: "j div 64 < LEN('nw)" and b: "bit (L s ! (j div 64)) (j mod 64)"
        by (simp_all add: bitsof_def)
      have "64 * (LEN('nw) - 1) \<le> j" using j by linarith
      then have "LEN('nw) - 1 \<le> j div 64" using div_le_mono[of "64 * (LEN('nw) - 1)" j 64] by simp
      then have dj: "j div 64 = LEN('nw) - 1" using lt by linarith
      have "j = 64 * (j div 64) + j mod 64" by simp
      then have mj: "r \<le> j mod 64" using j dj by linarith
      have "bit (shiftr (L s ! (LEN('nw) - 1)) r) (j mod 64 - r)"
        using b dj mj by (simp add: shiftr_def bit_drop_bit_eq)
      then show ?thesis using h w by simp
    qed
  qed
  then show ?thesis using r by linarith
qed

lemma hi_deg1: "hiZero51`{277,5} (s :: (277, (64, bool) seq) seq) \<Longrightarrow> degree (Pl (L s)) < 17669"
  using hi_deg[of s 5] unfolding hiZero51_def by (simp add: word_seq_convs right_shift_def number_def)

lemma hi_deg3: "hiZero51`{561,11} (s :: (561, (64, bool) seq) seq) \<Longrightarrow> degree (Pl (L s)) < 35851"
  using hi_deg[of s 11] unfolding hiZero51_def by (simp add: word_seq_convs right_shift_def number_def)

lemma hi_deg5: "hiZero51`{901,37} (s :: (901, (64, bool) seq) seq) \<Longrightarrow> degree (Pl (L s)) < 57637"
  using hi_deg[of s 37] unfolding hiZero51_def by (simp add: word_seq_convs right_shift_def number_def)

theorem rt51_samp_hqc1:
  fixes r1 r2 e h x y :: "(277, (64, bool) seq) seq" and msg :: "(16, (8, bool) seq) seq"
  assumes hx: "hiZero51`{277,5} x" and hy: "hiZero51`{277,5} y" and hr1: "hiZero51`{277,5} r1"
    and hr2: "hiZero51`{277,5} r2" and hh: "hiZero51`{277,5} h" and he: "hiZero51`{277,5} e"
    and nb: "\<forall>w :: (46 * (2 * 3), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{46,3} (cw51_1 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 17669 - 1)) mod monom (1 :: gf2) (64 * 276) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{46,3} w)) (seq_to_list (cw51_1 msg))) \<le> 15"
  shows "rtS51`{276,277,16} dec51_1 KM1.vmul (enc51_1 msg) y h r1 r2 e (serS51`{277,2209} (logic_class.xor x (KM1.vmul y h))) = msg"
  by (rule rt51_inst_hqc1[OF hi_deg1[OF hx] hi_deg1[OF hy] hi_deg1[OF hr1] hi_deg1[OF hr2] hi_deg1[OF hh] hi_deg1[OF he] nb])

theorem rt51_samp_hqc3:
  fixes r1 r2 e h x y :: "(561, (64, bool) seq) seq" and msg :: "(24, (8, bool) seq) seq"
  assumes hx: "hiZero51`{561,11} x" and hy: "hiZero51`{561,11} y" and hr1: "hiZero51`{561,11} r1"
    and hr2: "hiZero51`{561,11} r2" and hh: "hiZero51`{561,11} h" and he: "hiZero51`{561,11} e"
    and nb: "\<forall>w :: (56 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{56,5} (cw51_3 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 35851 - 1)) mod monom (1 :: gf2) (64 * 560) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{56,5} w)) (seq_to_list (cw51_3 msg))) \<le> 16"
  shows "rtS51`{560,561,24} dec51_3 KM3.vmul (enc51_3 msg) y h r1 r2 e (serS51`{561,4482} (logic_class.xor x (KM3.vmul y h))) = msg"
  by (rule rt51_inst_hqc3[OF hi_deg3[OF hx] hi_deg3[OF hy] hi_deg3[OF hr1] hi_deg3[OF hr2] hi_deg3[OF hh] hi_deg3[OF he] nb])

theorem rt51_samp_hqc5:
  fixes r1 r2 e h x y :: "(901, (64, bool) seq) seq" and msg :: "(32, (8, bool) seq) seq"
  assumes hx: "hiZero51`{901,37} x" and hy: "hiZero51`{901,37} y" and hr1: "hiZero51`{901,37} r1"
    and hr2: "hiZero51`{901,37} r2" and hh: "hiZero51`{901,37} h" and he: "hiZero51`{901,37} e"
    and nb: "\<forall>w :: (90 * (2 * 5), (64, bool) seq) seq. Pl (L w) = Pl (L (rmEncode51`{90,5} (cw51_5 msg))) +
      ((Pl (L x) * Pl (L r2) + Pl (L r1) * Pl (L y) + Pl (L e)) mod (monom (1 :: gf2) 57637 - 1)) mod monom (1 :: gf2) (64 * 900) \<longrightarrow>
      card (wrong (seq_to_list (rmDecode51`{90,5} w)) (seq_to_list (cw51_5 msg))) \<le> 29"
  shows "rtS51`{900,901,32} dec51_5 KM5.vmul (enc51_5 msg) y h r1 r2 e (serS51`{901,7205} (logic_class.xor x (KM5.vmul y h))) = msg"
  by (rule rt51_inst_hqc5[OF hi_deg5[OF hx] hi_deg5[OF hy] hi_deg5[OF hr1] hi_deg5[OF hr2] hi_deg5[OF hh] hi_deg5[OF he] nb])

end

end
