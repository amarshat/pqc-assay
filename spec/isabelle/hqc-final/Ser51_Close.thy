theory Ser51_Close
  imports PKE51 Ser51
begin

text \<open>The round-trip theorems with the byte-lemma hypothesis ser discharged by Ser51.ser277,
  ser561, ser901. The remaining hypotheses are the RS codeword, the message bytes, the degree bounds
  of the sampled vectors, and the noise condition.\<close>

lemmas rt51_hqc1_closed = PKE51.rt51_hqc1[OF _ _ _ _ _ _ _ _ Ser51.ser277]
lemmas rt51_hqc3_closed = PKE51.rt51_hqc3[OF _ _ _ _ _ _ _ _ Ser51.ser561]
lemmas rt51_hqc5_closed = PKE51.rt51_hqc5[OF _ _ _ _ _ _ _ _ Ser51.ser901]

end
