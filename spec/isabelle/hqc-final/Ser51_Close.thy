theory Ser51_Close
  imports PKE51 Ser51 HQC_RS51.RSEnc51_Correct
begin

text \<open>The round-trip theorems with the byte-lemma hypothesis ser discharged by Ser51.ser277,
  ser561, ser901. The remaining hypotheses are the RS codeword, the message bytes, the degree bounds
  of the sampled vectors, and the noise condition.\<close>

lemmas rt51_hqc1_closed = PKE51.rt51_hqc1[OF _ _ _ _ _ _ _ _ Ser51.ser277]
lemmas rt51_hqc3_closed = PKE51.rt51_hqc3[OF _ _ _ _ _ _ _ _ Ser51.ser561]
lemmas rt51_hqc5_closed = PKE51.rt51_hqc5[OF _ _ _ _ _ _ _ _ Ser51.ser901]

text \<open>The round trip for every message: the codeword is the lifted encoder's output on the generator
  rsGen51_<p> (as encrypt51_<p>.saw and roundtrip51_<p>.saw state it), so the RS codeword and top-bytes
  hypotheses are discharged by RSEnc51_Correct.rsEnc51_hqc<p>.\<close>

lemmas rt51_enc_hqc1 = rt51_hqc1_closed[OF RSEnc51_Correct.rsEnc51_hqc1[THEN conjunct1] RSEnc51_Correct.rsEnc51_hqc1[THEN conjunct2]]
lemmas rt51_enc_hqc3 = rt51_hqc3_closed[OF RSEnc51_Correct.rsEnc51_hqc3[THEN conjunct1] RSEnc51_Correct.rsEnc51_hqc3[THEN conjunct2]]
lemmas rt51_enc_hqc5 = rt51_hqc5_closed[OF RSEnc51_Correct.rsEnc51_hqc5[THEN conjunct1] RSEnc51_Correct.rsEnc51_hqc5[THEN conjunct2]]

end
