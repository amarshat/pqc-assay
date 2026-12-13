theory Inst51_Nonvac
  imports Inst51_Close
begin

text \<open>The hypotheses of rt51_inst_hqc<p> can all hold at once: with the zero key and zero coins the
  noise is zero, no Reed-Muller block carries noise, and Noise51.heavy_imp_sym gives the bound on wrong
  blocks. So the theorem is not vacuous. (At zero noise the conclusion is the plain round trip.)\<close>

context includes cryptol_syntax begin

lemma Pl_replicate0: "Pl (replicate n 0) = 0"
  by (induct n) simp_all

lemma bw_zero: "bw M 0 i = 0"
  by (simp add: bw_def)

lemma len15: "(15 :: nat) = LEN(15)" by simp
lemma len16: "(16 :: nat) = LEN(16)" by simp
lemma len29: "(29 :: nat) = LEN(29)" by simp

theorem rt51_inst_zero_hqc1:
  "rtS51`{276,277,16} dec51_1 KM1.vmul (enc51_1 msg) 0 0 0 0 0
     (serS51`{277,2209} (logic_class.xor 0 (KM1.vmul 0 0))) = msg"
  apply (rule rt51_inst_hqc1)
        prefer 7
        apply (subst len15)
        apply (rule heavy_imp_sym)
  by (simp_all add: L_zero Pl_replicate0 bw_zero)

theorem rt51_inst_zero_hqc3:
  "rtS51`{560,561,24} dec51_3 KM3.vmul (enc51_3 msg) 0 0 0 0 0
     (serS51`{561,4482} (logic_class.xor 0 (KM3.vmul 0 0))) = msg"
  apply (rule rt51_inst_hqc3)
        prefer 7
        apply (subst len16)
        apply (rule heavy_imp_sym)
  by (simp_all add: L_zero Pl_replicate0 bw_zero)

theorem rt51_inst_zero_hqc5:
  "rtS51`{900,901,32} dec51_5 KM5.vmul (enc51_5 msg) 0 0 0 0 0
     (serS51`{901,7205} (logic_class.xor 0 (KM5.vmul 0 0))) = msg"
  apply (rule rt51_inst_hqc5)
        prefer 7
        apply (subst len29)
        apply (rule heavy_imp_sym)
  by (simp_all add: L_zero Pl_replicate0 bw_zero)

end

end
