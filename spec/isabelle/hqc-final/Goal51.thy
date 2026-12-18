theory "Goal51"
imports "Cryptol.Cryptol" HQC_RS51.Dec51M Inst51 HQC.KM1 HQC.KM3 HQC.KM5
begin

context includes cryptol_translation_syntax begin
cryptol_definition rtGoal51_1 :: "([16][8]) \<Rightarrow> (([277][64]) \<Rightarrow> (([277][64]) \<Rightarrow> (([277][64]) \<Rightarrow> (([277][64]) \<Rightarrow> (([277][64]) \<Rightarrow> (([277][64]) \<Rightarrow> ([16][8])))))))" where
"rtGoal51_1 msg x y h r1 r2 e \<equiv> Dec51M.rtS51`{276,277,16} Inst51.dec51_1 KM1.vmul (Inst51.enc51_1`{} msg) y h r1 r2 e (Dec51M.serS51`{277,2209} (x ^`{[277][64]} (KM1.vmul`{} y h)))"

cryptol_definition rtGoal51_3 :: "([24][8]) \<Rightarrow> (([561][64]) \<Rightarrow> (([561][64]) \<Rightarrow> (([561][64]) \<Rightarrow> (([561][64]) \<Rightarrow> (([561][64]) \<Rightarrow> (([561][64]) \<Rightarrow> ([24][8])))))))" where
"rtGoal51_3 msg x y h r1 r2 e \<equiv> Dec51M.rtS51`{560,561,24} Inst51.dec51_3 KM3.vmul (Inst51.enc51_3`{} msg) y h r1 r2 e (Dec51M.serS51`{561,4482} (x ^`{[561][64]} (KM3.vmul`{} y h)))"

cryptol_definition rtGoal51_5 :: "([32][8]) \<Rightarrow> (([901][64]) \<Rightarrow> (([901][64]) \<Rightarrow> (([901][64]) \<Rightarrow> (([901][64]) \<Rightarrow> (([901][64]) \<Rightarrow> (([901][64]) \<Rightarrow> ([32][8])))))))" where
"rtGoal51_5 msg x y h r1 r2 e \<equiv> Dec51M.rtS51`{900,901,32} Inst51.dec51_5 KM5.vmul (Inst51.enc51_5`{} msg) y h r1 r2 e (Dec51M.serS51`{901,7205} (x ^`{[901][64]} (KM5.vmul`{} y h)))"

end
end
