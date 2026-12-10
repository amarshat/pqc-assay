theory "Inst51"
imports "Cryptol.Cryptol" HQC_RM.RM51 HQC_RS51.RSDec51 HQC_RS51.RSEnc51
begin

context includes cryptol_translation_syntax begin
cryptol_definition cw51_1 :: "([16][8]) \<Rightarrow> ([46][8])" where
"cw51_1 msg \<equiv> RSEnc51.rsEnc51`{46,16} RSEnc51.rsGen51_1 msg"

cryptol_definition cw51_3 :: "([24][8]) \<Rightarrow> ([56][8])" where
"cw51_3 msg \<equiv> RSEnc51.rsEnc51`{56,24} RSEnc51.rsGen51_3 msg"

cryptol_definition cw51_5 :: "([32][8]) \<Rightarrow> ([90][8])" where
"cw51_5 msg \<equiv> RSEnc51.rsEnc51`{90,32} RSEnc51.rsGen51_5 msg"

cryptol_definition dec51_1 :: "([276][64]) \<Rightarrow> ([16][8])" where
"dec51_1 r \<equiv> RSDec51.rsDecode`{46,16,15} (RM51.rmDecode51`{46,3} r)"

cryptol_definition dec51_3 :: "([560][64]) \<Rightarrow> ([24][8])" where
"dec51_3 r \<equiv> RSDec51.rsDecode`{56,24,16} (RM51.rmDecode51`{56,5} r)"

cryptol_definition dec51_5 :: "([900][64]) \<Rightarrow> ([32][8])" where
"dec51_5 r \<equiv> RSDec51.rsDecode`{90,32,29} (RM51.rmDecode51`{90,5} r)"

cryptol_definition enc51_1 :: "([16][8]) \<Rightarrow> ([276][64])" where
"enc51_1 msg \<equiv> RM51.rmEncode51`{46,3} (cw51_1`{} msg)"

cryptol_definition enc51_3 :: "([24][8]) \<Rightarrow> ([560][64])" where
"enc51_3 msg \<equiv> RM51.rmEncode51`{56,5} (cw51_3`{} msg)"

cryptol_definition enc51_5 :: "([32][8]) \<Rightarrow> ([900][64])" where
"enc51_5 msg \<equiv> RM51.rmEncode51`{90,5} (cw51_5`{} msg)"

end
end
