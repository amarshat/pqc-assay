theory "RM51"
imports "Cryptol.Cryptol" RM RMDec
begin

context includes cryptol_translation_syntax begin
cryptol_definition brev32 :: "([32]) \<Rightarrow> ([32])" where
"brev32 x \<equiv> join`{4,8,Bit} (seq_compr`{4,[8],[8]} (\<lambda>(b :: [8]). (reverse`{8,Bit} b)) (split`{4,8,Bit} x))"

cryptol_definition brev64 :: "([64]) \<Rightarrow> ([64])" where
"brev64 x \<equiv> join`{8,8,Bit} (seq_compr`{8,[8],[8]} (\<lambda>(b :: [8]). (reverse`{8,Bit} b)) (split`{8,8,Bit} x))"

cryptol_definition expandSum51 :: "{'mult} ((fin 'mult) =?> ((['mult][4][32]) \<Rightarrow> ([128][16])))" where
"expandSum51 src \<equiv> RMDec.expandSum`{'mult} (seq_compr`{'mult,[4][32],[4][32]} (\<lambda>(c :: [4][32]). (seq_compr`{4,[32],[32]} (\<lambda>(x :: [32]). (brev32`{} x)) c)) src)"

cryptol_definition rmDecode51 :: "{'n1,'mult} ((fin 'n1,fin 'mult,'mult \<ge> 1,16 \<ge> (width 'mult)) =?> ((['n1 * (2 * 'mult)][64]) \<Rightarrow> (['n1][8])))" where
"rmDecode51 w \<equiv> RMDec.rmDecode`{'n1,'mult} (seq_compr`{'n1 * (2 * 'mult),[64],[64]} (\<lambda>(x :: [64]). (brev64`{} x)) w)"

cryptol_definition rmEncode51 :: "{'n1,'mult} ((fin 'n1,fin 'mult) =?> ((['n1][8]) \<Rightarrow> (['n1 * (2 * 'mult)][64])))" where
"rmEncode51 msg \<equiv> seq_compr`{'n1 * (2 * 'mult),[64],[64]} (\<lambda>(x :: [64]). (brev64`{} x)) (RM.rmEncode`{'n1,'mult} msg)"

cryptol_definition rmWords51 :: "([8]) \<Rightarrow> ([2][64])" where
"rmWords51 m \<equiv> seq_compr`{2,[64],[64]} (\<lambda>(x :: [64]). (brev64`{} x)) (RM.rmWords`{} m)"

end
end
