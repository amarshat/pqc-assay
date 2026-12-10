theory "RSEnc51"
imports "Cryptol.Cryptol" GF256B
begin

context includes cryptol_translation_syntax begin
cryptol_definition rsEnc51 :: "{'n1,'k} ((fin 'n1,fin 'k,'n1 \<ge> (2 + 'k),'k \<ge> 1) =?> (([1 + ('n1 - 'k)][8]) \<Rightarrow> ((['k][8]) \<Rightarrow> (['n1][8]))))" where
"rsEnc51 g msg \<equiv> 
  let
    step = ((\<lambda>(p :: ['n1 - 'k]GF256B.GF) (m :: GF256B.GF). (
    let
      gate = ((m ^`{GF256B.GF} (last`{('n1 - 'k) - 1,GF256B.GF} p)) : GF256B.GF)
    in ((list_to_seq [(GF256B.gfMul`{} gate (g @`{1 + ('n1 - 'k),GF256B.GF,[8]} (0x0 :: [8]))) : GF256B.GF] :: [1]GF256B.GF) #`{1,('n1 - 'k) - 1,GF256B.GF} (seq_compr`{('n1 - 'k) - 1,((GF256B.GF)) \<times> (([8])),GF256B.GF} (\<lambda>((q :: GF256B.GF),(gj :: [8])). (q ^`{GF256B.GF} (GF256B.gfMul`{} gate gj))) (zip`{('n1 - 'k) - 1,(GF256B.GF),([8])} (seq_compr`{('n1 - 'k) - 1,GF256B.GF,(GF256B.GF)} (\<lambda>(q :: GF256B.GF). ((q))) (take`{('n1 - 'k) - 1,1,GF256B.GF} p)) (seq_compr`{('n1 - 'k) - 1,[8],([8])} (\<lambda>(gj :: [8]). ((gj))) (drop`{1,('n1 - 'k) - 1,[8]} (take`{'n1 - 'k,1,[8]} g)))))))) : ((['n1 - 'k]GF256B.GF) \<Rightarrow> (GF256B.GF \<Rightarrow> (['n1 - 'k]GF256B.GF))))
  in ((foldl`{'k,['n1 - 'k][8],GF256B.GF} step (zero`{['n1 - 'k][8]}) (reverse`{'k,GF256B.GF} msg)) #`{'n1 - 'k,'k,[8]} msg)"

cryptol_definition rsGen51_1 :: "[31][8]" where
"rsGen51_1  \<equiv> list_to_seq [0x4a :: [8],0x51 :: [8],0xe0 :: [8],0x72 :: [8],0xdd :: [8],0x73 :: [8],0x6e :: [8],0x58 :: [8],0x5b :: [8],0x97 :: [8],0x8b :: [8],0x97 :: [8],0x54 :: [8],0xb8 :: [8],0x15 :: [8],0xf2 :: [8],0x61 :: [8],0xc7 :: [8],0x57 :: [8],0x71 :: [8],0x68 :: [8],0xb8 :: [8],0xc5 :: [8],0x6f :: [8],0x59 :: [8],0x51 :: [8],0x9c :: [8],0x47 :: [8],0x80 :: [8],0xd9 :: [8],0x1 :: [8]] :: [31][8]"

cryptol_definition rsGen51_3 :: "[33][8]" where
"rsGen51_3  \<equiv> list_to_seq [0x38 :: [8],0xb4 :: [8],0x91 :: [8],0x1e :: [8],0x83 :: [8],0x69 :: [8],0x1c :: [8],0x3c :: [8],0x6b :: [8],0x21 :: [8],0xce :: [8],0xb8 :: [8],0x9b :: [8],0xf9 :: [8],0x99 :: [8],0xe7 :: [8],0x70 :: [8],0xb :: [8],0xe7 :: [8],0x1 :: [8],0x90 :: [8],0xc9 :: [8],0x47 :: [8],0x3e :: [8],0x8 :: [8],0x96 :: [8],0x8e :: [8],0xf6 :: [8],0x21 :: [8],0xd6 :: [8],0x1a :: [8],0x96 :: [8],0x1 :: [8]] :: [33][8]"

cryptol_definition rsGen51_5 :: "[59][8]" where
"rsGen51_5  \<equiv> list_to_seq [0x23 :: [8],0xcb :: [8],0x23 :: [8],0x34 :: [8],0xa5 :: [8],0x79 :: [8],0x7d :: [8],0x49 :: [8],0x88 :: [8],0x2a :: [8],0xeb :: [8],0x52 :: [8],0xe8 :: [8],0x7a :: [8],0x43 :: [8],0x62 :: [8],0x33 :: [8],0xbc :: [8],0xe6 :: [8],0x52 :: [8],0xa4 :: [8],0x75 :: [8],0x67 :: [8],0xb8 :: [8],0xd1 :: [8],0xda :: [8],0xf4 :: [8],0xb5 :: [8],0x7a :: [8],0xa :: [8],0x19 :: [8],0x8a :: [8],0xd8 :: [8],0xb6 :: [8],0xe1 :: [8],0x91 :: [8],0x64 :: [8],0xf4 :: [8],0x5 :: [8],0x8e :: [8],0xd5 :: [8],0xee :: [8],0xf :: [8],0x96 :: [8],0x3b :: [8],0x1c :: [8],0xf4 :: [8],0xde :: [8],0xfc :: [8],0x55 :: [8],0x7d :: [8],0x3b :: [8],0x34 :: [8],0xd7 :: [8],0xb4 :: [8],0x22 :: [8],0xad :: [8],0xd0 :: [8],0x1 :: [8]] :: [59][8]"

end
end
