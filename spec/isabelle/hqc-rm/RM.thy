theory "RM"
imports "Cryptol.Cryptol"
begin

context includes cryptol_translation_syntax begin
cryptol_definition rmBit :: "([8]) \<Rightarrow> (([7]) \<Rightarrow> Bit)" where
"rmBit m j \<equiv> (m !`{8,Bit,Integer} (7 :: Integer)) ^`{Bit} (foldr`{7,Bit,Bit} (\<lblot>^`{Bit}\<rblot>) False (seq_compr`{7,[3],Bit} (\<lambda>(i :: [3]). ((m !`{8,Bit,[3]} i) &&`{Bit} (j !`{7,Bit,[3]} i))) (fromTo`{0,6,[3]})))"

cryptol_definition rmCodeword :: "([8]) \<Rightarrow> ([128])" where
"rmCodeword m \<equiv> reverse`{128,Bit} (seq_compr`{128,[7],Bit} (\<lambda>(j :: [7]). (rmBit`{} m j)) (fromTo`{0,127,[7]}))"

cryptol_definition rmWords :: "([8]) \<Rightarrow> ([2][64])" where
"rmWords m \<equiv> reverse`{2,[64]} (split`{2,64,Bit} (rmCodeword`{} m))"

cryptol_definition rmEncode :: "{'n1,'mult} ((fin 'n1,fin 'mult) =?> ((['n1][8]) \<Rightarrow> (['n1 * (2 * 'mult)][64])))" where
"rmEncode msg \<equiv> join`{'n1,2 * 'mult,[64]} (seq_compr`{'n1,[8],[2 * 'mult][64]} (\<lambda>(b :: [8]). (join`{'mult,2,[64]} (seq_compr`{'mult,Bit,[2][64]} (\<lambda>(i__p0 :: Bit). (rmWords`{} b)) (zero`{['mult]})))) msg)"

cryptol_definition rmExtract :: "{'n1,'mult} ((fin 'n1,fin 'mult,'mult \<ge> 1) =?> ((['n1 * (2 * 'mult)][64]) \<Rightarrow> (['n1][8])))" where
"rmExtract w \<equiv> 
  let
    byteOf = ((\<lambda>(c :: [128]). ((list_to_seq [c !`{128,Bit,Integer} (0 :: Integer)] :: [1]) #`{1,7,Bit} (seq_compr`{7,[7],Bit} (\<lambda>(i :: [7]). ((c !`{128,Bit,Integer} (0 :: Integer)) ^`{Bit} (c !`{128,Bit,[7]} ((0x1 :: [7]) <<`{7,[7],Bit} i)))) (reverse`{7,[7]} (fromTo`{0,6,[7]}))))) : (([128]) \<Rightarrow> ([8])))
  in (seq_compr`{'n1,[2 * 'mult][64],[8]} (\<lambda>(blk :: [2 * 'mult][64]). (byteOf`{} (join`{2,64,Bit} (reverse`{2,[64]} (take`{2,(2 * 'mult) - 2,[64]} blk))))) (split`{'n1,2 * 'mult,[64]} w))"

end
end
