theory "RMDec"
imports "Cryptol.Cryptol" RM
begin

context includes cryptol_translation_syntax begin
type_synonym Exp = "[128][16]"

cryptol_definition findPeaks :: "Exp \<Rightarrow> ([32])" where
"findPeaks tr \<equiv> 
  let
    step = ((\<lambda>(i__p3 :: ([32]) \<times> ([32]) \<times> ([32])) (i__p4 :: ([16]) \<times> ([32])). (
    let
      pp = ((\<lambda>(_,_,x). x) i__p3 :: [32]);
      pv = ((\<lambda>(_,x,_). x) i__p3 :: [32]);
      pa = ((\<lambda>(x,_,_). x) i__p3 :: [32]);
      i = ((\<lambda>(_,x). x) i__p4 :: [32]);
      t16 = ((\<lambda>(x,_). x) i__p4 :: [16]);
      t = ((sext`{32,16} t16) : ([32]));
      a = ((if t >$`{[32]} (0x0 :: [32]) then t else coerce (negate`{[32]} t)) : ([32]))
    in (if a >$`{[32]} pa then ((a,t,i)) else coerce ((pa,pv,pp))))) : ((([32]) \<times> ([32]) \<times> ([32])) \<Rightarrow> ((([16]) \<times> ([32])) \<Rightarrow> (([32]) \<times> ([32]) \<times> ([32])))));
    i__p2 = ((foldl`{128,([32]) \<times> ([32]) \<times> ([32]),([16]) \<times> ([32])} step ((0x0 :: [32],0x0 :: [32],0x0 :: [32])) (zip`{128,[16],[32]} tr (fromTo`{0,127,[32]}))) : (([32]) \<times> ([32]) \<times> ([32])));
    i__p1 = ((\<lambda>(x,_,_). x) i__p2 :: [32]);
    val = ((\<lambda>(_,x,_). x) i__p2 :: [32]);
    pos = ((\<lambda>(_,_,x). x) i__p2 :: [32])
  in (pos ||`{[32]} (if val >$`{[32]} (0x0 :: [32]) then 0x80 else 0x0 :: [32]))"

cryptol_definition hadStep :: "Exp \<Rightarrow> Exp" where
"hadStep p \<equiv> (seq_compr`{64,[8],[16]} (\<lambda>(i :: [8]). ((p @`{128,[16],[8]} ((0x2 :: [8]) *`{[8]} i)) +`{[16]} (p @`{128,[16],[8]} (((0x2 :: [8]) *`{[8]} i) +`{[8]} (0x1 :: [8]))))) (fromTo`{0,63,[8]})) #`{64,64,[16]} (seq_compr`{64,[8],[16]} (\<lambda>(i :: [8]). ((p @`{128,[16],[8]} ((0x2 :: [8]) *`{[8]} i)) -`{[16]} (p @`{128,[16],[8]} (((0x2 :: [8]) *`{[8]} i) +`{[8]} (0x1 :: [8]))))) (fromTo`{0,63,[8]}))"

cryptol_definition hadPasses :: "Exp \<Rightarrow> ([8]Exp)" where
"hadPasses x \<equiv> scanl`{7,Exp,Bit} (\<lambda>(p :: Exp) (i__p0 :: Bit). (hadStep`{} p)) x (zero`{[7]})"

cryptol_definition toU32 :: "([2][64]) \<Rightarrow> ([4][32])" where
"toU32 ws \<equiv> list_to_seq [(drop`{32,32,Bit} (ws @`{2,[64],Integer} (0 :: Integer))) : ([32]),(take`{32,32,Bit} (ws @`{2,[64],Integer} (0 :: Integer))) : ([32]),(drop`{32,32,Bit} (ws @`{2,[64],Integer} (1 :: Integer))) : ([32]),(take`{32,32,Bit} (ws @`{2,[64],Integer} (1 :: Integer))) : ([32])] :: [4][32]"

cryptol_definition expandSum :: "{'mult} ((fin 'mult) =?> ((['mult][4][32]) \<Rightarrow> Exp))" where
"expandSum src \<equiv> seq_compr`{128,[8],[16]} (\<lambda>(k :: [8]). (sum`{'mult,[16]} (seq_compr`{'mult,[4][32],[16]} (\<lambda>(cw :: [4][32]). (zext`{16,1} (list_to_seq [(cw @`{4,[32],[8]} (k /`{[8]} (0x20 :: [8]))) !`{32,Bit,[8]} (k %`{[8]} (0x20 :: [8]))] :: [1]))) src))) (fromTo`{0,127,[8]})"

cryptol_definition rmDecodeBlock :: "{'mult} ((fin 'mult,'mult \<ge> 1,16 \<ge> (width 'mult)) =?> (([2 * 'mult][64]) \<Rightarrow> ([8])))" where
"rmDecodeBlock blk \<equiv> 
  let
    e = ((expandSum`{'mult} (seq_compr`{'mult,[2][64],[4][32]} (\<lambda>(c :: [2][64]). (toU32`{} c)) (split`{'mult,2,[64]} blk))) : Exp);
    t = (((hadPasses`{} e) @`{8,Exp,Integer} (7 :: Integer)) : Exp);
    t' = ((update`{128,[16],[8]} t (0x0 :: [8]) ((t @`{128,[16],Integer} (0 :: Integer)) -`{[16]} ((0x40 :: [16]) *`{[16]} (number`{'mult,[16]})))) : ([128][16]))
  in (drop`{24,8,Bit} (findPeaks`{} t'))"

cryptol_definition decodesClean :: "{'mult} ((fin 'mult,'mult \<ge> 1,16 \<ge> (width 'mult)) =?> (([8]) \<Rightarrow> Bit))" where
"decodesClean m \<equiv> (rmDecodeBlock`{'mult} (join`{'mult,2,[64]} (seq_compr`{'mult,Bit,[2][64]} (\<lambda>(i__p5 :: Bit). (RM.rmWords`{} m)) (zero`{['mult]})))) ==`{[8]} m"

cryptol_definition rmDecode :: "{'n1,'mult} ((fin 'n1,fin 'mult,'mult \<ge> 1,16 \<ge> (width 'mult)) =?> ((['n1 * (2 * 'mult)][64]) \<Rightarrow> (['n1][8])))" where
"rmDecode w \<equiv> seq_compr`{'n1,[2 * 'mult][64],[8]} (\<lambda>(blk :: [2 * 'mult][64]). (rmDecodeBlock`{'mult} blk)) (split`{'n1,2 * 'mult,[64]} w)"

end
end
