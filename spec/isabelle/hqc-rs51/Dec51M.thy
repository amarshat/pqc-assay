theory "Dec51M"
imports "Cryptol.Cryptol"
begin

context includes cryptol_translation_syntax begin
cryptol_definition hiZero51 :: "{'nw,'r} ((fin 'nw,'nw \<ge> 1,fin 'r,64 \<ge> 'r) =?> ((['nw][64]) \<Rightarrow> Bit))" where
"hiZero51 s \<equiv> ((last`{'nw - 1,[64]} s) >>`{64,Integer,Bit} (number`{'r,Integer})) ==`{[64]} (zero`{[64]})"

cryptol_definition pkeDec51 :: "{'w,'nw,'k} ((fin 'w,fin 'nw,'nw \<ge> 'w,fin 'k) =?> (((['w][64]) \<Rightarrow> (['k][8])) \<Rightarrow> (((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> (['nw][64]))) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['w][64]) \<Rightarrow> (['k][8])))))))" where
"pkeDec51 decode mul y u v \<equiv> decode`{} (v ^`{['w][64]} (take`{'w,'nw - 'w,[64]} (mul`{} y u)))"

cryptol_definition pkeEnc51 :: "{'w,'nw} ((fin 'w,fin 'nw,'nw \<ge> 'w) =?> (((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> (['nw][64]))) \<Rightarrow> ((['w][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<times> (['w][64]))))))))))" where
"pkeEnc51 mul enc r1 r2 e h s \<equiv> (r1 ^`{['nw][64]} (mul`{} r2 h),enc ^`{['w][64]} (take`{'w,'nw - 'w,[64]} ((mul`{} r2 s) ^`{['nw][64]} e)))"

cryptol_definition rtS51 :: "{'w,'nw,'k} ((fin 'w,fin 'nw,'nw \<ge> 'w,fin 'k) =?> (((['w][64]) \<Rightarrow> (['k][8])) \<Rightarrow> (((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> (['nw][64]))) \<Rightarrow> ((['w][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> (['k][8])))))))))))" where
"rtS51 decode mul enc y h r1 r2 e s \<equiv> 
  let
    uv = ((pkeEnc51`{'w,'nw} mul enc r1 r2 e h s) : ((['nw][64]) \<times> (['w][64])))
  in (pkeDec51`{'w,'nw,'k} decode mul y ((\<lambda>(x,_). x) uv :: ['nw][64]) ((\<lambda>(_,x). x) uv :: ['w][64]))"

cryptol_definition serS51 :: "{'nw,'nb} ((fin 'nw,fin 'nb,(8 * 'nw) \<ge> 'nb) =?> ((['nw][64]) \<Rightarrow> (['nw][64])))" where
"serS51 s \<equiv> 
  let
    bs = ((join`{'nw,8,[8]} (seq_compr`{'nw,[64],[8][8]} (\<lambda>(w :: [64]). (reverse`{8,[8]} (split`{8,8,Bit} w))) s)) : ([8 * 'nw][8]))
  in (seq_compr`{'nw,[8][8],[64]} (\<lambda>(b :: [8][8]). (join`{8,8,Bit} (reverse`{8,[8]} b))) (split`{'nw,8,[8]} ((take`{'nb,(8 * 'nw) - 'nb,[8]} bs) #`{'nb,(8 * 'nw) - 'nb,[8]} (zero`{[(8 * 'nw) - 'nb][8]}))))"

end
end
