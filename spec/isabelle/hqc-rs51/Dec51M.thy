theory "Dec51M"
imports "Cryptol.Cryptol"
begin

context includes cryptol_translation_syntax begin
cryptol_definition pkeDec51 :: "{'w,'nw,'k} ((fin 'w,fin 'nw,'nw \<ge> 'w,fin 'k) =?> (((['w][64]) \<Rightarrow> (['k][8])) \<Rightarrow> (((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> (['nw][64]))) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['w][64]) \<Rightarrow> (['k][8])))))))" where
"pkeDec51 decode mul y u v \<equiv> decode`{} (v ^`{['w][64]} (take`{'w,'nw - 'w,[64]} (mul`{} y u)))"

cryptol_definition pkeEnc51 :: "{'w,'nw} ((fin 'w,fin 'nw,'nw \<ge> 'w) =?> (((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> (['nw][64]))) \<Rightarrow> ((['w][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<times> (['w][64]))))))))))" where
"pkeEnc51 mul enc r1 r2 e h s \<equiv> (r1 ^`{['nw][64]} (mul`{} r2 h),enc ^`{['w][64]} (take`{'w,'nw - 'w,[64]} ((mul`{} r2 s) ^`{['nw][64]} e)))"

end
end
