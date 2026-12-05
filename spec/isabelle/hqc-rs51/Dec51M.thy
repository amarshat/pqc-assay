theory "Dec51M"
imports "Cryptol.Cryptol"
begin

context includes cryptol_translation_syntax begin
cryptol_definition pkeDec51 :: "{'w,'nw,'k} ((fin 'w,fin 'nw,'nw \<ge> 'w,fin 'k) =?> (((['w][64]) \<Rightarrow> (['k][8])) \<Rightarrow> (((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> (['nw][64]))) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['nw][64]) \<Rightarrow> ((['w][64]) \<Rightarrow> (['k][8])))))))" where
"pkeDec51 decode mul y u v \<equiv> decode`{} (v ^`{['w][64]} (take`{'w,'nw - 'w,[64]} (mul`{} y u)))"

end
end
