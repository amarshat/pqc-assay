theory "RS51"
imports "Cryptol.Cryptol" GF256B
begin

context includes cryptol_translation_syntax begin
cryptol_definition rsEval :: "{'n} ((fin 'n) =?> ((['n]GF256B.GF) \<Rightarrow> (GF256B.GF \<Rightarrow> GF256B.GF)))" where
"rsEval c x \<equiv> foldl`{'n,GF256B.GF,GF256B.GF} (\<lambda>(acc :: GF256B.GF) (ci :: GF256B.GF). ((GF256B.gfMul`{} acc x) ^`{GF256B.GF} ci)) (0 :: GF256B.GF) (reverse`{'n,GF256B.GF} c)"

cryptol_definition isRS :: "{'n,'t} ((fin 'n,fin 't,'t \<ge> 1,8 \<ge> (width (2 * 't))) =?> ((['n]GF256B.GF) \<Rightarrow> Bit))" where
"isRS c \<equiv> and`{2 * 't} (seq_compr`{2 * 't,[8],Bit} (\<lambda>(i :: [8]). ((rsEval`{'n} c (GF256B.gfPow`{} GF256B.gfAlpha i)) ==`{GF256B.GF} (0 :: GF256B.GF))) (fromTo`{1,2 * 't,[8]}))"

end
end
