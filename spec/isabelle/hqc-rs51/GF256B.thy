theory "GF256B"
imports "Cryptol.Cryptol"
begin

context includes cryptol_translation_syntax begin
type_synonym GF = "[8]"

cryptol_definition gfAlpha :: "GF" where
"gfAlpha  \<equiv> 3 :: GF"

cryptol_definition xtime :: "GF \<Rightarrow> GF" where
"xtime a \<equiv> (a <<`{8,Integer,Bit} (1 :: Integer)) ^`{GF} (if a @`{8,Bit,Integer} (0 :: Integer) then (0x1b :: [8]) else coerce (0 :: GF))"

cryptol_definition gfMul :: "GF \<Rightarrow> (GF \<Rightarrow> GF)" where
"gfMul a b \<equiv> foldl`{8,GF,[3]} (\<lambda>(acc :: GF) (i :: [3]). ((xtime`{} acc) ^`{GF} (if b @`{8,Bit,[3]} i then a else coerce (0 :: GF)))) (0 :: GF) (fromTo`{0,7,[3]})"

cryptol_definition gfPow :: "GF \<Rightarrow> (([8]) \<Rightarrow> GF)" where
"gfPow a e \<equiv> 
  let
    pw2 = ((\<lambda>(i :: Integer). ((scanl`{7,GF,Bit} (\<lambda>(x :: GF) (i__p0 :: Bit). (gfMul`{} x x)) a (zero`{[7]})) @`{8,GF,Integer} i)) : (Integer \<Rightarrow> GF))
  in (foldl`{8,GF,Integer} (\<lambda>(acc :: GF) (i :: Integer). (if e !`{8,Bit,Integer} i then (gfMul`{} acc (pw2`{} i)) else coerce acc)) (1 :: GF) (fromTo`{0,7,Integer}))"

cryptol_definition gfRed :: "([16]) \<Rightarrow> GF" where
"gfRed x \<equiv> drop`{8,8,Bit} (foldl`{8,[16],[4]} (\<lambda>(v :: [16]) (i :: [4]). (if v @`{16,Bit,[4]} i then (v ^`{[16]} ((0x11b :: [16]) <<`{16,[4],Bit} ((0x7 :: [4]) -`{[4]} i))) else coerce v)) x (fromTo`{0,7,[4]}))"

end
end
