theory "RSDec51"
imports "Cryptol.Cryptol" GF256B
begin

context includes cryptol_translation_syntax begin
type_synonym W = "[16]"

type_synonym ('t) St = "([1 + 't]W) \<times> ([1 + 't]W) \<times> ([1 + 't]W) \<times> (W) \<times> (W) \<times> (W) \<times> (W) \<times> (W) \<times> (W)"

cryptol_definition apow :: "([32]) \<Rightarrow> GF256B.GF" where
"apow e \<equiv> GF256B.gfPow`{} GF256B.gfAlpha (drop`{24,8,Bit} (e %`{[32]} (0xff :: [32])))"

cryptol_definition ginv :: "W \<Rightarrow> W" where
"ginv a \<equiv> zext`{16,8} (GF256B.gfPow`{} (drop`{8,8,Bit} a) (0xfe :: [8]))"

cryptol_definition isZ :: "([8]) \<Rightarrow> ([8])" where
"isZ x \<equiv> if x ==`{[8]} (0x0 :: [8]) then 0x1 else 0x0 :: [8]"

cryptol_definition batchInv :: "{'k} ((fin 'k,'k \<ge> 1,8 \<ge> (width 'k)) =?> ((['k][8]) \<Rightarrow> (['k][8])))" where
"batchInv a \<equiv> 
  let
    safe = ((\<lambda>(x :: [8]). (x ||`{[8]} (isZ`{} x))) : (([8]) \<Rightarrow> ([8])));
    pre = ((scanl`{'k,GF256B.GF,[8]} (\<lambda>(acc :: GF256B.GF) (x :: [8]). (GF256B.gfMul`{} acc (safe`{} x))) (1 :: GF256B.GF) a) : ([1 + 'k]GF256B.GF));
    suf = ((scanl`{'k,GF256B.GF,[8]} (\<lambda>(s :: GF256B.GF) (x :: [8]). (GF256B.gfMul`{} s (safe`{} x))) (1 :: GF256B.GF) (reverse`{'k,[8]} a)) : ([1 + 'k]GF256B.GF));
    invAll = ((drop`{8,8,Bit} (ginv`{} (zext`{16,8} (pre @`{1 + 'k,[8],Integer} (number`{'k,Integer}))))) : ([8]))
  in (seq_compr`{'k,[8],[8]} (\<lambda>(i :: [8]). (GF256B.gfMul`{} (GF256B.gfMul`{} (pre @`{1 + 'k,GF256B.GF,[8]} i) (suf @`{1 + 'k,GF256B.GF,[8]} (((number`{'k,[8]}) -`{[8]} (0x1 :: [8])) -`{[8]} i))) invAll)) (fromToLessThan`{0,'k,[8]}))"

cryptol_definition gm :: "W \<Rightarrow> (W \<Rightarrow> W)" where
"gm a b \<equiv> zext`{16,8} (GF256B.gfMul`{} (drop`{8,8,Bit} a) (drop`{8,8,Bit} b))"

cryptol_definition bmIter :: "{'t} ((fin 't,'t \<ge> 1,16 \<ge> (width (2 * 't))) =?> (([2 * 't]W) \<Rightarrow> ((('t) St) \<Rightarrow> (W \<Rightarrow> (('t) St)))))" where
"bmIter syn i__p2 mu \<equiv> 
  let
    dmu = ((\<lambda>(_,_,_,_,_,_,_,_,x). x) i__p2 :: W);
    drho = ((\<lambda>(_,_,_,_,_,_,_,x,_). x) i__p2 :: W);
    rho = ((\<lambda>(_,_,_,_,_,_,x,_,_). x) i__p2 :: W);
    degSrho = ((\<lambda>(_,_,_,_,_,x,_,_,_). x) i__p2 :: W);
    i__p1 = ((\<lambda>(_,_,_,_,x,_,_,_,_). x) i__p2 :: W);
    degS = ((\<lambda>(_,_,_,x,_,_,_,_,_). x) i__p2 :: W);
    x = ((\<lambda>(_,_,x,_,_,_,_,_,_). x) i__p2 :: [1 + 't]W);
    i__p0 = ((\<lambda>(_,x,_,_,_,_,_,_,_). x) i__p2 :: [1 + 't]W);
    sig = ((\<lambda>(x,_,_,_,_,_,_,_,_). x) i__p2 :: [1 + 't]W);
    dmask = ((negate`{[16]} ((negate`{[16]} dmu) >>`{16,Integer,Bit} (15 :: Integer))) : ([16]));
    smu = (sig : ([1 + 't]W));
    degSmu = (degS : W);
    q = ((gm`{} dmu (ginv`{} drho)) : W);
    sig' = ((seq_compr`{1 + 't,((W)) \<times> (((W)) \<times> ((W))),W} (\<lambda>((s :: W),(xi :: W),(i :: W)). (if (i >=`{W} (1 :: W)) &&`{Bit} ((i <=`{W} (mu +`{W} (1 :: W))) &&`{Bit} (i <=`{W} (number`{'t,W}))) then (s ^`{W} (gm`{} q xi)) else coerce s)) (zip`{1 + 't,(W),((W)) \<times> ((W))} (seq_compr`{1 + 't,W,(W)} (\<lambda>(s :: W). ((s))) sig) (zip`{1 + 't,(W),(W)} (seq_compr`{1 + 't,W,(W)} (\<lambda>(xi :: W). ((xi))) x) (seq_compr`{1 + 't,W,(W)} (\<lambda>(i :: W). ((i))) (fromToLessThan`{0,1 + 't,W}))))) : ([1 + 't]W));
    degX = (((mu -`{W} rho) +`{W} degSrho) : W);
    grow = ((negate`{[16]} ((degSmu -`{[16]} degX) >>`{16,Integer,Bit} (15 :: Integer))) : ([16]));
    pm = ((dmask &&`{[16]} grow) : ([16]));
    degS' = ((degS ^`{W} (pm &&`{W} (degX ^`{W} degS))) : W);
    x' = (((list_to_seq [(x @`{1 + 't,W,Integer} (0 :: Integer)) : W] :: [1]W) #`{1,'t,W} (seq_compr`{'t,W,W} (\<lambda>(i :: W). ((pm &&`{W} (smu @`{1 + 't,W,W} (i -`{W} (1 :: W)))) ^`{W} ((complement`{W} pm) &&`{W} (x @`{1 + 't,W,W} (i -`{W} (1 :: W)))))) (fromTo`{1,'t,W}))) : ([1 + 't]W));
    degSrho' = ((degSrho ^`{W} (pm &&`{W} (degSmu ^`{W} degSrho))) : W);
    rho' = ((rho ^`{W} (pm &&`{W} (mu ^`{W} rho))) : W);
    drho' = ((drho ^`{W} (pm &&`{W} (dmu ^`{W} drho))) : W);
    syn' = ((syn #`{2 * 't,1,W} (list_to_seq [0 :: W] :: [1]W)) : ([1 + (2 * 't)]W));
    dmu' = ((if (mu +`{W} (1 :: W)) <`{W} (number`{2 * 't,W}) then (foldl`{'t,W,W} (\<lblot>^`{W}\<rblot>) (syn' @`{1 + (2 * 't),W,W} (mu +`{W} (1 :: W))) (seq_compr`{'t,W,W} (\<lambda>(i :: W). (if i <=`{W} (mu +`{W} (1 :: W)) then (gm`{} (sig' @`{1 + 't,W,W} i) (syn' @`{1 + (2 * 't),W,W} ((mu +`{W} (1 :: W)) -`{W} i))) else coerce (0 :: W))) (fromTo`{1,'t,W}))) else coerce dmu) : W)
  in ((sig',smu,x',degS',degSmu,degSrho',rho',drho',dmu'))"

cryptol_definition bm :: "{'t} ((fin 't,'t \<ge> 1,16 \<ge> (width (2 * 't))) =?> (([2 * 't]W) \<Rightarrow> (([1 + 't]W) \<Rightarrow> ([1 + 't]W))))" where
"bm syn sig0 \<equiv> 
  let
    st0 = (((update`{1 + 't,W,[8]} sig0 (0x0 :: [8]) (1 :: W),zero`{[1 + 't]W},(list_to_seq [0 :: W,1 :: W] :: [2]W) #`{2,'t - 1,W} (zero`{['t - 1]W}),0 :: W,0 :: W,0 :: W,negate`{W} (1 :: W),1 :: W,syn @`{2 * 't,W,Integer} (0 :: Integer))) : (('t) St))
  in ((\<lambda>(x,_,_,_,_,_,_,_,_). x) (foldl`{2 * 't,('t) St,W} (bmIter`{'t} syn) st0 (fromToLessThan`{0,2 * 't,W})) :: [1 + 't]W)"

cryptol_definition nzMask :: "W \<Rightarrow> W" where
"nzMask x \<equiv> if (x ==`{W} (0 :: W)) ||`{Bit} (x ==`{W} (0x8000 :: [16])) then (0 :: W) else coerce (0xffff :: [16])"

cryptol_definition evalTable :: "{'n1,'k,'t} ((fin 'n1,fin 'k,fin 't,'n1 \<ge> 'k,255 \<ge> 'n1,16 \<ge> (width 't)) =?> (['k]['t][8]))" where
"evalTable  \<equiv> seq_compr`{'k,[8],['t][8]} (\<lambda>(i :: [8]). (
  let
    xi = ((GF256B.gfPow`{} GF256B.gfAlpha ((0xff :: [8]) -`{[8]} (i +`{[8]} (number`{'n1 - 'k,[8]})))) : GF256B.GF)
  in (seq_compr`{'t,[16],[8]} (\<lambda>(j :: [16]). (GF256B.gfPow`{} xi (drop`{8,8,Bit} (j +`{[16]} (0x1 :: [16]))))) (fromToLessThan`{0,'t,[16]})))) (fromToLessThan`{0,'k,[8]})"

cryptol_definition evalAt :: "{'t} ((fin 't,'t \<ge> 1,16 \<ge> (width 't)) =?> (([1 + 't]W) \<Rightarrow> ((['t][8]) \<Rightarrow> W)))" where
"evalAt poly pw \<equiv> foldl`{'t,W,W} (\<lblot>^`{W}\<rblot>) (poly @`{1 + 't,W,Integer} (0 :: Integer)) (seq_compr`{'t,((W)) \<times> (([8])),W} (\<lambda>((j :: W),(b :: [8])). (gm`{} (poly @`{1 + 't,W,W} j) (zext`{16,8} b))) (zip`{'t,(W),([8])} (seq_compr`{'t,W,(W)} (\<lambda>(j :: W). ((j))) (fromTo`{1,'t,W})) (seq_compr`{'t,[8],([8])} (\<lambda>(b :: [8]). ((b))) pw)))"

cryptol_definition sigmaOdd :: "{'t} ((fin 't,16 \<ge> (width 't)) =?> (([1 + 't]W) \<Rightarrow> ([1 + 't]W)))" where
"sigmaOdd sig \<equiv> seq_compr`{1 + 't,((W)) \<times> ((W)),W} (\<lambda>((s :: W),(i :: W)). (if i !`{16,Bit,Integer} (0 :: Integer) then s else coerce (0 :: W))) (zip`{1 + 't,(W),(W)} (seq_compr`{1 + 't,W,(W)} (\<lambda>(s :: W). ((s))) sig) (seq_compr`{1 + 't,W,(W)} (\<lambda>(i :: W). ((i))) (fromToLessThan`{0,1 + 't,W})))"

cryptol_definition zPoly :: "{'t} ((fin 't,'t \<ge> 1,16 \<ge> (width (2 * 't))) =?> (([2 * 't]W) \<Rightarrow> (([1 + 't]W) \<Rightarrow> ([1 + 't]W))))" where
"zPoly syn sig \<equiv> (list_to_seq [1 :: W] :: [1]W) #`{1,'t,W} (seq_compr`{'t,W,W} (\<lambda>(i :: W). ((foldl`{'t,W,W} (\<lblot>^`{W}\<rblot>) (syn @`{2 * 't,W,W} i) (seq_compr`{'t,W,W} (\<lambda>(j :: W). (if j <`{W} i then (gm`{} (sig @`{1 + 't,W,W} (j +`{W} (1 :: W))) (syn @`{2 * 't,W,W} ((i -`{W} (1 :: W)) -`{W} j))) else coerce (0 :: W))) (fromToLessThan`{0,'t,W}))) ^`{W} (sig @`{1 + 't,W,W} (i +`{W} (1 :: W))))) (fromToLessThan`{0,'t,W}))"

cryptol_definition correctErrors :: "{'n1,'k,'t} ((fin 'n1,fin 'k,fin 't,'n1 \<ge> 'k,255 \<ge> 'n1,'t \<ge> 1,'k \<ge> 1,8 \<ge> (width 'k),16 \<ge> (width (2 * 't)),16 \<ge> (width 't)) =?> ((['n1][8]) \<Rightarrow> (([2 * 't]W) \<Rightarrow> (([1 + 't]W) \<Rightarrow> ((['k][8]) \<Rightarrow> (['k][8]))))))" where
"correctErrors cdw syn sig pos \<equiv> 
  let
    z = ((zPoly`{'t} syn sig) : ([1 + 't]W));
    so = ((sigmaOdd`{'t} sig) : ([1 + 't]W));
    num = ((seq_compr`{'k,['t][8],[8]} (\<lambda>(row :: ['t][8]). (drop`{8,8,Bit} (evalAt`{'t} z row))) (evalTable`{'n1,'k,'t})) : (['k][8]));
    den = ((seq_compr`{'k,['t][8],[8]} (\<lambda>(row :: ['t][8]). (drop`{8,8,Bit} (evalAt`{'t} so row))) (evalTable`{'n1,'k,'t})) : (['k][8]));
    invDen = ((batchInv`{'k} den) : (['k][8]))
  in (seq_compr`{'k,(([8])) \<times> ((([8])) \<times> ((([8])) \<times> ((([8])) \<times> (([8]))))),[8]} (\<lambda>((p :: [8]),(nm :: [8]),(dn :: [8]),(iv :: [8]),(i :: [8])). (
  let
    valid = (((nzMask`{} (zext`{16,8} p)) &&`{W} (nzMask`{} (zext`{16,8} dn))) : W)
  in ((cdw @`{'n1,[8],[8]} (i +`{[8]} (number`{'n1 - 'k,[8]}))) ^`{[8]} (drop`{8,8,Bit} (valid &&`{[16]} (zext`{16,8} (GF256B.gfMul`{} nm iv))))))) (zip`{'k,([8]),(([8])) \<times> ((([8])) \<times> ((([8])) \<times> (([8]))))} (seq_compr`{'k,[8],([8])} (\<lambda>(p :: [8]). ((p))) pos) (zip`{'k,([8]),(([8])) \<times> ((([8])) \<times> (([8])))} (seq_compr`{'k,[8],([8])} (\<lambda>(nm :: [8]). ((nm))) num) (zip`{'k,([8]),(([8])) \<times> (([8]))} (seq_compr`{'k,[8],([8])} (\<lambda>(dn :: [8]). ((dn))) den) (zip`{'k,([8]),([8])} (seq_compr`{'k,[8],([8])} (\<lambda>(iv :: [8]). ((iv))) invDen) (seq_compr`{'k,[8],([8])} (\<lambda>(i :: [8]). ((i))) (fromToLessThan`{0,'k,[8]})))))))"

cryptol_definition errorPositions :: "{'n1,'k,'t} ((fin 'n1,fin 'k,fin 't,'n1 \<ge> 'k,255 \<ge> 'n1,'t \<ge> 1,16 \<ge> (width 't)) =?> (([1 + 't]W) \<Rightarrow> (['k][8])))" where
"errorPositions sig \<equiv> seq_compr`{'k,['t][8],[8]} (\<lambda>(row :: ['t][8]). (isZ`{} (drop`{8,8,Bit} (evalAt`{'t} sig row)))) (evalTable`{'n1,'k,'t})"

cryptol_definition syndromes :: "{'n1,'t} ((fin 'n1,fin 't,'n1 \<ge> 1,'t \<ge> 1,32 \<ge> (width 'n1),32 \<ge> (width (2 * 't))) =?> (([2 * 't]W) \<Rightarrow> ((['n1][8]) \<Rightarrow> ([2 * 't]W))))" where
"syndromes s0 cdw \<equiv> seq_compr`{2 * 't,((W)) \<times> (([32])),W} (\<lambda>((s :: W),(i :: [32])). ((foldl`{'n1 - 1,W,W} (\<lblot>^`{W}\<rblot>) s (seq_compr`{'n1 - 1,(([8])) \<times> (([32])),W} (\<lambda>((c :: [8]),(j :: [32])). (gm`{} (zext`{16,8} c) (zext`{16,8} (apow`{} ((i +`{[32]} (0x1 :: [32])) *`{[32]} j))))) (zip`{'n1 - 1,([8]),([32])} (seq_compr`{'n1 - 1,[8],([8])} (\<lambda>(c :: [8]). ((c))) (drop`{1,'n1 - 1,[8]} cdw)) (seq_compr`{'n1 - 1,[32],([32])} (\<lambda>(j :: [32]). ((j))) (fromToLessThan`{1,'n1,[32]}))))) ^`{W} (zext`{16,8} (cdw @`{'n1,[8],Integer} (0 :: Integer))))) (zip`{2 * 't,(W),([32])} (seq_compr`{2 * 't,W,(W)} (\<lambda>(s :: W). ((s))) s0) (seq_compr`{2 * 't,[32],([32])} (\<lambda>(i :: [32]). ((i))) (fromToLessThan`{0,2 * 't,[32]})))"

cryptol_definition rsDecode :: "{'n1,'k,'t} ((fin 'n1,fin 'k,fin 't,'n1 \<ge> 'k,'n1 \<ge> 1,255 \<ge> 'n1,'t \<ge> 1,'k \<ge> 1,8 \<ge> (width 'k),16 \<ge> (width (2 * 't)),16 \<ge> (width 't),32 \<ge> (width 'n1),32 \<ge> (width (2 * 't))) =?> ((['n1][8]) \<Rightarrow> (['k][8])))" where
"rsDecode cdw \<equiv> 
  let
    syn = ((syndromes`{'n1,'t} (zero`{[2 * 't]W}) cdw) : ([2 * 't]W));
    sig = ((bm`{'t} syn (zero`{[1 + 't]W})) : ([1 + 't]W))
  in (correctErrors`{'n1,'k,'t} cdw syn sig (errorPositions`{'n1,'k,'t} sig))"

end
end
