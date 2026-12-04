theory RS51_Gate
  imports GF_Bridge BM51 BMDec51 Pos51 RSDec51_Correct Decode51_Full RMNoise
begin

text \<open>Build-time gate: the bridge from the lifted v5.1.0 field operations (GF256B, RSDec51) to the word
  operations behind the field gf8 depends on no oracle and no proof hole.\<close>

ML \<open>
  let
    fun check nm th =
      (if Thm_Deps.has_skip_proof [th] then error ("ORACLE GATE: " ^ nm ^ " depends on a proof hole") else ();
       case Thm_Deps.all_oracles [th] of
         [] => writeln ("ORACLE GATE: " ^ nm ^ " has no oracles")
       | os => error ("ORACLE GATE: " ^ nm ^ " depends on [" ^
                      commas (map (fn ((n, _), _) => n) os) ^ "]"))
  in
    check "GF_Bridge.xtime_word" @{thm GF_Bridge.xtime_word};
    check "GF_Bridge.gfMul_word" @{thm GF_Bridge.gfMul_word};
    check "GF_Bridge.gm_word" @{thm GF_Bridge.gm_word};
    check "GF_Bridge.gfPow_gfpowb" @{thm GF_Bridge.gfPow_gfpowb};
    check "GF_Bridge.ginv_word" @{thm GF_Bridge.ginv_word};
    check "BM_List.bm_W" @{thm BM_List.bm_W};
    check "BM_Step.step_rel" @{thm BM_Step.step_rel};
    check "BM_Step.runW_locator(2)" @{thm BM_Step.runW_locator(2)};
    check "BM51.bm51_locator" @{thm BM51.bm51_locator};
    check "GF8_Pow.gfpowb_pow" @{thm GF8_Pow.gfpowb_pow};
    check "GF8_Pow.alpha_255" @{thm GF8_Pow.alpha_255};
    check "Syn51.syn51(2)" @{thm Syn51.syn51(2)};
    check "BMDec51.bm_syndromes51" @{thm BMDec51.bm_syndromes51};
    check "Pos51.evalAt51(2)" @{thm Pos51.evalAt51(2)};
    check "Pos51.evalTable51" @{thm Pos51.evalTable51};
    check "Pos51.errpos51" @{thm Pos51.errpos51};
    check "Pos51.errpos_decode51" @{thm Pos51.errpos_decode51};
    check "Forney51.zPoly51(2)" @{thm Forney51.zPoly51(2)};
    check "Forney51.batchInv51" @{thm Forney51.batchInv51};
    check "RSDec51_Correct.rsDecode51" @{thm RSDec51_Correct.rsDecode51};
    check "Decode51_Full.isRS_roots" @{thm Decode51_Full.isRS_roots};
    check "Decode51_Full.code_decode51_rs" @{thm Decode51_Full.code_decode51_rs};
    check "Decode51_Full.code_decode51_correct_full" @{thm Decode51_Full.code_decode51_correct_full};
    check "RMNoise.bad51_noise" @{thm RMNoise.bad51_noise};
    check "RMNoise.decode51_noise" @{thm RMNoise.decode51_noise}
  end
\<close>

end
