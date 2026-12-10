theory RS51_Gate
  imports GF_Bridge BM51 BMDec51 Pos51 RSDec51_Correct Decode51_Full RMNoise RSEnc51_Correct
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
    check "RMNoise.decode51_noise" @{thm RMNoise.decode51_noise};
    check "RSEnc51_Correct.enc_dvd" @{thm RSEnc51_Correct.enc_dvd};
    check "RSEnc51_Correct.isRS_of_roots" @{thm RSEnc51_Correct.isRS_of_roots};
    check "RSEnc51_Correct.rsEnc51_hqc1" @{thm RSEnc51_Correct.rsEnc51_hqc1};
    check "RSEnc51_Correct.rsEnc51_hqc3" @{thm RSEnc51_Correct.rsEnc51_hqc3};
    check "RSEnc51_Correct.rsEnc51_hqc5" @{thm RSEnc51_Correct.rsEnc51_hqc5}
  end
\<close>


text \<open>Axiom gate. The oracle check above does not see axioms. Every axiom of this theory's context
  that is not already an axiom of HOL's \<open>Main\<close> must be a definition (registered in the
  theory's specification table) or one of the type-declaration axioms Isabelle's typedecl, typedef and
  datatype packages generate (type arities, type_definition, and the internal morphism axioms). Any
  other axiom fails the build. In particular the Cryptol support session ships a theory
  \<open>Unsupported\<close> whose axiom \<open>unsupported: \<And>P. PROP P\<close> proves anything; it must not be in
  this context, and the check below fails the build if it is.\<close>

ML \<open>
  let
    val thy = @{theory};
    val main_axs = map #1 (Theory.all_axioms_of (Thy_Info.get_theory "Main"));
    val extra = subtract (op =) main_axs (map #1 (Theory.all_axioms_of thy));
    val defs = Defs.all_specifications_of (Theory.defs_of thy) |> maps (fn (_, specs) => map_filter #def specs);
    fun generated n =
      let val b = Long_Name.base_name n in
        String.isPrefix "arity_type_" b orelse String.isPrefix "type_definition" b orelse
        String.isSuffix "_ext" b orelse String.isSubstring "_IITN_" b orelse String.isSubstring "_pre_" b
      end;
    val plain = filter_out (fn n => member (op =) defs n orelse generated n) extra;
    val unsupported = exists (fn n => hd (Long_Name.explode n) = "Unsupported") extra;
  in
    if unsupported then error "AXIOM GATE: the Cryptol theory Unsupported (axiom: every proposition) is in the context" else ();
    case plain of
      [] => writeln ("AXIOM GATE: " ^ string_of_int (length extra) ^ " axioms beyond Main, all definitions or generated type axioms")
    | ns => error ("AXIOM GATE: axioms that are neither definitions nor generated type axioms: " ^ commas ns)
  end
\<close>

end
