theory Final_Gate
  imports Inst51_Close PKE51 Ser51 Ser51_Close
begin

text \<open>Build-time gate: the HQC v5.1.0 decryption theorems depend on no oracle and no proof hole.\<close>

ML \<open>
  let
    fun check nm th =
      (if Thm_Deps.has_skip_proof [th] then error ("ORACLE GATE: " ^ nm ^ " depends on a proof hole") else ();
       case Thm_Deps.all_oracles [th] of
         [] => writeln ("ORACLE GATE: " ^ nm ^ " has no oracles")
       | os => error ("ORACLE GATE: " ^ nm ^ " depends on [" ^
                      commas (map (fn ((n, _), _) => n) os) ^ "]"))
  in
    check "Noise51.noise_poly" @{thm Noise51.noise_poly};
    check "Noise51.received_unique" @{thm Noise51.received_unique};
    check "Noise51.decode51_sym" @{thm Noise51.decode51_sym};
    check "Noise51.heavy_imp_sym" @{thm Noise51.heavy_imp_sym};
    check "Noise51.decode51_poly" @{thm Noise51.decode51_poly};
    check "Noise51.decrypt51_hqc1" @{thm Noise51.decrypt51_hqc1};
    check "Noise51.decrypt51_hqc3" @{thm Noise51.decrypt51_hqc3};
    check "Noise51.decrypt51_hqc5" @{thm Noise51.decrypt51_hqc5};
    check "Noise51.decrypt51_pke_hqc1" @{thm Noise51.decrypt51_pke_hqc1};
    check "Noise51.decrypt51_pke_hqc3" @{thm Noise51.decrypt51_pke_hqc3};
    check "Noise51.decrypt51_pke_hqc5" @{thm Noise51.decrypt51_pke_hqc5};
    check "PKE51.pke51_hqc1" @{thm PKE51.pke51_hqc1};
    check "PKE51.pke51_hqc3" @{thm PKE51.pke51_hqc3};
    check "PKE51.pke51_hqc5" @{thm PKE51.pke51_hqc5};
    check "PKE51.kg51_hqc1(1)" @{thm PKE51.kg51_hqc1(1)};
    check "PKE51.kg51_hqc1(2)" @{thm PKE51.kg51_hqc1(2)};
    check "PKE51.kg51_hqc3(1)" @{thm PKE51.kg51_hqc3(1)};
    check "PKE51.kg51_hqc3(2)" @{thm PKE51.kg51_hqc3(2)};
    check "PKE51.kg51_hqc5(1)" @{thm PKE51.kg51_hqc5(1)};
    check "PKE51.kg51_hqc5(2)" @{thm PKE51.kg51_hqc5(2)};
    check "PKE51.pke51_kg_hqc1" @{thm PKE51.pke51_kg_hqc1};
    check "PKE51.pke51_kg_hqc3" @{thm PKE51.pke51_kg_hqc3};
    check "PKE51.pke51_kg_hqc5" @{thm PKE51.pke51_kg_hqc5};
    check "PKE51.hi51_hqc1" @{thm PKE51.hi51_hqc1};
    check "PKE51.hi51_hqc3" @{thm PKE51.hi51_hqc3};
    check "PKE51.hi51_hqc5" @{thm PKE51.hi51_hqc5};
    check "PKE51.rt51_hqc1" @{thm PKE51.rt51_hqc1};
    check "PKE51.rt51_hqc3" @{thm PKE51.rt51_hqc3};
    check "PKE51.rt51_hqc5" @{thm PKE51.rt51_hqc5};
    check "Ser51.ser277" @{thm Ser51.ser277};
    check "Ser51.ser561" @{thm Ser51.ser561};
    check "Ser51.ser901" @{thm Ser51.ser901};
    check "Ser51_Close.rt51_hqc1_closed" @{thm Ser51_Close.rt51_hqc1_closed};
    check "Ser51_Close.rt51_hqc3_closed" @{thm Ser51_Close.rt51_hqc3_closed};
    check "Ser51_Close.rt51_hqc5_closed" @{thm Ser51_Close.rt51_hqc5_closed};
    check "Ser51_Close.rt51_enc_hqc1" @{thm Ser51_Close.rt51_enc_hqc1};
    check "Ser51_Close.rt51_enc_hqc3" @{thm Ser51_Close.rt51_enc_hqc3};
    check "Ser51_Close.rt51_enc_hqc5" @{thm Ser51_Close.rt51_enc_hqc5};
    check "Inst51_Close.rt51_inst_hqc1" @{thm Inst51_Close.rt51_inst_hqc1};
    check "Inst51_Close.rt51_inst_hqc3" @{thm Inst51_Close.rt51_inst_hqc3};
    check "Inst51_Close.rt51_inst_hqc5" @{thm Inst51_Close.rt51_inst_hqc5}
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
