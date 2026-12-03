theory RM_Gate
  imports RM_Bridge RM51_Bridge RM51_Dist
begin

text \<open>Build-time gate: the RM decoder theorems depend on no oracle and no proof hole. In particular
  no \<open>by eval\<close> (code generator) and no skipped proof anywhere in their dependency cone.\<close>

ML \<open>
  let
    fun check nm th =
      (if Thm_Deps.has_skip_proof [th] then error ("ORACLE GATE: " ^ nm ^ " depends on a proof hole") else ();
       case Thm_Deps.all_oracles [th] of
         [] => writeln ("ORACLE GATE: " ^ nm ^ " has no oracles")
       | os => error ("ORACLE GATE: " ^ nm ^ " depends on [" ^
                      commas (map (fn ((n, _), _) => n) os) ^ "]"))
  in
    check "RM_Bridge.rm_decode_correct" @{thm RM_Bridge.rm_decode_correct};
    check "RM51_Bridge.rm_decode51_correct" @{thm RM51_Bridge.rm_decode51_correct};
    check "RM51_Dist.rmdist_brev" @{thm RM51_Dist.rmdist_brev};
    check "RM51_Dist.rm_decode51_correct_dist" @{thm RM51_Dist.rm_decode51_correct_dist};
    check "RM_Bridge.rm_decode_block_correct" @{thm RM_Bridge.rm_decode_block_correct};
    check "RM_Bridge.rm_decode_bdd" @{thm RM_Bridge.rm_decode_bdd};
    check "RM_Core.T_unique_peak(1)" @{thm RM_Core.T_unique_peak(1)};
    check "RM_Core.T_unique_peak(2)" @{thm RM_Core.T_unique_peak(2)}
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
