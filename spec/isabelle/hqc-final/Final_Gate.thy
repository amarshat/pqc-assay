theory Final_Gate
  imports Noise51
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
    check "Noise51.decode51_poly" @{thm Noise51.decode51_poly};
    check "Noise51.decrypt51_hqc1" @{thm Noise51.decrypt51_hqc1};
    check "Noise51.decrypt51_hqc3" @{thm Noise51.decrypt51_hqc3};
    check "Noise51.decrypt51_hqc5" @{thm Noise51.decrypt51_hqc5}
  end
\<close>

end
