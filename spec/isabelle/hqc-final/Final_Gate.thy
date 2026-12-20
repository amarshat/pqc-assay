theory Final_Gate
  imports Goal51_Close Inst51_Close Inst51_Nonvac Samp51 PKE51 Ser51 Ser51_Close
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
    check "Inst51_Close.rt51_inst_hqc5" @{thm Inst51_Close.rt51_inst_hqc5};
    check "Goal51_Close.rt51_goal_hqc1" @{thm Goal51_Close.rt51_goal_hqc1};
    check "Goal51_Close.rt51_goal_hqc3" @{thm Goal51_Close.rt51_goal_hqc3};
    check "Goal51_Close.rt51_goal_hqc5" @{thm Goal51_Close.rt51_goal_hqc5};
    check "Inst51_Nonvac.rt51_inst_zero_hqc1" @{thm Inst51_Nonvac.rt51_inst_zero_hqc1};
    check "Inst51_Nonvac.rt51_inst_zero_hqc3" @{thm Inst51_Nonvac.rt51_inst_zero_hqc3};
    check "Inst51_Nonvac.rt51_inst_zero_hqc5" @{thm Inst51_Nonvac.rt51_inst_zero_hqc5};
    check "Samp51.rt51_samp_hqc1" @{thm Samp51.rt51_samp_hqc1};
    check "Samp51.rt51_samp_hqc3" @{thm Samp51.rt51_samp_hqc3};
    check "Samp51.rt51_samp_hqc5" @{thm Samp51.rt51_samp_hqc5}
  end
\<close>


text \<open>Axiom gate. The oracle check above does not see axioms. Every axiom of this theory's context
  that is not already an axiom of HOL's \<open>Main\<close> must be a definition (registered in the
  theory's specification table) or a type-declaration axiom, recognised by its statement: a typedef axiom
  (type_definition Rep Abs A) or a class or arity axiom. Names are not trusted. Any
  other axiom fails the build. In particular the Cryptol support session ships a theory
  \<open>Unsupported\<close> whose axiom \<open>unsupported: \<And>P. PROP P\<close> proves anything; it must not be in
  this context, and the check below fails the build if it is.\<close>

ML \<open>
  let
    val thy = @{theory};
    val main_axs = map #1 (Theory.all_axioms_of (Thy_Info.get_theory "Main"));
    val extra = subtract (op =) main_axs (map #1 (Theory.all_axioms_of thy));
    val defs = Defs.all_specifications_of (Theory.defs_of thy) |> maps (fn (_, specs) => map_filter #def specs);
    val axtab = Theory.all_axioms_of thy;
    fun prop_of n = the (AList.lookup (op =) axtab n);
    (* Accept an axiom that is not a definition only by its statement, not its name: an arity or
       class axiom (conclusion and every premise a sort constraint OFCLASS), a class relation, or a
       typedef axiom (conclusion type_definition Rep Abs A; premises sort constraints and the
       nonemptiness statement EX x. x : A). The typedecl,
       typedef, record and datatype packages generate only these. A hand-written axiom stated in one
       of these shapes would still pass; no theory under spec/isabelle/hqc* uses axiomatization (checked by grep 2026-12-13). *)
    fun is_cls t = can Logic.dest_of_class t;
    fun nonempty (Const (@{const_name Trueprop}, _) $ (Const (@{const_name Ex}, _) $ _)) = true
      | nonempty _ = false;
    fun generated n =
      let
        val t = prop_of n;
        val prems = Logic.strip_imp_prems t;
        val c = Logic.strip_imp_concl t;
      in
        (is_cls c andalso forall is_cls prems) orelse
        (can Logic.dest_classrel t) orelse
        (case c of
          Const (@{const_name Trueprop}, _) $ (Const (@{const_name type_definition}, _) $ _ $ _ $ _) =>
            forall (fn p => is_cls p orelse nonempty p) prems
        | _ => false)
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


text \<open>Join gate. Join (a) of the paper composes the SAW result (the C's output is
  \<open>rtGoal51_<p> msg x y h r1 r2 e\<close> at the sampler terms) with \<open>Goal51_Close.rt51_goal_hqc<p>\<close>. This
  checks, on the theorem's term and not its text, that the composition means what it says: the
  conclusion is \<open>c msg x y h r1 r2 e = msg\<close> where \<open>c\<close> is the constant \<open>Goal51.rtGoal51_<p>\<close> of the
  lifted theory (not a local redefinition) and the seven arguments are distinct schematic variables
  (universally quantified); and the premises are exactly those of \<open>Inst51_Close.rt51_inst_hqc<p>\<close>,
  up to alpha-conversion. For the nonvacuity theorem \<open>Inst51_Nonvac.rt51_inst_zero_hqc<p>\<close> it checks
  that its statement is the conclusion of \<open>rt51_inst_hqc<p>\<close> with the six vectors 0 and that its
  proof uses \<open>rt51_inst_hqc<p>\<close>, so it discharges those premises at 0.\<close>

ML \<open>
  let
    fun fail msg = error ("JOIN GATE: " ^ msg);
    fun join p goal inst nonvac =
      let
        val cname = "Goal51.rtGoal51_" ^ p;
        val gp = Thm.prop_of goal and ip = Thm.prop_of inst;
        val gprems = Logic.strip_imp_prems gp and iprems = Logic.strip_imp_prems ip;
        val concl = HOLogic.dest_Trueprop (Logic.strip_imp_concl gp)
          handle TERM _ => fail ("rt51_goal_hqc" ^ p ^ ": conclusion is not a HOL proposition");
        val (lhs, rhs) = HOLogic.dest_eq concl
          handle TERM _ => fail ("rt51_goal_hqc" ^ p ^ ": conclusion is not an equation");
        val (head, args) = strip_comb lhs;
        val _ = (case head of
                   Const (c, _) => if c = cname then ()
                     else fail ("rt51_goal_hqc" ^ p ^ ": conclusion is about " ^ c ^ ", not " ^ cname)
                 | _ => fail ("rt51_goal_hqc" ^ p ^ ": conclusion head is not a constant"));
        val _ = if length args = 7 andalso forall is_Var args andalso
                   length (distinct (op aconv) args) = 7 then ()
                else fail ("rt51_goal_hqc" ^ p ^ ": the seven arguments are not distinct universally quantified variables");
        val _ = if rhs aconv hd args then ()
                else fail ("rt51_goal_hqc" ^ p ^ ": right-hand side is not the message argument");
        val _ = if length gprems = length iprems andalso forall (op aconv) (gprems ~~ iprems) then ()
                else fail ("rt51_goal_hqc" ^ p ^ ": premises differ from those of rt51_inst_hqc" ^ p);
        (* nonvacuity: the zero theorem is rt51_inst_hqc<p>'s conclusion with the six vectors 0 (msg
           still quantified), and its proof uses rt51_inst_hqc<p>, whose premises it must discharge *)
        val iconcl = Logic.strip_imp_concl ip;
        val nvp = Thm.prop_of nonvac;
        val (tyenv, tenv) = Pattern.match @{theory} (iconcl, nvp) (Vartab.empty, Vartab.empty)
          handle Pattern.MATCH => fail ("rt51_inst_zero_hqc" ^ p ^ ": statement is not an instance of the conclusion of rt51_inst_hqc" ^ p);
        val inst_vals = Vartab.dest tenv |> map (fn (_, (_, t)) => t);
        val zeros = filter (fn t => case t of Const (@{const_name zero_class.zero}, _) => true | _ => false) inst_vals;
        val _ = if length zeros = 6 andalso forall (fn t => is_Var t orelse member (op aconv) zeros t) inst_vals then ()
                else fail ("rt51_inst_zero_hqc" ^ p ^ ": not the conclusion with exactly the six vectors 0");
        val deps = Thm_Deps.thm_deps @{theory} [nonvac] |> map (fn (_, (n, _)) => n);
        val _ = if member (op =) deps ("Inst51_Close.rt51_inst_hqc" ^ p) then ()
                else fail ("rt51_inst_zero_hqc" ^ p ^ ": proof does not use rt51_inst_hqc" ^ p);
      in
        writeln ("JOIN GATE: rt51_goal_hqc" ^ p ^ " concludes " ^ cname ^
                 " applied to 7 quantified variables = message, under exactly the " ^
                 string_of_int (length iprems) ^ " premises of rt51_inst_hqc" ^ p ^
                 "; rt51_inst_zero_hqc" ^ p ^ " discharges them at 0")
      end;
  in
    join "1" @{thm Goal51_Close.rt51_goal_hqc1} @{thm Inst51_Close.rt51_inst_hqc1} @{thm Inst51_Nonvac.rt51_inst_zero_hqc1};
    join "3" @{thm Goal51_Close.rt51_goal_hqc3} @{thm Inst51_Close.rt51_inst_hqc3} @{thm Inst51_Nonvac.rt51_inst_zero_hqc3};
    join "5" @{thm Goal51_Close.rt51_goal_hqc5} @{thm Inst51_Close.rt51_inst_hqc5} @{thm Inst51_Nonvac.rt51_inst_zero_hqc5}
  end
\<close>

end
