theory BM_List
  imports GF_Bridge BM_Word HQC_RM.RM_Bridge
begin

text \<open>Word-level restatement of the lifted v5.1.0 Berlekamp-Massey iteration (RSDec51.bmIter): every
  16-bit operation kept as it is, sequences read as lists of words.\<close>

lemma log2_mono_step: "log2_nat x \<le> log2_nat (Suc x)"
  by (rule log2_suc_cases[of x]) simp_all

lemma log2_small: "t \<le> 32 \<Longrightarrow> log2_nat (Suc t) \<le> 6"
proof -
  assume t: "t \<le> 32"
  have m: "log2_nat (Suc t) \<le> log2_nat 33"
    apply (rule lift_Suc_mono_le[where f = log2_nat])
     apply (rule log2_mono_step)
    using t by simp
  then show ?thesis by simp
qed

lemma width2t: "0 < t \<Longrightarrow> t \<le> 32 \<Longrightarrow> log2_nat (Suc (2 * t)) \<le> 16"
  using log2_small[of t] by simp

lemma log2_le15: "t \<le> 32 \<Longrightarrow> log2_nat (Suc t) \<le> 15"
  using log2_small[of t] by simp

lemma shr15_word: "right_shift (w :: 'a::len word) (15 :: int) = drop_bit 15 w"
  by (simp add: right_shift_def right_shift_nat_word_def shiftr_def)

lemma from_nat_word: "(from_nat n :: 'a::len word) = word_of_nat n"
  by (simp add: from_nat_def)

lemma unat_pred16: "1 \<le> k \<Longrightarrow> k < 65536 \<Longrightarrow> unat (word_of_nat k - 1 :: 16 word) = k - 1"
  by (simp add: unat_sub_if' unat_of_nat word_le_nat_alt of_nat_diff[symmetric] take_bit_nat_eq_self)

lemma foldl_hom_map:
  assumes "\<And>a b. h (f a b) = g (h a) (h b)"
  shows "h (foldl f z (map F ys)) = foldl g (h z) (map (h \<circ> F) ys)"
  using assms by (induction ys arbitrary: z) auto

lemma nth_list_app0:
  "k < Suc (length L) \<Longrightarrow> seq_to_word (nth_list (L @ [word_to_seq 0]) k) = (map seq_to_word L @ [0]) ! k"
  by (simp add: nth_append word_seq_convs)

lemma nth_app0':
  "k < Suc (length L) \<Longrightarrow> seq_to_word ((L @ [word_to_seq 0]) ! k) = (map seq_to_word L @ [0]) ! k"
  by (simp add: nth_append word_seq_convs)

lemma unat_of_nat16: "k < 65536 \<Longrightarrow> unat (word_of_nat k :: 16 word) = k"
  by (simp add: unat_of_nat)

lemma idx_nth:
  "x < Suc n \<Longrightarrow> (map from_nat [0..<n] @ [word_to_seq (word_of_nat n)]) ! x = (from_nat x :: ('a::len, bool) seq)"
  by (cases "x = n") (simp_all add: nth_append from_nat_seq_conv from_nat_word)

lemma len_ge1: "1 \<le> LENGTH('a::len)" "Suc 0 \<le> LENGTH('a::len)"
  using len_gt_0[where 'a='a] by linarith+

context includes cryptol_syntax begin

lemma bm_scalars:
  fixes sg sm xx dS dSm dSr r dr dm mu syn
  assumes T: "LEN('t) \<le> 32"
  defines "R \<equiv> bmIter`{'t::len} syn (sg, sm, xx, dS, dSm, dSr, r, dr, dm) mu"
  defines "p \<equiv> pmask (seq_to_word dm) (seq_to_word dS) (seq_to_word mu) (seq_to_word r) (seq_to_word dSr)"
  shows "seq_to_word (fst (snd (snd (snd R)))) = sel p (seq_to_word mu - seq_to_word r + seq_to_word dSr) (seq_to_word dS)"
    and "seq_to_word (fst (snd (snd (snd (snd R))))) = seq_to_word dS"
    and "seq_to_word (fst (snd (snd (snd (snd (snd R)))))) = sel p (seq_to_word dS) (seq_to_word dSr)"
    and "seq_to_word (fst (snd (snd (snd (snd (snd (snd R))))))) = sel p (seq_to_word mu) (seq_to_word r)"
    and "seq_to_word (fst (snd (snd (snd (snd (snd (snd (snd R)))))))) = sel p (seq_to_word dm) (seq_to_word dr)"
    and "fst (snd R) = sg"
  using T unfolding R_def p_def bmIter_def
  by (simp_all add: Let_def width2t log2_le15 len_ge1 shr15_word pmask_def sel_def word_seq_convs seq_to_word)

lemma bm_sig:
  fixes sg sm xx dS dSm dSr r dr dm mu syn
  assumes T: "LEN('t) \<le> 32"
  defines "R \<equiv> bmIter`{'t::len} syn (sg, sm, xx, dS, dSm, dSr, r, dr, dm) mu"
  shows "map seq_to_word (seq_to_list (fst R))
       = sigW LEN('t) (seq_to_word mu) (gmw (seq_to_word dm) (ginvw (seq_to_word dr)))
              (map seq_to_word (seq_to_list sg)) (map seq_to_word (seq_to_list xx))"
  using T unfolding R_def bmIter_def
  apply (simp add: Let_def width2t log2_le15 len_ge1 shr15_word seq_to_list sigW_def del: upt_Suc)
  apply (rule nth_equalityI)
   apply (simp del: upt_Suc)
  apply (simp add: nth_zip word_seq_convs seq_to_word gm_word ginv_word gmw_def ginvw_def from_nat_word del: upt_Suc)
  done

lemma bm_x:
  fixes sg sm xx dS dSm dSr r dr dm mu syn
  assumes T: "LEN('t) \<le> 32"
  defines "R \<equiv> bmIter`{'t::len} syn (sg, sm, xx, dS, dSm, dSr, r, dr, dm) mu"
  shows "map seq_to_word (seq_to_list (fst (snd (snd R))))
       = xW LEN('t) (pmask (seq_to_word dm) (seq_to_word dS) (seq_to_word mu) (seq_to_word r) (seq_to_word dSr))
              (map seq_to_word (seq_to_list sg)) (map seq_to_word (seq_to_list xx))"
  using T unfolding R_def bmIter_def
  apply (simp add: Let_def width2t log2_le15 len_ge1 shr15_word word_seq_convs seq_to_word del: upt_Suc)
  apply (simp add: seq_to_list xW_def pmask_def len_ge1 del: upt_Suc)
  apply (clarsimp simp: word_seq_convs seq_to_word from_nat_word shr15_word)
  apply (subgoal_tac "unat (word_of_nat x - 1 :: 16 word) = x - 1")
   apply (simp add: word_seq_convs seq_to_word shr15_word)
  apply (rule unat_pred16; simp)
  done

lemma bm_dm:
  fixes sg sm xx dS dSm dSr r dr dm mu syn
  assumes T: "LEN('t) \<le> 32"
  defines "R \<equiv> bmIter`{'t::len} syn (sg, sm, xx, dS, dSm, dSr, r, dr, dm) mu"
  shows "seq_to_word (snd (snd (snd (snd (snd (snd (snd (snd R))))))))
       = dmW LEN('t) (map seq_to_word (seq_to_list syn)) (seq_to_word mu)
              (map seq_to_word (seq_to_list (fst R))) (seq_to_word dm)"
  using T unfolding R_def bmIter_def
  apply (simp add: Let_def width2t log2_le15 len_ge1 shr15_word word_seq_convs seq_to_word del: upt_Suc)
  apply (simp add: seq_to_list dmW_def len_ge1 del: upt_Suc)
  apply (rule impI)
  apply (subst foldl_hom_map[where g = "Bit_Operations.xor"])
   apply (simp add: word_seq_convs)
  apply (subgoal_tac "unat (seq_to_word mu + 1) < Suc (length (seq_to_list syn))")
   prefer 2 apply (simp add: word_less_nat_alt unat_of_nat16)
  apply (subst nth_list_app0, assumption)
  apply (rule arg_cong[where f = "foldl _ _"])
  apply (rule map_cong[OF refl])
  apply (clarsimp simp: word_seq_convs seq_to_word from_nat_word gm_word ginv_word gmw_def ginvw_def unat_of_nat16)
  apply (subgoal_tac "x < 65536 \<and> unat (seq_to_word mu + 1 - word_of_nat x) < Suc (length (seq_to_list syn))")
   apply (simp add: unat_of_nat16 seq_to_list.nth_seq seq_to_list.append_seq nth_list_app0 nth_append
                    word_seq_convs seq_to_word from_nat_word gm_word ginv_word del: upt_Suc)
   apply (subgoal_tac "x < Suc LENGTH('t)")
    apply (simp add: seq_to_list len_ge1 nth_list_nth nth_zip idx_nth word_seq_convs seq_to_word
                     from_nat_word gm_word ginv_word del: upt_Suc)
   apply linarith
  apply (rule conjI, linarith)
  apply (simp add: unat_sub)
  done

definition stW :: "('n::len, (16, bool) seq) seq \<times> ('n, (16, bool) seq) seq \<times> ('n, (16, bool) seq) seq
    \<times> (16, bool) seq \<times> (16, bool) seq \<times> (16, bool) seq \<times> (16, bool) seq \<times> (16, bool) seq \<times> (16, bool) seq \<Rightarrow> wst" where
  "stW st = (case st of (a, b, c, d, e, f, g, h, i) \<Rightarrow>
     (map seq_to_word (seq_to_list a), map seq_to_word (seq_to_list b), map seq_to_word (seq_to_list c),
      seq_to_word d, seq_to_word e, seq_to_word f, seq_to_word g, seq_to_word h, seq_to_word i))"

lemma bmIter_W:
  assumes T: "LEN('t) \<le> 32"
  shows "stW (bmIter`{'t::len} syn st mu)
       = bmStepW LEN('t) (map seq_to_word (seq_to_list syn)) (stW st) (seq_to_word mu)"
proof -
  obtain sg sm xx dS dSm dSr r dr dm where st: "st = (sg, sm, xx, dS, dSm, dSr, r, dr, dm)"
    by (cases st) auto
  define R where "R = bmIter`{'t::len} syn (sg, sm, xx, dS, dSm, dSr, r, dr, dm) mu"
  have e: "R = (fst R, fst (snd R), fst (snd (snd R)), fst (snd (snd (snd R))), fst (snd (snd (snd (snd R)))),
               fst (snd (snd (snd (snd (snd R))))), fst (snd (snd (snd (snd (snd (snd R)))))),
               fst (snd (snd (snd (snd (snd (snd (snd R))))))), snd (snd (snd (snd (snd (snd (snd (snd R))))))))"
    by simp
  note sc = bm_scalars[OF T, of syn sg sm xx dS dSm dSr r dr dm mu, folded R_def]
  note sg' = bm_sig[OF T, of syn sg sm xx dS dSm dSr r dr dm mu, folded R_def]
  note x' = bm_x[OF T, of syn sg sm xx dS dSm dSr r dr dm mu, folded R_def]
  note dm' = bm_dm[OF T, of syn sg sm xx dS dSm dSr r dr dm mu, folded R_def]
  show ?thesis
    unfolding st R_def[symmetric]
    apply (subst e)
    unfolding stW_def bmStepW_def Let_def prod.case sc sg' x' dm'
    by (simp add: sg' pmask_def)
qed

lemma fold_W:
  assumes T: "LEN('t) \<le> 32"
  shows "stW (foldl (bmIter`{'t::len} syn) st (map from_nat ks))
       = foldl (\<lambda>w k. bmStepW LEN('t) (map seq_to_word (seq_to_list syn)) w (word_of_nat k)) (stW st) ks"
  by (induction ks arbitrary: st) (simp_all add: bmIter_W[OF T] seq_to_word)

lemma case9_fst: "(case Y of (x, uu, uua, uub, uuc, uud, uue, uuf, uug) \<Rightarrow> x) = fst Y"
  by (cases Y) simp

lemma fst_stW: "map seq_to_word (seq_to_list (fst Y)) = fst (stW Y)"
  by (simp add: stW_def split: prod.split)

lemma bm_W:
  assumes T: "LEN('t) \<le> 32"
  shows "map seq_to_word (seq_to_list (bm`{'t::len} syn 0))
       = fst (runW LEN('t) (map seq_to_word (seq_to_list syn)) (2 * LEN('t)))"
  using T unfolding bm_def
  apply (simp add: Let_def width2t log2_le15 len_ge1 seq_to_list)
  apply (simp only: case9_fst fst_stW fold_W[OF T] runW_def)
  apply (simp add: stW_def st0W_def seq_to_list word_seq_convs seq_to_word)
  done

end
end
