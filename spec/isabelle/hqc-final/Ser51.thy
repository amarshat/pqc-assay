theory Ser51
  imports HQC_RS51.Dec51M
begin

text \<open>The byte lemma used by the round-trip theorems (hypothesis ser of PKE51.rt51_hqc<p>):
  serS51 writes the words of s as little-endian bytes, keeps the first nb bytes, pads with zero bytes
  and reads the words back. When the bits of the last word at and above position r are zero
  (hiZero51), the dropped bytes are zero and serS51 s = s. SAW proves the same statement on the
  Cryptol term (roundtrip51_<p>.saw); here it is proved on the lifted definitions, so the theorems
  above no longer need it as a hypothesis (Ser51_Close).\<close>

lemma concat_group: "\<And>xs. length xs = p * e \<Longrightarrow> concat (group_list p e xs) = xs"
  by (induct p) (simp_all add: algebra_simps)

lemma group_concat: "\<And>p. length xss = p \<Longrightarrow> (\<forall>x\<in>set xss. length x = e) \<Longrightarrow> group_list p e (concat xss) = xss"
proof (induct xss)
  case Nil then show ?case by simp
next
  case (Cons x xss) then show ?case by (cases p) simp_all
qed

lemma length_concat_const: "(\<forall>x\<in>set xss. length x = e) \<Longrightarrow> length (concat xss) = length xss * e"
  by (induct xss) simp_all

context includes cryptol_syntax begin

lemma word_rt: "coerce_seq_len (join'`{8,8,bool} (rev_seq (list_to_seq (rev (map (list_to_seq :: bool list \<Rightarrow> [8]) (group_list 8 8 (seq_to_list (w :: [64]))))) :: [8][8]))) = w"
proof -
  define G where "G = group_list 8 8 (seq_to_list w)"
  have lw: "length (seq_to_list w) = 8 * 8" by simp
  have lG: "length G = 8" unfolding G_def by simp
  have eG: "\<forall>x\<in>set G. length x = 8" unfolding G_def using group_list_grouped[OF lw] by simp
  have m: "map seq_to_list (map (list_to_seq :: bool list \<Rightarrow> [8]) G) = G"
    using eG by (simp add: list_to_seq.rep_eq map_idI)
  have "seq_to_list (coerce_seq_len (join'`{8,8,bool} (rev_seq (list_to_seq (rev (map (list_to_seq :: bool list \<Rightarrow> [8]) G)) :: [8][8]))) :: [64])
      = seq_to_list w"
    using lG m by (simp add: seq_to_list list_to_seq.rep_eq G_def concat_group)
  then show ?thesis unfolding G_def
    by (metis seq_preserved seq_preserved2[where 'm=64, simplified])
qed

theorem ser277:
  assumes h: "hiZero51`{277,5} Zs"
  shows "serS51`{277,2209} Zs = Zs"
proof -
  define ws where "ws = seq_to_list Zs"
  define bt where "bt = (\<lambda>w::[64]. rev (map (list_to_seq :: bool list \<Rightarrow> [8]) (group_list 8 8 (seq_to_list w))))"
  define B where "B = map bt ws"
  have bt_eq: "\<And>w. seq_to_list (rev_seq (groupBy`{8,8,bool} (coerce_seq_len (w::[64]) :: [8*8]))) = bt w"
    by (simp add: seq_to_list bt_def)
  have lws: "length ws = 277" by (simp add: ws_def)
  have lbt: "\<And>w. length (bt w) = 8" by (simp add: bt_def)
  have eB: "\<forall>x\<in>set B. length x = 8" using lbt by (simp add: B_def)
  have lB: "length B = 277" by (simp add: B_def lws)
  have h1: "ws ! 276 >> number`{5,int} = 0"
    using h unfolding hiZero51_def ws_def by (simp add: seq_to_list)
  then have h0: "seq_to_list (ws ! 276 >> number`{5,int}) = seq_to_list (0 :: [64])" by simp
  then have "shiftr_list False (seq_to_list (ws ! 276)) 5 = replicate 64 False"
    by (simp add: seq_to_list shift_list_defs cryptol_prim_defs number_def)
  then have hz: "take 59 (seq_to_list (ws ! 276)) = replicate 59 False" by (simp add: shiftr_list_def)
  define l where "l = seq_to_list (ws ! 276)"
  have ll: "length l = 8 * 8" by (simp add: l_def)
  have z8: "(list_to_seq (replicate 8 False) :: [8]) = 0"
    by (simp add: seq_to_list_inject[symmetric] list_to_seq.rep_eq seq_to_list)
  have gz: "\<And>i. i < 7 \<Longrightarrow> group_list 8 8 l ! i = replicate 8 False"
  proof -
    fix i :: nat assume i: "i < 7"
    have "group_list 8 8 l ! i = take 8 (drop (i * 8) l)" using group_list_part[OF ll] i by simp
    also have "\<dots> = take 8 (drop (i * 8) (take 59 l))" using i by (simp add: take_drop)
    also have "\<dots> = take 8 (drop (i * 8) (replicate 59 False))" using hz unfolding l_def by (simp only:)
    also have "\<dots> = replicate (min 8 (59 - i * 8)) False" by (simp only: drop_replicate take_replicate)
    also have "min 8 (59 - i * 8) = (8 :: nat)" using i by simp
    finally show "group_list 8 8 l ! i = replicate 8 False" .
  qed
  have last_bt: "bt (ws ! 276) = take 1 (bt (ws ! 276)) @ replicate 7 (0 :: [8])"
  proof (rule nth_equalityI)
    show "length (bt (ws ! 276)) = length (take 1 (bt (ws ! 276)) @ replicate 7 (0 :: [8]))" by (simp add: lbt)
    fix i assume i: "i < length (bt (ws ! 276))"
    then have i8: "i < 8" by (simp add: lbt)
    show "bt (ws ! 276) ! i = (take 1 (bt (ws ! 276)) @ replicate 7 (0 :: [8])) ! i"
    proof (cases "i < 1")
      case True then show ?thesis using lbt[of "ws ! 276"] by (simp add: nth_append)
    next
      case False
      have "bt (ws ! 276) ! i = list_to_seq (group_list 8 8 l ! (7 - i))"
        using i8 unfolding bt_def l_def by (simp add: rev_nth)
      also have "\<dots> = 0" using gz[of "7 - i"] False i8 z8 by simp
      finally have a: "bt (ws ! 276) ! i = 0" .
      have lt: "length (take 1 (bt (ws ! 276))) = 1" using lbt[of "ws ! 276"] by simp
      have "(take 1 (bt (ws ! 276)) @ replicate 7 (0 :: [8])) ! i = replicate 7 (0 :: [8]) ! (i - 1)"
        using False lt by (simp only: nth_append) simp
      also have "\<dots> = 0" using False i8 by (simp only: nth_replicate)
      finally show ?thesis using a by simp
    qed
  qed
  have pad: "take 2209 (concat B) @ replicate 7 (0 :: [8]) = concat B"
  proof -
    have d: "drop 277 B = []" using lB by simp
    have sp: "B = take 276 B @ [B ! 276]"
      using id_take_nth_drop[of 276 B] lB d by simp
    have eT: "\<forall>x\<in>set (take 276 B). length x = 8" using eB by (meson in_set_takeD)
    have la: "length (concat (take 276 B)) = 2208"
      by (simp only: length_concat_const[OF eT] length_take lB)
    have bl: "B ! 276 = take 1 (bt (ws ! 276)) @ replicate 7 (0 :: [8])"
      using last_bt lws by (simp add: B_def)
    have lt: "length (take 1 (bt (ws ! 276))) = 1" using lbt[of "ws ! 276"] by simp
    have c: "concat B = concat (take 276 B) @ B ! 276" by (subst sp) simp
    have "take 2209 (concat B) = concat (take 276 B) @ take 1 (bt (ws ! 276))"
      unfolding c bl using la lt by simp
    then show ?thesis using c bl by simp
  qed
  have grp: "group_list 277 8 (concat B) = B" by (rule group_concat[OF lB eB])
  have m1: "map (seq_to_list \<circ> (\<lambda>w. rev_seq (groupBy`{8,8,bool} (coerce_seq_len (w::[64]) :: [8*8])))) ws = B"
    unfolding B_def by (simp add: bt_eq)
  have m2: "map ((\<lambda>x. coerce_seq_len (join'`{8,8,bool} (rev_seq x)) :: [64]) \<circ> (list_to_seq :: (8,bool) seq list \<Rightarrow> (8,(8,bool) seq) seq)) B = ws"
    unfolding B_def bt_def by (simp add: word_rt map_idI)
  show ?thesis unfolding serS51_def
    apply (simp add: seq_to_list_inject[symmetric] seq_to_list)
    using m1 m2 pad grp unfolding ws_def by simp
qed

theorem ser561:
  assumes h: "hiZero51`{561,11} Zs"
  shows "serS51`{561,4482} Zs = Zs"
proof -
  define ws where "ws = seq_to_list Zs"
  define bt where "bt = (\<lambda>w::[64]. rev (map (list_to_seq :: bool list \<Rightarrow> [8]) (group_list 8 8 (seq_to_list w))))"
  define B where "B = map bt ws"
  have bt_eq: "\<And>w. seq_to_list (rev_seq (groupBy`{8,8,bool} (coerce_seq_len (w::[64]) :: [8*8]))) = bt w"
    by (simp add: seq_to_list bt_def)
  have lws: "length ws = 561" by (simp add: ws_def)
  have lbt: "\<And>w. length (bt w) = 8" by (simp add: bt_def)
  have eB: "\<forall>x\<in>set B. length x = 8" using lbt by (simp add: B_def)
  have lB: "length B = 561" by (simp add: B_def lws)
  have h1: "ws ! 560 >> number`{11,int} = 0"
    using h unfolding hiZero51_def ws_def by (simp add: seq_to_list)
  then have h0: "seq_to_list (ws ! 560 >> number`{11,int}) = seq_to_list (0 :: [64])" by simp
  then have "shiftr_list False (seq_to_list (ws ! 560)) 11 = replicate 64 False"
    by (simp add: seq_to_list shift_list_defs cryptol_prim_defs number_def)
  then have hz: "take 53 (seq_to_list (ws ! 560)) = replicate 53 False" by (simp add: shiftr_list_def)
  define l where "l = seq_to_list (ws ! 560)"
  have ll: "length l = 8 * 8" by (simp add: l_def)
  have z8: "(list_to_seq (replicate 8 False) :: [8]) = 0"
    by (simp add: seq_to_list_inject[symmetric] list_to_seq.rep_eq seq_to_list)
  have gz: "\<And>i. i < 6 \<Longrightarrow> group_list 8 8 l ! i = replicate 8 False"
  proof -
    fix i :: nat assume i: "i < 6"
    have "group_list 8 8 l ! i = take 8 (drop (i * 8) l)" using group_list_part[OF ll] i by simp
    also have "\<dots> = take 8 (drop (i * 8) (take 53 l))" using i by (simp add: take_drop)
    also have "\<dots> = take 8 (drop (i * 8) (replicate 53 False))" using hz unfolding l_def by (simp only:)
    also have "\<dots> = replicate (min 8 (53 - i * 8)) False" by (simp only: drop_replicate take_replicate)
    also have "min 8 (53 - i * 8) = (8 :: nat)" using i by simp
    finally show "group_list 8 8 l ! i = replicate 8 False" .
  qed
  have last_bt: "bt (ws ! 560) = take 2 (bt (ws ! 560)) @ replicate 6 (0 :: [8])"
  proof (rule nth_equalityI)
    show "length (bt (ws ! 560)) = length (take 2 (bt (ws ! 560)) @ replicate 6 (0 :: [8]))" by (simp add: lbt)
    fix i assume i: "i < length (bt (ws ! 560))"
    then have i8: "i < 8" by (simp add: lbt)
    show "bt (ws ! 560) ! i = (take 2 (bt (ws ! 560)) @ replicate 6 (0 :: [8])) ! i"
    proof (cases "i < 2")
      case True then show ?thesis using lbt[of "ws ! 560"] by (simp add: nth_append)
    next
      case False
      have "bt (ws ! 560) ! i = list_to_seq (group_list 8 8 l ! (7 - i))"
        using i8 unfolding bt_def l_def by (simp add: rev_nth)
      also have "\<dots> = 0" using gz[of "7 - i"] False i8 z8 by simp
      finally have a: "bt (ws ! 560) ! i = 0" .
      have lt: "length (take 2 (bt (ws ! 560))) = 2" using lbt[of "ws ! 560"] by simp
      have "(take 2 (bt (ws ! 560)) @ replicate 6 (0 :: [8])) ! i = replicate 6 (0 :: [8]) ! (i - 2)"
        using False lt by (simp only: nth_append) simp
      also have "\<dots> = 0" using False i8 by (simp only: nth_replicate)
      finally show ?thesis using a by simp
    qed
  qed
  have pad: "take 4482 (concat B) @ replicate 6 (0 :: [8]) = concat B"
  proof -
    have d: "drop 561 B = []" using lB by simp
    have sp: "B = take 560 B @ [B ! 560]"
      using id_take_nth_drop[of 560 B] lB d by simp
    have eT: "\<forall>x\<in>set (take 560 B). length x = 8" using eB by (meson in_set_takeD)
    have la: "length (concat (take 560 B)) = 4480"
      by (simp only: length_concat_const[OF eT] length_take lB)
    have bl: "B ! 560 = take 2 (bt (ws ! 560)) @ replicate 6 (0 :: [8])"
      using last_bt lws by (simp add: B_def)
    have lt: "length (take 2 (bt (ws ! 560))) = 2" using lbt[of "ws ! 560"] by simp
    have c: "concat B = concat (take 560 B) @ B ! 560" by (subst sp) simp
    have "take 4482 (concat B) = concat (take 560 B) @ take 2 (bt (ws ! 560))"
      unfolding c bl using la lt by simp
    then show ?thesis using c bl by simp
  qed
  have grp: "group_list 561 8 (concat B) = B" by (rule group_concat[OF lB eB])
  have m1: "map (seq_to_list \<circ> (\<lambda>w. rev_seq (groupBy`{8,8,bool} (coerce_seq_len (w::[64]) :: [8*8])))) ws = B"
    unfolding B_def by (simp add: bt_eq)
  have m2: "map ((\<lambda>x. coerce_seq_len (join'`{8,8,bool} (rev_seq x)) :: [64]) \<circ> (list_to_seq :: (8,bool) seq list \<Rightarrow> (8,(8,bool) seq) seq)) B = ws"
    unfolding B_def bt_def by (simp add: word_rt map_idI)
  show ?thesis unfolding serS51_def
    apply (simp add: seq_to_list_inject[symmetric] seq_to_list)
    using m1 m2 pad grp unfolding ws_def by simp
qed

theorem ser901:
  assumes h: "hiZero51`{901,37} Zs"
  shows "serS51`{901,7205} Zs = Zs"
proof -
  define ws where "ws = seq_to_list Zs"
  define bt where "bt = (\<lambda>w::[64]. rev (map (list_to_seq :: bool list \<Rightarrow> [8]) (group_list 8 8 (seq_to_list w))))"
  define B where "B = map bt ws"
  have bt_eq: "\<And>w. seq_to_list (rev_seq (groupBy`{8,8,bool} (coerce_seq_len (w::[64]) :: [8*8]))) = bt w"
    by (simp add: seq_to_list bt_def)
  have lws: "length ws = 901" by (simp add: ws_def)
  have lbt: "\<And>w. length (bt w) = 8" by (simp add: bt_def)
  have eB: "\<forall>x\<in>set B. length x = 8" using lbt by (simp add: B_def)
  have lB: "length B = 901" by (simp add: B_def lws)
  have h1: "ws ! 900 >> number`{37,int} = 0"
    using h unfolding hiZero51_def ws_def by (simp add: seq_to_list)
  then have h0: "seq_to_list (ws ! 900 >> number`{37,int}) = seq_to_list (0 :: [64])" by simp
  then have "shiftr_list False (seq_to_list (ws ! 900)) 37 = replicate 64 False"
    by (simp add: seq_to_list shift_list_defs cryptol_prim_defs number_def)
  then have hz: "take 27 (seq_to_list (ws ! 900)) = replicate 27 False" by (simp add: shiftr_list_def)
  define l where "l = seq_to_list (ws ! 900)"
  have ll: "length l = 8 * 8" by (simp add: l_def)
  have z8: "(list_to_seq (replicate 8 False) :: [8]) = 0"
    by (simp add: seq_to_list_inject[symmetric] list_to_seq.rep_eq seq_to_list)
  have gz: "\<And>i. i < 3 \<Longrightarrow> group_list 8 8 l ! i = replicate 8 False"
  proof -
    fix i :: nat assume i: "i < 3"
    have "group_list 8 8 l ! i = take 8 (drop (i * 8) l)" using group_list_part[OF ll] i by simp
    also have "\<dots> = take 8 (drop (i * 8) (take 27 l))" using i by (simp add: take_drop)
    also have "\<dots> = take 8 (drop (i * 8) (replicate 27 False))" using hz unfolding l_def by (simp only:)
    also have "\<dots> = replicate (min 8 (27 - i * 8)) False" by (simp only: drop_replicate take_replicate)
    also have "min 8 (27 - i * 8) = (8 :: nat)" using i by simp
    finally show "group_list 8 8 l ! i = replicate 8 False" .
  qed
  have last_bt: "bt (ws ! 900) = take 5 (bt (ws ! 900)) @ replicate 3 (0 :: [8])"
  proof (rule nth_equalityI)
    show "length (bt (ws ! 900)) = length (take 5 (bt (ws ! 900)) @ replicate 3 (0 :: [8]))" by (simp add: lbt)
    fix i assume i: "i < length (bt (ws ! 900))"
    then have i8: "i < 8" by (simp add: lbt)
    show "bt (ws ! 900) ! i = (take 5 (bt (ws ! 900)) @ replicate 3 (0 :: [8])) ! i"
    proof (cases "i < 5")
      case True then show ?thesis using lbt[of "ws ! 900"] by (simp add: nth_append)
    next
      case False
      have "bt (ws ! 900) ! i = list_to_seq (group_list 8 8 l ! (7 - i))"
        using i8 unfolding bt_def l_def by (simp add: rev_nth)
      also have "\<dots> = 0" using gz[of "7 - i"] False i8 z8 by simp
      finally have a: "bt (ws ! 900) ! i = 0" .
      have lt: "length (take 5 (bt (ws ! 900))) = 5" using lbt[of "ws ! 900"] by simp
      have "(take 5 (bt (ws ! 900)) @ replicate 3 (0 :: [8])) ! i = replicate 3 (0 :: [8]) ! (i - 5)"
        using False lt by (simp only: nth_append) simp
      also have "\<dots> = 0" using False i8 by (simp only: nth_replicate)
      finally show ?thesis using a by simp
    qed
  qed
  have pad: "take 7205 (concat B) @ replicate 3 (0 :: [8]) = concat B"
  proof -
    have d: "drop 901 B = []" using lB by simp
    have sp: "B = take 900 B @ [B ! 900]"
      using id_take_nth_drop[of 900 B] lB d by simp
    have eT: "\<forall>x\<in>set (take 900 B). length x = 8" using eB by (meson in_set_takeD)
    have la: "length (concat (take 900 B)) = 7200"
      by (simp only: length_concat_const[OF eT] length_take lB)
    have bl: "B ! 900 = take 5 (bt (ws ! 900)) @ replicate 3 (0 :: [8])"
      using last_bt lws by (simp add: B_def)
    have lt: "length (take 5 (bt (ws ! 900))) = 5" using lbt[of "ws ! 900"] by simp
    have c: "concat B = concat (take 900 B) @ B ! 900" by (subst sp) simp
    have "take 7205 (concat B) = concat (take 900 B) @ take 5 (bt (ws ! 900))"
      unfolding c bl using la lt by simp
    then show ?thesis using c bl by simp
  qed
  have grp: "group_list 901 8 (concat B) = B" by (rule group_concat[OF lB eB])
  have m1: "map (seq_to_list \<circ> (\<lambda>w. rev_seq (groupBy`{8,8,bool} (coerce_seq_len (w::[64]) :: [8*8])))) ws = B"
    unfolding B_def by (simp add: bt_eq)
  have m2: "map ((\<lambda>x. coerce_seq_len (join'`{8,8,bool} (rev_seq x)) :: [64]) \<circ> (list_to_seq :: (8,bool) seq list \<Rightarrow> (8,(8,bool) seq) seq)) B = ws"
    unfolding B_def bt_def by (simp add: word_rt map_idI)
  show ?thesis unfolding serS51_def
    apply (simp add: seq_to_list_inject[symmetric] seq_to_list)
    using m1 m2 pad grp unfolding ws_def by simp
qed

end
end
