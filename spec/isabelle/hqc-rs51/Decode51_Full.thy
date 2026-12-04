theory Decode51_Full
  imports RSDec51_Correct RS51 HQC_DEC.Decode51
begin

text \<open>v5.1.0 code_decode at the model level, with no Reed-Solomon hypothesis left: rmDecode51 then the
  lifted rsDecode returns the message (the top k bytes of the Reed-Solomon codeword) whenever at most
  t Reed-Muller blocks are bad.\<close>

lemma s2w_inj: "seq_to_word (a :: (8, bool) seq) = seq_to_word b \<Longrightarrow> a = b"
proof -
  assume h: "seq_to_word a = seq_to_word b"
  have "word_to_seq (seq_to_word a) = (word_to_seq (seq_to_word b) :: (8, bool) seq)" by (simp only: h)
  then show "a = b" by simp
qed

lemma Abs_s2w_inj: "Abs_gf8 (seq_to_word (a :: (8, bool) seq)) = Abs_gf8 (seq_to_word b) \<Longrightarrow> a = b"
  by (rule s2w_inj) (simp add: Abs_gf8_inject)

lemma w8t: "t \<le> 32 \<Longrightarrow> log2_nat (Suc t) \<le> 7" using log2_small[of t] by simp

context includes cryptol_syntax begin

lemma rsEval_rev:
  fixes xs :: "(8, bool) seq list"
  shows "Abs_gf8 (seq_to_word (foldl (\<lambda>acc ci. word_to_seq (seq_to_word (gfMul acc x) xor seq_to_word ci)) z (rev xs)))
       = Abs_gf8 (seq_to_word z) * Abs_gf8 (seq_to_word x) ^ length xs + poly (Poly (map (Abs_gf8 \<circ> seq_to_word) xs)) (Abs_gf8 (seq_to_word x))"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  show ?case using Cons by (simp add: word_seq_convs Abs_xor8 gfMul_word Abs_gfmulw algebra_simps)
qed

lemma rsEval_poly:
  "Abs_gf8 (seq_to_word (rsEval`{'n::len} c x))
   = poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list c))) (Abs_gf8 (seq_to_word x))"
  unfolding rsEval_def
  apply (simp add: seq_to_list word_seq_convs seq_to_word)
  apply (subst rsEval_rev[where z = 0, simplified word_seq_convs])
  apply (simp add: word_seq_convs Abs0)
  done

lemma alpha_pow_s: "j < 256 \<Longrightarrow> Abs_gf8 (seq_to_word (gfPow gfAlpha (from_nat j :: (8, bool) seq))) = alpha ^ j"
proof -
  assume j: "j < 256"
  have u: "unat (word_of_nat j :: 8 word) = j" using j by (simp only: unat_of_nat) simp
  show ?thesis
    by (simp add: gfPow_gfpowb seq_to_word GF256B.gfAlpha_def word_seq_convs alpha_rep[symmetric] gfpowb_pow u
                  Rep_gf8_inverse from_nat_word)
qed

lemma isRS_roots:
  assumes T: "LEN('t::len) \<le> 32" and rs: "isRS`{'n::len,'t} c" and i: "i < 2 * LEN('t)"
  shows "poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list c))) (alpha ^ (i + 1)) = 0"
proof -
  define P where "P x = (seq_to_word (rsEval`{'n} c (gfPow gfAlpha x)) = 0)" for x :: "(8, bool) seq"
  have L: "list_all P (map from_nat [Suc 0..<2 * LENGTH('t)]) \<and> P (word_to_seq (from_nat (2 * LENGTH('t))))"
    using rs T unfolding isRS_def P_def
    apply (simp add: w8t len_ge1)
    apply (simp add: seq_to_list len_ge1 word_seq_convs seq_to_word)
    done
  have Pi: "P (from_nat (Suc i))"
  proof (cases "Suc i < 2 * LENGTH('t)")
    case True
    have "\<forall>x\<in>set [Suc 0..<2 * LENGTH('t)]. P (from_nat x)" using L by (simp add: list_all_iff)
    moreover have "Suc i \<in> set [Suc 0..<2 * LENGTH('t)]" using True by simp
    ultimately show ?thesis by (rule bspec)
  next
    case False
    then have "Suc i = 2 * LENGTH('t)" using i by (simp add: len_of_alt_def)
    then show ?thesis using L by (simp add: from_nat_seq_conv)
  qed
  have j: "Suc i < 256" using i T by (simp add: len_of_alt_def)
  have "Abs_gf8 (seq_to_word (rsEval`{'n} c (gfPow gfAlpha (from_nat (Suc i) :: (8, bool) seq)))) = 0"
    using Pi by (simp add: P_def Abs0)
  then show ?thesis unfolding rsEval_poly alpha_pow_s[OF j] by simp
qed

theorem code_decode51_rs:
  fixes c :: "(8, bool) seq list"
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16"
    and N: "LEN('n1::len) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and lc: "length c = LEN('n1)"
    and code: "\<And>i. i < 2 * LEN('t) \<Longrightarrow> poly (Poly (map (Abs_gf8 \<circ> seq_to_word) c)) (alpha ^ (i + 1)) = 0"
    and nb: "card (bad51 LEN('mult) (seq_to_list w) c) \<le> LEN('t)"
  shows "seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w)) = drop (LEN('n1) - LEN('k)) c"
proof -
  define r where "r = rmDecode51`{'n1,'mult} w"
  define cv where "cv = map (Abs_gf8 \<circ> seq_to_word) c"
  have lcv: "length cv = LEN('n1)" using lc by (simp add: cv_def)
  have lr: "length (seq_to_list r) = LEN('n1)" by simp
  have es: "errset (rsv r) cv = wrong (seq_to_list r) c"
  proof -
    have "\<And>j. j < LEN('n1) \<Longrightarrow> (rsv r ! j \<noteq> cv ! j) = (seq_to_list r ! j \<noteq> c ! j)"
      using lc by (auto simp: rsv_def cv_def dest: Abs_s2w_inj)
    then show ?thesis using lc by (auto simp: errset_def wrong_def rsv_def cv_def)
  qed
  have nu: "card (errset (rsv r) cv) \<le> LEN('t)"
    using rm51_wrong_card[OF M1 M2 lc, of w, folded r_def] nb unfolding es by simp
  have code': "\<And>i. i < 2 * LEN('t) \<Longrightarrow> poly (Poly cv) (alpha ^ (i + 1)) = 0" using code by (simp add: cv_def)
  show ?thesis
  proof (rule nth_equalityI)
    show "length (seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w))) = length (drop (LEN('n1) - LEN('k)) c)"
      using lc K by simp
    fix i assume "i < length (seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w)))"
    then have i: "i < LEN('k)" by simp
    have "Abs_gf8 (seq_to_word (seq_to_list (rsDecode`{'n1,'k,'t} r) ! i)) = cv ! (i + LEN('n1) - LEN('k))"
      using rsDecode51[OF N K T lcv code' nu i refl] by (simp add: len_of_alt_def)
    also have "\<dots> = Abs_gf8 (seq_to_word (drop (LEN('n1) - LEN('k)) c ! i))"
      using i K lc by (simp add: cv_def add.commute)
    finally show "seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w)) ! i = drop (LEN('n1) - LEN('k)) c ! i"
      unfolding r_def by (rule Abs_s2w_inj)
  qed
qed

text \<open>In the terms of the encoder proof (rsenc51_*.saw: the C encoder's output c satisfies
  drop`{n1-k} c == msg /\ isRS c): decoding a word whose RM blocks are at most t bad returns msg.\<close>

corollary code_decode51_correct_full:
  fixes cs :: "('n1::len, (8, bool) seq) seq"
  assumes M1: "1 \<le> LEN('mult::len)" and M2: "LEN('mult) \<le> 16"
    and N: "LEN('n1) \<le> 255" and K: "LEN('k::len) \<le> LEN('n1)" and T: "LEN('t::len) \<le> 32"
    and rs: "isRS`{'n1,'t} cs"
    and nb: "card (bad51 LEN('mult) (seq_to_list w) (seq_to_list cs)) \<le> LEN('t)"
  shows "seq_to_list (rsDecode`{'n1,'k,'t} (rmDecode51`{'n1,'mult} w)) = drop (LEN('n1) - LEN('k)) (seq_to_list cs)"
  by (rule code_decode51_rs[OF M1 M2 N K T _ isRS_roots[OF T rs] nb]) simp

end
end
