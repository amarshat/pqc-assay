theory GF_Bridge
  imports RSDec51 HQC_GF8.GF8_Ring
begin

context includes cryptol_syntax begin

lemma shl1_word: "(w :: 'a::len word) << 1 = w * 2"
  by (simp add: left_shift_def2 left_shift_nat_word_def shiftl_def push_bit_eq_mult)

lemma xtime_word: "seq_to_word (xtime a) = xtimew (seq_to_word a)"
  by (simp add: xtime_def xtimew_def word_seq_convs seq_to_word shl1_word)

end

lemma nth_seq_bit:
  assumes k: "k < LENGTH('n)"
  shows "nth_seq (x :: ('n::len, bool) seq) k = bit (seq_to_word x) (LENGTH('n) - 1 - k)"
proof -
  have l: "length (seq_to_list x) = LENGTH('n)" by simp
  have "bit (seq_to_word x) (LENGTH('n) - 1 - k) = rev (seq_to_list x) ! (LENGTH('n) - 1 - k)"
    using k l by (simp add: seq_to_word_def2 test_bit_of_bl)
  also have "\<dots> = seq_to_list x ! k" using k l by (simp add: rev_nth)
  finally show ?thesis using k l by (simp add: nth_seq.rep_eq)
qed

lemma foldl_hom:
  assumes "\<And>acc x. x \<in> set xs \<Longrightarrow> h (f acc x) = g (h acc) (k x)"
  shows "h (foldl f z xs) = foldl g (h z) (map k xs)"
  using assms by (induction xs arbitrary: z) auto

lemma idx3: "map (\<lambda>i. 7 - unat (seq_to_word i)) (map (from_nat :: nat \<Rightarrow> (3, bool) seq) [0..<8])
             = [7, 6, 5, 4, 3, 2, 1, 0]"
  by (simp add: upt_rec seq_to_word unat_of_nat)

lemma idx3c: "map ((\<lambda>i. 7 - unat (seq_to_word i)) \<circ> (from_nat :: nat \<Rightarrow> (3, bool) seq)) [0..<8]
             = [7, 6, 5, 4, 3, 2, 1, 0]"
  using idx3 by simp

lemma gfmul_step_raw:
  fixes acc a b :: "(8, bool) seq" and i :: "(3, bool) seq"
  shows "seq_to_word (logic_class.xor (xtime acc) (if nth_seq b (pos_nat i) then a else 0))
     = hstep (seq_to_word a) (seq_to_word b) (seq_to_word acc) (7 - unat (seq_to_word i))"
proof -
  have u: "unat (seq_to_word i) < 8" using unat_lt2p[of "seq_to_word i"] by simp
  show ?thesis using u
    by (simp add: hstep_def xtime_word word_seq_convs seq_to_word nth_seq_bit)
qed

definition sqi :: "8 word \<Rightarrow> nat \<Rightarrow> 8 word" where
  "sqi a i = ((\<lambda>x. gfmulw x x) ^^ i) a"

lemma scanl_list_nth_iter:
  "i \<le> length ys \<Longrightarrow> scanl_list (\<lambda>x _. g x) x ys ! i = (g ^^ i) x"
proof (induction ys arbitrary: x i)
  case Nil then show ?case by simp
next
  case (Cons y ys) show ?case
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc j) then show ?thesis using Cons by (simp add: funpow_swap1)
  qed
qed

context includes cryptol_translation_syntax begin

lemma gfmul_step:
  fixes acc a b :: "(8, bool) seq" and i :: "(3, bool) seq"
  shows "seq_to_word ((xtime`{} acc) ^`{GF} (if b @`{8,Bit,[3]} i then a else coerce (0 :: GF)))
     = hstep (seq_to_word a) (seq_to_word b) (seq_to_word acc) (7 - unat (seq_to_word i))"
proof -
  have u: "unat (seq_to_word i) < 8" using unat_lt2p[of "seq_to_word i"] by simp
  show ?thesis using u by (simp add: hstep_def xtime_word word_seq_convs seq_to_word nth_seq_bit)
qed

lemma from3: "seq_to_list (fromTo`{0,7,[3]}) = List.map from_nat [0..<8]"
  by (simp add: seq_to_list.fromTo)

lemma gfMul_word: "seq_to_word (gfMul a b) = gfmulw (seq_to_word a) (seq_to_word b)"
proof -
  show ?thesis
    unfolding gfMul_def seq_to_list.foldl_seq seq_to_list.fromTo[simplified] gfmulw_hstep
    apply (subst foldl_hom[where h = seq_to_word and g = "hstep (seq_to_word a) (seq_to_word b)"
                           and k = "\<lambda>i. 7 - unat (seq_to_word i)"])
     apply (rule gfmul_step_raw)
    apply (simp add: from3 idx3c seq_to_word del: foldl_Cons)
    done
qed

lemma drop8_16: "(ucast (take_bit 8 (ucast (w :: 16 word) :: (8 + 8) word)) :: 8 word) = ucast w"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma gm_word: "seq_to_word (RSDec51.gm a b)
   = ucast (gfmulw (ucast (seq_to_word a)) (ucast (seq_to_word b)))"
  by (simp add: RSDec51.gm_def gfMul_word word_seq_convs seq_to_word drop8_16)

end

lemma pw_word: "seq_to_word (((\<lambda>x. gfMul x x) ^^ n) a) = sqi (seq_to_word a) n"
  by (induction n) (simp_all add: sqi_def gfMul_word)

lemma pw2_nth:
  fixes a :: "(8, bool) seq"
  assumes n: "n < 8" and m: "LEN('m) = 8"
  shows "seq_to_word (nth_seq (scanl_seq (\<lambda>x _. gfMul x x) a (0 :: (7, bool) seq)
                                :: ('m, (8, bool) seq) seq) n) = sqi (seq_to_word a) n"
proof -
  have "nth_seq (scanl_seq (\<lambda>x _. gfMul x x) a (0 :: (7, bool) seq) :: ('m, (8, bool) seq) seq) n
        = ((\<lambda>x. gfMul x x) ^^ n) a"
    using n m by (simp add: seq_to_list.nth_seq seq_to_list.scanl_seq scanl_list_nth_iter)
  then show ?thesis by (simp add: pw_word)
qed

lemma pow_pair_fold:
  "foldl (\<lambda>(acc, sq) i. (if bit e i then gfmulw acc sq else acc, gfmulw sq sq)) (acc, sqi a n) [n..<n + k]
   = (foldl (\<lambda>acc i. if bit e i then gfmulw acc (sqi a i) else acc) acc [n..<n + k], sqi a (n + k))"
  by (induction k) (simp_all add: sqi_def)

lemma gfpowb_fold:
  "gfpowb a e = foldl (\<lambda>acc i. if bit e i then gfmulw acc (sqi a i) else acc) 1 [0..<8]"
proof -
  have l: "[0, 1, 2, 3, 4, 5, 6, 7] = [0..<0 + 8::nat]" by (simp add: upt_rec)
  have a0: "a = sqi a 0" by (simp add: sqi_def)
  show ?thesis unfolding gfpowb_def l
    by (subst a0, subst pow_pair_fold) simp
qed

context includes cryptol_translation_syntax begin

lemma gfPow_word: "seq_to_word (GF256B.gfPow a e)
  = List.foldl (\<lambda>acc i. if bit (seq_to_word e) i then gfmulw acc (sqi (seq_to_word a) i) else acc) 1 [0..<8]"
  apply (simp add: GF256B.gfPow_def Let_def seq_to_list.foldl_seq seq_to_list.fromTo)
  apply (subst foldl_hom[where h = seq_to_word and k = nat
          and g = "\<lambda>acc i. if bit (seq_to_word e) i then gfmulw acc (sqi (seq_to_word a) i) else acc"])
   apply (auto simp: gfMul_word nth_end_seq_conv)[1]
   apply (rule arg_cong[where f = "gfmulw _"], rule pw2_nth, assumption, simp)
  apply (simp add: seq_to_word word_seq_convs comp_def)
  done

lemma gfPow_gfpowb: "seq_to_word (GF256B.gfPow a e) = gfpowb (seq_to_word a) (seq_to_word e)"
  by (simp add: gfPow_word gfpowb_fold)

lemma ginv_word: "seq_to_word (RSDec51.ginv a) = ucast (gfpowb (ucast (seq_to_word a)) 0xfe)"
  by (simp add: RSDec51.ginv_def gfPow_gfpowb word_seq_convs seq_to_word drop8_16)

end
end
