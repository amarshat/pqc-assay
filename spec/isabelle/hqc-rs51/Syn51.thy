theory Syn51
  imports BM_List BM_Step GF8_Pow
begin

lemma log2_255: "n \<le> 255 \<Longrightarrow> log2_nat (Suc n) \<le> 8"
proof -
  assume n: "n \<le> 255"
  have "log2_nat (Suc n) \<le> log2_nat 256"
    apply (rule lift_Suc_mono_le[where f = log2_nat])
     apply (rule log2_mono_step)
    using n by simp
  then show ?thesis by simp
qed

lemma w32a: "n \<le> 255 \<Longrightarrow> log2_nat (Suc n) \<le> 32" using log2_255[of n] by simp
lemma w32b: "n \<le> 32 \<Longrightarrow> log2_nat (Suc n) \<le> 31" using log2_small[of n] by simp

lemma poly_Poly_sum: "poly (Poly xs) (x :: 'a::comm_ring_1) = (\<Sum>j<length xs. xs ! j * x ^ j)"
proof (induction xs)
  case Nil then show ?case by simp
next
  case (Cons a xs)
  show ?case by (simp add: Cons sum.lessThan_Suc_shift sum_distrib_left mult_ac del: sum.lessThan_Suc)
qed

lemma syn_error:
  fixes rv cv :: "gf8 list"
  assumes l: "length rv = n" "length cv = n" and code: "poly (Poly cv) x = 0"
  shows "poly (Poly rv) x = (\<Sum>j\<in>{j. j < n \<and> rv ! j \<noteq> cv ! j}. (rv ! j - cv ! j) * x ^ j)"
proof -
  have "poly (Poly rv) x = poly (Poly rv) x - poly (Poly cv) x" using code by simp
  also have "\<dots> = (\<Sum>j<n. (rv ! j - cv ! j) * x ^ j)"
    by (simp add: poly_Poly_sum l sum_subtractf left_diff_distrib)
  also have "\<dots> = (\<Sum>j\<in>{j. j < n \<and> rv ! j \<noteq> cv ! j}. (rv ! j - cv ! j) * x ^ j)"
    by (rule sum.mono_neutral_right) auto
  finally show ?thesis .
qed

lemma g8_ucast8: "g8 (ucast (c :: 8 word)) = Abs_gf8 c"
  by (simp add: g8_def ucast_ucast_8)

lemma byte_ucast8: "byte (ucast (c :: 8 word))"
  unfolding byte_ucast by (simp add: ucast_ucast_8)

lemma zip_drop1: "length L = n \<Longrightarrow> zip (drop (Suc 0) L) (map f [Suc 0..<n]) = map (\<lambda>j. (L ! j, f j)) [Suc 0..<n]"
  by (rule nth_equalityI) auto

context includes cryptol_syntax begin

lemma xor_fold_g8:
  "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z (L :: (16, bool) seq list)))
   = g8 (seq_to_word z) + sum_list (map (g8 \<circ> seq_to_word) L)"
  by (induction L arbitrary: z) (simp_all add: word_seq_convs g8_xor add.assoc)

lemma xor_fold_byte:
  "byte (seq_to_word z) \<Longrightarrow> \<forall>w\<in>set L. byte (seq_to_word w) \<Longrightarrow>
   byte (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z (L :: (16, bool) seq list)))"
  by (induction L arbitrary: z) (simp_all add: word_seq_convs byte_xor)

lemma drop8_32: "(ucast (take_bit 8 (ucast (w :: 32 word) :: (24 + 8) word)) :: 8 word) = ucast w"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma apow_alpha: "Abs_gf8 (seq_to_word (apow w)) = alpha ^ unat (seq_to_word w)"
proof -
  have "seq_to_word (apow w) = gfpowb (Rep_gf8 alpha) (ucast (seq_to_word w mod 255))"
    by (simp add: apow_def gfPow_gfpowb alpha_rep word_seq_convs seq_to_word GF256B.gfAlpha_def drop8_32)
  also have "\<dots> = Rep_gf8 (alpha ^ unat (ucast (seq_to_word w mod 255) :: 8 word))" by (rule gfpowb_pow)
  also have "unat (ucast (seq_to_word w mod 255) :: 8 word) = unat (seq_to_word w) mod 255"
  proof -
    have "unat (seq_to_word w mod 255) < 256" by (simp add: unat_mod)
    then show ?thesis by (simp add: unat_ucast unat_mod take_bit_nat_eq_self_iff)
  qed
  finally show ?thesis by (simp add: Rep_gf8_inverse alpha_pow_mod)
qed

lemma gm_zext_g8: "g8 (seq_to_word (gm (zext`{16,8} c) (zext`{16,8} x))) = Abs_gf8 (seq_to_word c) * Abs_gf8 (seq_to_word x)"
  by (simp add: gm_word g8_ucast8 word_seq_convs seq_to_word ucast_ucast_8 times_gf8.abs_eq)

lemma syn_elem:
  assumes i: "i < 64" and j: "j < 256"
  shows "g8 (seq_to_word (gm (zext`{16,8} c) (zext`{16,8} (apow (word_to_seq
            ((word_of_nat i + 1) * seq_to_word (from_nat j :: (32, bool) seq))))))) =
         Abs_gf8 (seq_to_word c) * alpha ^ ((i + 1) * j)"
    and "byte (seq_to_word (gm (zext`{16,8} c) (zext`{16,8} (apow (word_to_seq
            ((word_of_nat i + 1) * seq_to_word (from_nat j :: (32, bool) seq)))))))"
proof -
  have b: "(i + 1) * j \<le> 64 * 256" by (rule mult_le_mono) (use i j in simp_all)
  have w: "((word_of_nat i + 1) * seq_to_word (from_nat j :: (32, bool) seq) :: 32 word) = word_of_nat ((i + 1) * j)"
    by (simp add: seq_to_word algebra_simps)
  have u: "unat (word_of_nat ((i + 1) * j) :: 32 word) = (i + 1) * j"
    using b by (simp only: unat_of_nat) simp
  have ap: "Abs_gf8 (seq_to_word (apow (word_to_seq (word_of_nat ((i + 1) * j) :: 32 word)))) = alpha ^ ((i + 1) * j)"
    using apow_alpha[of "word_to_seq (word_of_nat ((i + 1) * j))"] u by simp
  show "g8 (seq_to_word (gm (zext`{16,8} c) (zext`{16,8} (apow (word_to_seq
            ((word_of_nat i + 1) * seq_to_word (from_nat j :: (32, bool) seq))))))) =
         Abs_gf8 (seq_to_word c) * alpha ^ ((i + 1) * j)"
    unfolding gm_zext_g8 w ap ..
  show "byte (seq_to_word (gm (zext`{16,8} c) (zext`{16,8} (apow (word_to_seq
            ((word_of_nat i + 1) * seq_to_word (from_nat j :: (32, bool) seq)))))))"
    unfolding gm_word by (rule byte_ucast8)
qed

lemma zws: "word_to_seq 0 = (0 :: ('a::len, bool) seq)"
  by (simp add: word_seq_convs)

lemma syn_core:
  fixes L :: "(8, bool) seq list" and G :: "(8, bool) seq \<Rightarrow> (32, bool) seq \<Rightarrow> (16, bool) seq"
  assumes lL: "length L = n" and n1: "1 \<le> n" and z: "seq_to_word z = 0"
    and Gg: "\<And>c j. j < n \<Longrightarrow> g8 (seq_to_word (G c (from_nat j))) = Abs_gf8 (seq_to_word c) * x ^ j"
    and Gb: "\<And>c j. j < n \<Longrightarrow> byte (seq_to_word (G c (from_nat j)))"
  shows "byte (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
              (map2 G (drop (Suc 0) L) (map from_nat [Suc 0..<n]))) xor ucast (seq_to_word (L ! 0)))"
    and "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
              (map2 G (drop (Suc 0) L) (map from_nat [Suc 0..<n]))) xor ucast (seq_to_word (L ! 0)))
         = poly (Poly (map (Abs_gf8 \<circ> seq_to_word) L)) x"
proof -
  have m: "map2 G (drop (Suc 0) L) (map from_nat [Suc 0..<n]) = map (\<lambda>j. G (L ! j) (from_nat j)) [Suc 0..<n]"
    by (subst zip_drop1[OF lL]) simp
  have bF: "\<forall>w\<in>set (map (\<lambda>j. G (L ! j) (from_nat j)) [Suc 0..<n]). byte (seq_to_word w)"
    using Gb by auto
  show "byte (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
              (map2 G (drop (Suc 0) L) (map from_nat [Suc 0..<n]))) xor ucast (seq_to_word (L ! 0)))"
    unfolding m by (rule byte_xor[OF xor_fold_byte[OF _ bF] byte_ucast8]) (simp add: z byte_0)
  have gF: "map (g8 \<circ> seq_to_word) (map (\<lambda>j. G (L ! j) (from_nat j)) [Suc 0..<n])
          = map (\<lambda>j. Abs_gf8 (seq_to_word (L ! j)) * x ^ j) [Suc 0..<n]"
    unfolding map_map by (rule map_cong[OF refl]) (simp add: Gg)
  have "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
              (map2 G (drop (Suc 0) L) (map from_nat [Suc 0..<n]))) xor ucast (seq_to_word (L ! 0)))
      = (\<Sum>j\<in>{Suc 0..<n}. Abs_gf8 (seq_to_word (L ! j)) * x ^ j) + Abs_gf8 (seq_to_word (L ! 0))"
    unfolding m g8_xor xor_fold_g8 gF g8_ucast8
    by (simp add: z g8_0 sum_set_upt_conv_sum_list_nat[symmetric])
  also have "\<dots> = (\<Sum>j<n. Abs_gf8 (seq_to_word (L ! j)) * x ^ j)"
  proof -
    have "{..<n} = insert 0 {Suc 0..<n}" using n1 by auto
    then show ?thesis by (simp add: add.commute)
  qed
  also have "\<dots> = poly (Poly (map (Abs_gf8 \<circ> seq_to_word) L)) x"
    by (simp add: poly_Poly_sum lL)
  finally show "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
              (map2 G (drop (Suc 0) L) (map from_nat [Suc 0..<n]))) xor ucast (seq_to_word (L ! 0)))
         = poly (Poly (map (Abs_gf8 \<circ> seq_to_word) L)) x" .
qed

theorem syn51:
  fixes cdw :: "('n1::len, (8, bool) seq) seq"
  assumes N: "LEN('n1) \<le> 255" and T: "LEN('t::len) \<le> 32" and i: "i < 2 * LEN('t)"
  shows "byte (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 cdw) ! i))"
    and "g8 (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 cdw) ! i))
         = poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list cdw))) (alpha ^ (i + 1))"
proof -
  have i64: "i < 64" using i T by simp
  have jn: "\<And>j. j < LEN('n1) \<Longrightarrow> j < 256" using N by simp
  have n1: "1 \<le> LEN('n1)" by (simp add: len_ge1)
  have pw: "\<And>j. alpha ^ ((i + 1) * j) = (alpha ^ (i + 1)) ^ j" by (rule power_mult)
  show "byte (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 cdw) ! i))"
    using N T i unfolding syndromes_def
    apply (simp add: width2t w32a w32b len_ge1 word_seq_convs seq_to_word)
    apply (simp add: seq_to_list nth_zip seq_to_word)
    apply (rule syn_core(1)[where x = "alpha ^ (i + 1)"])
        apply simp
       apply (simp add: len_ge1)
      apply (simp add: word_seq_convs)
     apply (rule trans[OF syn_elem(1)[OF i64]], linarith, simp only: pw)
    apply (rule syn_elem(2)[OF i64], linarith)
    done
  show "g8 (seq_to_word (seq_to_list (syndromes`{'n1,'t} 0 cdw) ! i))
         = poly (Poly (map (Abs_gf8 \<circ> seq_to_word) (seq_to_list cdw))) (alpha ^ (i + 1))"
    using N T i unfolding syndromes_def
    apply (simp add: width2t w32a w32b len_ge1 word_seq_convs seq_to_word)
    apply (simp add: seq_to_list nth_zip seq_to_word)
    apply (rule syn_core(2))
        apply simp
       apply (simp add: len_ge1)
      apply (simp add: word_seq_convs)
     apply (rule trans[OF syn_elem(1)[OF i64]], linarith, simp only: pw, simp)
    apply (rule syn_elem(2)[OF i64], linarith)
    done
qed

end
end
