theory Forney51
  imports Pos51
begin

context includes cryptol_syntax begin

lemma z_core:
  fixes G :: "(16, bool) seq \<Rightarrow> (16, bool) seq" and z w :: "(16, bool) seq"
  assumes Gg: "\<And>j. j < t \<Longrightarrow> g8 (seq_to_word (G (from_nat j))) = f j"
    and Gb: "\<And>j. j < t \<Longrightarrow> byte (seq_to_word (G (from_nat j)))"
    and zb: "byte (seq_to_word z)" and wb: "byte (seq_to_word w)"
  shows "byte (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
                 (map (G \<circ> from_nat) [0..<t])) xor seq_to_word w)"
    and "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
                 (map (G \<circ> from_nat) [0..<t])) xor seq_to_word w)
         = g8 (seq_to_word z) + (\<Sum>j<t. f j) + g8 (seq_to_word w)"
proof -
  show "byte (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
                 (map (G \<circ> from_nat) [0..<t])) xor seq_to_word w)"
    by (rule byte_xor[OF xor_fold_byte[OF zb] wb]) (use Gb in auto)
  have "map (g8 \<circ> seq_to_word) (map (G \<circ> from_nat) [0..<t]) = map f [0..<t]"
    unfolding map_map by (rule map_cong[OF refl]) (simp add: Gg)
  then show "g8 (seq_to_word (foldl (\<lambda>a b. word_to_seq (seq_to_word a xor seq_to_word b)) z
                 (map (G \<circ> from_nat) [0..<t])) xor seq_to_word w)
         = g8 (seq_to_word z) + (\<Sum>j<t. f j) + g8 (seq_to_word w)"
    by (simp add: g8_xor xor_fold_g8 sum_set_upt_conv_sum_list_nat[symmetric] atLeast0LessThan)
qed

lemma uS16: "j < 65535 \<Longrightarrow> unat (word_of_nat j + 1 :: 16 word) = Suc j"
proof -
  assume j: "j < 65535"
  have "(word_of_nat j + 1 :: 16 word) = word_of_nat (Suc j)" by simp
  then show ?thesis using j by (simp only: unat_of_nat) simp
qed

lemma uD16: "j < i \<Longrightarrow> i < 65536 \<Longrightarrow> unat (word_of_nat i - 1 - word_of_nat j :: 16 word) = i - 1 - j"
proof -
  assume ji: "j < i" and i: "i < 65536"
  have "(word_of_nat i - 1 - word_of_nat j :: 16 word) = word_of_nat (i - 1 - j)"
    using ji by (simp add: of_nat_diff)
  then show ?thesis using i by (simp only: unat_of_nat) simp
qed

lemma uI16: "i < 65536 \<Longrightarrow> unat (word_of_nat i :: 16 word) = i"
  by (simp only: unat_of_nat) simp

theorem zPoly51:
  fixes s :: "gf8 poly" and S :: "nat \<Rightarrow> gf8"
  assumes T: "LEN('t::len) \<le> 32" and i: "i < LEN('t)"
    and SY: "\<forall>l<2 * LEN('t). byte (seq_to_word (seq_to_list syn ! l)) \<and> g8 (seq_to_word (seq_to_list syn ! l)) = S l"
    and SG: "\<forall>l\<le>LEN('t). byte (seq_to_word (seq_to_list sig ! l)) \<and> g8 (seq_to_word (seq_to_list sig ! l)) = coeff s l"
  shows "byte (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! Suc i))"
    and "g8 (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! Suc i))
         = S i + (\<Sum>j<i. coeff s (Suc j) * S (i - 1 - j)) + coeff s (Suc i)"
proof -
  have i16: "i < 65536" using i T by simp
  have un: "\<And>j. j \<le> 64 \<Longrightarrow> unat (word_of_nat j :: 16 word) = j" by (simp add: unat_of_nat)
  define f where "f j = (if j < i then coeff s (Suc j) * S (i - 1 - j) else 0)" for j
  have sumf: "(\<Sum>j<LEN('t). f j) = (\<Sum>j<i. coeff s (Suc j) * S (i - 1 - j))"
  proof -
    have "(\<Sum>j<LEN('t). f j) = (\<Sum>j<i. f j)"
      by (rule sum.mono_neutral_right) (use i in \<open>auto simp: f_def\<close>)
    then show ?thesis by (simp add: f_def)
  qed
  have SYb: "\<And>l. l < 2 * LEN('t) \<Longrightarrow> byte (seq_to_word (seq_to_list syn ! l))" using SY by blast
  have SGb: "\<And>l. l \<le> LEN('t) \<Longrightarrow> byte (seq_to_word (seq_to_list sig ! l))" using SG by blast
  have SGg: "\<And>l. l \<le> LEN('t) \<Longrightarrow> g8 (seq_to_word (nth_list (seq_to_list sig) l)) = coeff s l"
    using SG by simp
  have SYg: "\<And>l. l < 2 * LEN('t) \<Longrightarrow> g8 (seq_to_word (nth_list (seq_to_list syn) l)) = S l"
    using SY by simp
  have SGb': "\<And>l. l \<le> LEN('t) \<Longrightarrow> byte (seq_to_word (nth_list (seq_to_list sig) l))"
    using SG by simp
  have SYb': "\<And>l. l < 2 * LEN('t) \<Longrightarrow> byte (seq_to_word (nth_list (seq_to_list syn) l))"
    using SY by simp
  have SGg2: "\<And>l. l \<le> LEN('t) \<Longrightarrow> g8 (seq_to_word (seq_to_list sig ! l)) = coeff s l"
    using SG by blast
  have SYg2: "\<And>l. l < 2 * LEN('t) \<Longrightarrow> g8 (seq_to_word (seq_to_list syn ! l)) = S l"
    using SY by blast
  have Gm: "\<And>a b. g8 (seq_to_word (gm a b)) = g8 (seq_to_word a) * g8 (seq_to_word b)" by (rule gm_g8)
  show "byte (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! Suc i))"
    using T i unfolding zPoly_def
    apply (simp add: width2t log2_le15 len_ge1)
    apply (simp add: seq_to_list len_ge1 word_seq_convs seq_to_word nth_append del: upt_Suc)
    apply (rule z_core(1)[where f = f])
       apply (simp only: if_distrib[of seq_to_word] if_distrib[of g8] Gm)
       apply (simp add: f_def seq_to_word from_nat_word word_seq_convs seq_to_list.nth_seq)
       apply (auto simp: w16_less uS16 uD16 SGg SYg SGg2 SYg2 g8_0)[1]
      apply (simp only: if_distrib[of seq_to_word] if_distrib[of byte] byte_gm)
      apply (simp add: word_seq_convs byte_0)
     apply (simp add: from_nat_word uI16 SYb' SYb)
    apply (simp add: from_nat_word uS16 SGb' SGb)
    done
  have v: "g8 (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! Suc i))
      = g8 (seq_to_word (seq_to_list syn ! i)) + (\<Sum>j<LEN('t). f j) + g8 (seq_to_word (seq_to_list sig ! Suc i))"
    using T i unfolding zPoly_def
    apply (simp add: width2t log2_le15 len_ge1)
    apply (simp add: seq_to_list len_ge1 word_seq_convs seq_to_word nth_append del: upt_Suc)
    apply (rule trans[OF z_core(2)[where f = f]])
        apply (simp only: if_distrib[of seq_to_word] if_distrib[of g8] Gm)
        apply (simp add: f_def seq_to_word from_nat_word word_seq_convs seq_to_list.nth_seq)
        apply (auto simp: w16_less uS16 uD16 SGg SYg SGg2 SYg2 g8_0)[1]
       apply (simp only: if_distrib[of seq_to_word] if_distrib[of byte] byte_gm)
       apply (simp add: word_seq_convs byte_0)
      apply (simp add: from_nat_word uI16 SYb' SYb)
     apply (simp add: from_nat_word uS16 SGb' SGb)
    apply (simp add: from_nat_word uI16 uS16)
    done
  show "g8 (seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! Suc i))
         = S i + (\<Sum>j<i. coeff s (Suc j) * S (i - 1 - j)) + coeff s (Suc i)"
    unfolding v sumf using i SYg2 SGg2 by simp
qed
lemma zPoly0:
  assumes T: "LEN('t::len) \<le> 32"
  shows "seq_to_word (seq_to_list (zPoly`{'t} syn sig) ! 0) = 1"
  using T unfolding zPoly_def
  by (simp add: width2t log2_le15 len_ge1) (simp add: seq_to_list len_ge1 word_seq_convs seq_to_word)

lemma lsb16: "to_bl (word_of_nat l :: 16 word) ! 15 = odd l"
proof -
  have "to_bl (word_of_nat l :: 16 word) ! 15 = bit (word_of_nat l :: 16 word) 0"
    by (subst to_bl_nth) (simp_all add: word_size)
  also have "\<dots> = odd l" by (simp only: bit_of_nat_iff_bit bit_0) simp
  finally show ?thesis .
qed

lemma sigmaOdd51:
  assumes T: "LEN('t::len) \<le> 32" and l: "l \<le> LEN('t)"
  shows "seq_to_word (seq_to_list (sigmaOdd`{'t} sig) ! l) = (if odd l then seq_to_word (seq_to_list sig ! l) else 0)"
  using T l unfolding sigmaOdd_def
  apply (simp add: w16t len_ge1)
  apply (simp add: seq_to_list len_ge1 nth_zip word_seq_convs seq_to_word from_nat_word lsb16 del: upt_Suc)
  done

lemma z_key_coeff:
  fixes e :: "nat \<Rightarrow> gf8" and E :: "nat set"
  assumes fin: "finite E" and i: "i < t"
  shows "coeff (locator alpha E) (Suc i) + coeff (X * omega alpha E e) (Suc i)
       = synd alpha E e i * coeff (locator alpha E) 0
         + (\<Sum>j<i. coeff (locator alpha E) (Suc j) * synd alpha E e (i - 1 - j)) + coeff (locator alpha E) (Suc i)"
proof -
  define L where "L = locator alpha E"
  define S where "S = synd alpha E e"
  have "coeff (X * omega alpha E e) (Suc i) = coeff (L * (X * spoly alpha E e t)) (Suc i)"
    using key_coeff[OF fin, of "Suc i" t alpha e] i by (simp add: L_def)
  also have "\<dots> = coeff (L * spoly alpha E e t) i" by (simp add: X_mult mult.left_commute[of L])
  also have "\<dots> = (\<Sum>l\<le>i. coeff L l * S (i - l))"
    using i unfolding coeff_mult coeff_spoly S_def by (intro sum.cong refl) simp
  also have "\<dots> = coeff L 0 * S i + (\<Sum>j<i. coeff L (Suc j) * S (i - 1 - j))"
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc n)
    then show ?thesis by (simp add: sum.atMost_Suc_shift lessThan_Suc_atMost del: sum.atMost_Suc)
  qed
  finally show ?thesis by (simp add: L_def S_def mult.commute add.commute add.left_commute)
qed

definition sf :: "(8, bool) seq \<Rightarrow> gf8" where
  "sf x = (if Abs_gf8 (seq_to_word x) = 0 then 1 else Abs_gf8 (seq_to_word x))"

lemma sf_nz: "sf x \<noteq> 0" by (simp add: sf_def)

lemma Abs_gfmulw: "Abs_gf8 (gfmulw a b) = Abs_gf8 a * Abs_gf8 b"
  by (simp add: times_gf8.abs_eq)

lemma scan_prod:
  assumes Fm: "\<And>acc x. Abs_gf8 (seq_to_word (F acc x)) = Abs_gf8 (seq_to_word acc) * sf x"
  shows "i \<le> length xs \<Longrightarrow> Abs_gf8 (seq_to_word (scanl_list F z xs ! i)) = Abs_gf8 (seq_to_word z) * prod_list (map sf (take i xs))"
proof (induction xs arbitrary: z i)
  case Nil then show ?case by simp
next
  case (Cons y ys)
  show ?case
  proof (cases i)
    case 0 then show ?thesis by simp
  next
    case (Suc m)
    then show ?thesis using Cons by (simp add: Fm mult.assoc)
  qed
qed

lemma prod_split: "i < length xs \<Longrightarrow>
  prod_list (map sf xs) = prod_list (map sf (take i xs)) * sf (xs ! i) * prod_list (map sf (drop (Suc i) xs))"
proof -
  assume i: "i < length xs"
  have "xs = take i xs @ xs ! i # drop (Suc i) xs" using i by (simp add: id_take_nth_drop)
  then have "map sf xs = map sf (take i xs) @ sf (xs ! i) # map sf (drop (Suc i) xs)" by (metis list.map(2) map_append)
  then show ?thesis by (simp add: mult.assoc)
qed

lemma take_rev_drop: "i < length xs \<Longrightarrow> take (length xs - 1 - i) (rev xs) = rev (drop (Suc i) xs)"
  by (simp add: take_rev)

lemma prod_list_rev': "prod_list (rev (xs :: gf8 list)) = prod_list xs"
  by (induction xs) (simp_all add: mult.commute)

lemma batch_core:
  fixes F :: "(8, bool) seq \<Rightarrow> (8, bool) seq \<Rightarrow> (8, bool) seq" and xs :: "(8, bool) seq list"
  assumes Fm: "\<And>acc x. Abs_gf8 (seq_to_word (F acc x)) = Abs_gf8 (seq_to_word acc) * sf x"
    and one: "Abs_gf8 (seq_to_word (1 :: (8, bool) seq)) = 1"
    and i: "i < length xs" and j: "j = length xs - 1 - i"
    and W: "Abs_gf8 (seq_to_word w) = inverse (Abs_gf8 (seq_to_word (scanl_list F 1 xs ! length xs)))"
  shows "Abs_gf8 (seq_to_word (gfMul (gfMul (scanl_list F 1 xs ! i) (nth_list (scanl_list F 1 (rev xs)) j)) w))
       = inverse (sf (xs ! i))"
proof -
  have jl: "j < length (scanl_list F 1 (rev xs))" using i j by simp
  have pre: "Abs_gf8 (seq_to_word (scanl_list F 1 xs ! i)) = prod_list (map sf (take i xs))"
    using scan_prod[OF Fm, of i xs 1] i one by simp
  have suf: "Abs_gf8 (seq_to_word (nth_list (scanl_list F 1 (rev xs)) j)) = prod_list (map sf (drop (Suc i) xs))"
  proof -
    have "j \<le> length (rev xs)" using i j by simp
    then have "Abs_gf8 (seq_to_word (scanl_list F 1 (rev xs) ! j)) = prod_list (map sf (take j (rev xs)))"
      using scan_prod[OF Fm, of j "rev xs" 1] one by simp
    also have "take j (rev xs) = rev (drop (Suc i) xs)" using take_rev_drop[OF i] j by simp
    finally show ?thesis using jl by (simp add: rev_map[symmetric] prod_list_rev')
  qed
  have tot: "Abs_gf8 (seq_to_word (scanl_list F 1 xs ! length xs)) = prod_list (map sf xs)"
    using scan_prod[OF Fm, of "length xs" xs 1] one by simp
  have nzp: "\<And>ys. prod_list (map sf ys) \<noteq> 0"
  proof -
    fix ys show "prod_list (map sf ys) \<noteq> 0" by (induction ys) (simp_all add: sf_nz)
  qed
  have gm: "\<And>a b. Abs_gf8 (seq_to_word (gfMul a b)) = Abs_gf8 (seq_to_word a) * Abs_gf8 (seq_to_word b)"
    by (simp add: gfMul_word Abs_gfmulw)
  show ?thesis
    unfolding gm pre suf W tot prod_split[OF i]
    using nzp[of "take i xs"] nzp[of "drop (Suc i) xs"] sf_nz[of "xs ! i"]
    by (simp add: field_simps)
qed

lemma or_zip8: "seq_to_word (map_seq (\<lambda>(x, y). x \<or> y) (zip_seq (a :: (8, bool) seq) b)) = or (seq_to_word a) (seq_to_word b)"
  using seq_to_word.or[of a b] by (simp add: split_def)

lemma Abs0: "Abs_gf8 0 = 0" by (simp add: zero_gf8.abs_eq)
lemma Abs1: "Abs_gf8 1 = 1" by (simp add: one_gf8.abs_eq)
lemma Abs_eq0: "Abs_gf8 w = 0 \<longleftrightarrow> w = 0" by (metis Abs0 Abs_gf8_inject UNIV_I)

lemma uD8: "i < k \<Longrightarrow> k < 256 \<Longrightarrow> unat (word_of_nat k - 1 - word_of_nat i :: 8 word) = k - Suc i"
proof -
  assume ik: "i < k" and k: "k < 256"
  have "(word_of_nat k - 1 - word_of_nat i :: 8 word) = word_of_nat (k - 1 - i)" using ik by (simp add: of_nat_diff)
  then show ?thesis using k by (simp only: unat_of_nat) simp
qed

lemma safe_sf: "Abs_gf8 (seq_to_word (map_seq (\<lambda>(x, y). x \<or> y) (zip_seq x (isZ x)))) = sf x"
  unfolding or_zip8 isZ_def sf_def
  by (cases "seq_to_word x = 0") (simp_all add: word_seq_convs seq_to_word Abs0 Abs1 Abs_eq0)

lemma Abs_inv: "Abs_gf8 (gfpowb b 254) = inverse (Abs_gf8 b)"
  by (simp add: inverse_gf8.abs_eq)

theorem batchInv51:
  fixes a :: "('k::len, (8, bool) seq) seq"
  assumes K: "LEN('k) \<le> 255" and i: "i < LEN('k)"
  shows "Abs_gf8 (seq_to_word (seq_to_list (batchInv`{'k} a) ! i)) = inverse (sf (seq_to_list a ! i))"
  using K i unfolding batchInv_def
  apply (simp add: Let_def log2_255 len_ge1)
  apply (simp add: seq_to_list len_ge1 del: upt_Suc)
  apply (rule batch_core)
      apply (simp add: gfMul_word Abs_gfmulw safe_sf)
     apply (simp add: word_seq_convs seq_to_word one_gf8_def)
    apply simp
   apply (simp add: word_seq_convs seq_to_word from_nat_word uD8)
  apply (simp add: number_def)
  apply (simp add: ginv_word word_seq_convs seq_to_word drop8_16 ucast_ucast_8 Abs_inv)
  done

end
end
