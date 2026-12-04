theory BM_Word
  imports HQC_GF8.GF8_Ring
begin

text \<open>Word-level operations of the lifted v5.1.0 Berlekamp-Massey iteration (RSDec51.bmIter), kept
  free of the Cryptol syntax so that the HOL bit operations parse.\<close>

definition pmask :: "16 word \<Rightarrow> 16 word \<Rightarrow> 16 word \<Rightarrow> 16 word \<Rightarrow> 16 word \<Rightarrow> 16 word" where
  "pmask dm dS mu r dSr = Bit_Operations.and (- (drop_bit 15 (- dm))) (- (drop_bit 15 (dS - (mu - r + dSr))))"

definition sel :: "16 word \<Rightarrow> 16 word \<Rightarrow> 16 word \<Rightarrow> 16 word" where
  "sel p a b = xor b (Bit_Operations.and p (xor a b))"

definition gmw :: "16 word \<Rightarrow> 16 word \<Rightarrow> 16 word" where
  "gmw a b = ucast (gfmulw (ucast a) (ucast b))"

definition ginvw :: "16 word \<Rightarrow> 16 word" where
  "ginvw a = ucast (gfpowb (ucast a) 0xfe)"

definition sigW :: "nat \<Rightarrow> 16 word \<Rightarrow> 16 word \<Rightarrow> 16 word list \<Rightarrow> 16 word list \<Rightarrow> 16 word list" where
  "sigW T mu q sg xx = map (\<lambda>i. if 1 \<le> (word_of_nat i :: 16 word) \<and> word_of_nat i \<le> mu + 1 \<and> (word_of_nat i :: 16 word) \<le> word_of_nat T
                                  then xor (sg ! i) (gmw q (xx ! i)) else sg ! i) [0..<Suc T]"

definition xW :: "nat \<Rightarrow> 16 word \<Rightarrow> 16 word list \<Rightarrow> 16 word list \<Rightarrow> 16 word list" where
  "xW T p sg xx = xx ! 0 # map (\<lambda>i. xor (Bit_Operations.and p (sg ! (i - 1))) (Bit_Operations.and (Bit_Operations.not p) (xx ! (i - 1)))) [1..<Suc T]"

definition dmW :: "nat \<Rightarrow> 16 word list \<Rightarrow> 16 word \<Rightarrow> 16 word list \<Rightarrow> 16 word \<Rightarrow> 16 word" where
  "dmW T syn mu sg' dm = (if mu + 1 < 2 * word_of_nat T
     then foldl xor ((syn @ [0]) ! unat (mu + 1))
            (map (\<lambda>i. if (word_of_nat i :: 16 word) \<le> mu + 1
                       then gmw (sg' ! i) ((syn @ [0]) ! unat (mu + 1 - word_of_nat i)) else 0) [1..<Suc T])
     else dm)"

type_synonym wst = "16 word list \<times> 16 word list \<times> 16 word list \<times> 16 word \<times> 16 word \<times> 16 word \<times> 16 word \<times> 16 word \<times> 16 word"

definition bmStepW :: "nat \<Rightarrow> 16 word list \<Rightarrow> wst \<Rightarrow> 16 word \<Rightarrow> wst" where
  "bmStepW T syn st mu = (case st of (sg, sm, xx, dS, dSm, dSr, r, dr, dm) \<Rightarrow>
     let p = pmask dm dS mu r dSr; q = gmw dm (ginvw dr); sg' = sigW T mu q sg xx
     in (sg', sg, xW T p sg xx, sel p (mu - r + dSr) dS, dS, sel p dS dSr, sel p mu r, sel p dm dr,
         dmW T syn mu sg' dm))"

definition st0W :: "nat \<Rightarrow> 16 word list \<Rightarrow> wst" where
  "st0W T syn = (1 # replicate T 0, replicate (Suc T) 0, 0 # 1 # replicate (T - 1) 0, 0, 0, 0, -1, 1, syn ! 0)"

definition runW :: "nat \<Rightarrow> 16 word list \<Rightarrow> nat \<Rightarrow> wst" where
  "runW T syn m = foldl (\<lambda>st k. bmStepW T syn st (word_of_nat k)) (st0W T syn) [0..<m]"

end
