theory GF8_Word
  imports "HOL-Library.Word"
begin

definition xtimew :: "8 word \<Rightarrow> 8 word" where
  "xtimew a = xor (push_bit 1 a) (if bit a 7 then 0x1b else 0)"

text \<open>Horner over the bits of b from the top, as GF256B.gfMul.\<close>
definition gfmulw :: "8 word \<Rightarrow> 8 word \<Rightarrow> 8 word" where
  "gfmulw a b = foldl (\<lambda>acc i. xor (xtimew acc) (if bit b i then a else 0)) 0 [7, 6, 5, 4, 3, 2, 1, 0]"

fun gfpoww :: "8 word \<Rightarrow> nat \<Rightarrow> 8 word" where
  "gfpoww a 0 = 1"
| "gfpoww a (Suc n) = gfmulw (gfpoww a n) a"

lemma "gfmulw 3 7 = 9"
  by (simp add: gfmulw_def xtimew_def)

text \<open>Square and multiply over the 8 bits of e, as GF256B.gfPow.\<close>
definition gfpowb :: "8 word \<Rightarrow> 8 word \<Rightarrow> 8 word" where
  "gfpowb a e = fst (foldl (\<lambda>(acc, sq) i. (if bit e i then gfmulw acc sq else acc, gfmulw sq sq)) (1, a) [0, 1, 2, 3, 4, 5, 6, 7])"

lemma all_byte: "(\<forall>a::8 word. P a) \<longleftrightarrow> (\<forall>n<256. P (word_of_nat n))"
proof
  assume H: "\<forall>n<256. P (word_of_nat n)"
  show "\<forall>a::8 word. P a"
  proof
    fix a :: "8 word"
    have "unat a < 256" using unsigned_less[of a] by simp
    moreover have "word_of_nat (unat a) = a" by simp
    ultimately show "P a" using H by metis
  qed
qed simp

lemma inv_1: "gfmulw 1 (gfpowb 1 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_2: "gfmulw 2 (gfpowb 2 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_3: "gfmulw 3 (gfpowb 3 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_4: "gfmulw 4 (gfpowb 4 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_5: "gfmulw 5 (gfpowb 5 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_6: "gfmulw 6 (gfpowb 6 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_7: "gfmulw 7 (gfpowb 7 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_8: "gfmulw 8 (gfpowb 8 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_9: "gfmulw 9 (gfpowb 9 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_10: "gfmulw 10 (gfpowb 10 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_11: "gfmulw 11 (gfpowb 11 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_12: "gfmulw 12 (gfpowb 12 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_13: "gfmulw 13 (gfpowb 13 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_14: "gfmulw 14 (gfpowb 14 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_15: "gfmulw 15 (gfpowb 15 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_16: "gfmulw 16 (gfpowb 16 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_17: "gfmulw 17 (gfpowb 17 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_18: "gfmulw 18 (gfpowb 18 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_19: "gfmulw 19 (gfpowb 19 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_20: "gfmulw 20 (gfpowb 20 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_21: "gfmulw 21 (gfpowb 21 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_22: "gfmulw 22 (gfpowb 22 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_23: "gfmulw 23 (gfpowb 23 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_24: "gfmulw 24 (gfpowb 24 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_25: "gfmulw 25 (gfpowb 25 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_26: "gfmulw 26 (gfpowb 26 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_27: "gfmulw 27 (gfpowb 27 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_28: "gfmulw 28 (gfpowb 28 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_29: "gfmulw 29 (gfpowb 29 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_30: "gfmulw 30 (gfpowb 30 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_31: "gfmulw 31 (gfpowb 31 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_32: "gfmulw 32 (gfpowb 32 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_33: "gfmulw 33 (gfpowb 33 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_34: "gfmulw 34 (gfpowb 34 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_35: "gfmulw 35 (gfpowb 35 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_36: "gfmulw 36 (gfpowb 36 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_37: "gfmulw 37 (gfpowb 37 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_38: "gfmulw 38 (gfpowb 38 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_39: "gfmulw 39 (gfpowb 39 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_40: "gfmulw 40 (gfpowb 40 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_41: "gfmulw 41 (gfpowb 41 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_42: "gfmulw 42 (gfpowb 42 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_43: "gfmulw 43 (gfpowb 43 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_44: "gfmulw 44 (gfpowb 44 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_45: "gfmulw 45 (gfpowb 45 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_46: "gfmulw 46 (gfpowb 46 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_47: "gfmulw 47 (gfpowb 47 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_48: "gfmulw 48 (gfpowb 48 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_49: "gfmulw 49 (gfpowb 49 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_50: "gfmulw 50 (gfpowb 50 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_51: "gfmulw 51 (gfpowb 51 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_52: "gfmulw 52 (gfpowb 52 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_53: "gfmulw 53 (gfpowb 53 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_54: "gfmulw 54 (gfpowb 54 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_55: "gfmulw 55 (gfpowb 55 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_56: "gfmulw 56 (gfpowb 56 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_57: "gfmulw 57 (gfpowb 57 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_58: "gfmulw 58 (gfpowb 58 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_59: "gfmulw 59 (gfpowb 59 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_60: "gfmulw 60 (gfpowb 60 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_61: "gfmulw 61 (gfpowb 61 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_62: "gfmulw 62 (gfpowb 62 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_63: "gfmulw 63 (gfpowb 63 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_64: "gfmulw 64 (gfpowb 64 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_65: "gfmulw 65 (gfpowb 65 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_66: "gfmulw 66 (gfpowb 66 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_67: "gfmulw 67 (gfpowb 67 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_68: "gfmulw 68 (gfpowb 68 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_69: "gfmulw 69 (gfpowb 69 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_70: "gfmulw 70 (gfpowb 70 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_71: "gfmulw 71 (gfpowb 71 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_72: "gfmulw 72 (gfpowb 72 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_73: "gfmulw 73 (gfpowb 73 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_74: "gfmulw 74 (gfpowb 74 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_75: "gfmulw 75 (gfpowb 75 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_76: "gfmulw 76 (gfpowb 76 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_77: "gfmulw 77 (gfpowb 77 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_78: "gfmulw 78 (gfpowb 78 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_79: "gfmulw 79 (gfpowb 79 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_80: "gfmulw 80 (gfpowb 80 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_81: "gfmulw 81 (gfpowb 81 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_82: "gfmulw 82 (gfpowb 82 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_83: "gfmulw 83 (gfpowb 83 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_84: "gfmulw 84 (gfpowb 84 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_85: "gfmulw 85 (gfpowb 85 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_86: "gfmulw 86 (gfpowb 86 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_87: "gfmulw 87 (gfpowb 87 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_88: "gfmulw 88 (gfpowb 88 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_89: "gfmulw 89 (gfpowb 89 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_90: "gfmulw 90 (gfpowb 90 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_91: "gfmulw 91 (gfpowb 91 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_92: "gfmulw 92 (gfpowb 92 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_93: "gfmulw 93 (gfpowb 93 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_94: "gfmulw 94 (gfpowb 94 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_95: "gfmulw 95 (gfpowb 95 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_96: "gfmulw 96 (gfpowb 96 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_97: "gfmulw 97 (gfpowb 97 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_98: "gfmulw 98 (gfpowb 98 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_99: "gfmulw 99 (gfpowb 99 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_100: "gfmulw 100 (gfpowb 100 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_101: "gfmulw 101 (gfpowb 101 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_102: "gfmulw 102 (gfpowb 102 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_103: "gfmulw 103 (gfpowb 103 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_104: "gfmulw 104 (gfpowb 104 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_105: "gfmulw 105 (gfpowb 105 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_106: "gfmulw 106 (gfpowb 106 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_107: "gfmulw 107 (gfpowb 107 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_108: "gfmulw 108 (gfpowb 108 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_109: "gfmulw 109 (gfpowb 109 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_110: "gfmulw 110 (gfpowb 110 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_111: "gfmulw 111 (gfpowb 111 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_112: "gfmulw 112 (gfpowb 112 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_113: "gfmulw 113 (gfpowb 113 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_114: "gfmulw 114 (gfpowb 114 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_115: "gfmulw 115 (gfpowb 115 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_116: "gfmulw 116 (gfpowb 116 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_117: "gfmulw 117 (gfpowb 117 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_118: "gfmulw 118 (gfpowb 118 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_119: "gfmulw 119 (gfpowb 119 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_120: "gfmulw 120 (gfpowb 120 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_121: "gfmulw 121 (gfpowb 121 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_122: "gfmulw 122 (gfpowb 122 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_123: "gfmulw 123 (gfpowb 123 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_124: "gfmulw 124 (gfpowb 124 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_125: "gfmulw 125 (gfpowb 125 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_126: "gfmulw 126 (gfpowb 126 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_127: "gfmulw 127 (gfpowb 127 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_128: "gfmulw 128 (gfpowb 128 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_129: "gfmulw 129 (gfpowb 129 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_130: "gfmulw 130 (gfpowb 130 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_131: "gfmulw 131 (gfpowb 131 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_132: "gfmulw 132 (gfpowb 132 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_133: "gfmulw 133 (gfpowb 133 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_134: "gfmulw 134 (gfpowb 134 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_135: "gfmulw 135 (gfpowb 135 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_136: "gfmulw 136 (gfpowb 136 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_137: "gfmulw 137 (gfpowb 137 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_138: "gfmulw 138 (gfpowb 138 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_139: "gfmulw 139 (gfpowb 139 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_140: "gfmulw 140 (gfpowb 140 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_141: "gfmulw 141 (gfpowb 141 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_142: "gfmulw 142 (gfpowb 142 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_143: "gfmulw 143 (gfpowb 143 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_144: "gfmulw 144 (gfpowb 144 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_145: "gfmulw 145 (gfpowb 145 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_146: "gfmulw 146 (gfpowb 146 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_147: "gfmulw 147 (gfpowb 147 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_148: "gfmulw 148 (gfpowb 148 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_149: "gfmulw 149 (gfpowb 149 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_150: "gfmulw 150 (gfpowb 150 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_151: "gfmulw 151 (gfpowb 151 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_152: "gfmulw 152 (gfpowb 152 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_153: "gfmulw 153 (gfpowb 153 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_154: "gfmulw 154 (gfpowb 154 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_155: "gfmulw 155 (gfpowb 155 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_156: "gfmulw 156 (gfpowb 156 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_157: "gfmulw 157 (gfpowb 157 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_158: "gfmulw 158 (gfpowb 158 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_159: "gfmulw 159 (gfpowb 159 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_160: "gfmulw 160 (gfpowb 160 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_161: "gfmulw 161 (gfpowb 161 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_162: "gfmulw 162 (gfpowb 162 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_163: "gfmulw 163 (gfpowb 163 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_164: "gfmulw 164 (gfpowb 164 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_165: "gfmulw 165 (gfpowb 165 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_166: "gfmulw 166 (gfpowb 166 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_167: "gfmulw 167 (gfpowb 167 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_168: "gfmulw 168 (gfpowb 168 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_169: "gfmulw 169 (gfpowb 169 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_170: "gfmulw 170 (gfpowb 170 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_171: "gfmulw 171 (gfpowb 171 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_172: "gfmulw 172 (gfpowb 172 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_173: "gfmulw 173 (gfpowb 173 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_174: "gfmulw 174 (gfpowb 174 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_175: "gfmulw 175 (gfpowb 175 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_176: "gfmulw 176 (gfpowb 176 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_177: "gfmulw 177 (gfpowb 177 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_178: "gfmulw 178 (gfpowb 178 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_179: "gfmulw 179 (gfpowb 179 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_180: "gfmulw 180 (gfpowb 180 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_181: "gfmulw 181 (gfpowb 181 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_182: "gfmulw 182 (gfpowb 182 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_183: "gfmulw 183 (gfpowb 183 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_184: "gfmulw 184 (gfpowb 184 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_185: "gfmulw 185 (gfpowb 185 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_186: "gfmulw 186 (gfpowb 186 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_187: "gfmulw 187 (gfpowb 187 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_188: "gfmulw 188 (gfpowb 188 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_189: "gfmulw 189 (gfpowb 189 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_190: "gfmulw 190 (gfpowb 190 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_191: "gfmulw 191 (gfpowb 191 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_192: "gfmulw 192 (gfpowb 192 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_193: "gfmulw 193 (gfpowb 193 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_194: "gfmulw 194 (gfpowb 194 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_195: "gfmulw 195 (gfpowb 195 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_196: "gfmulw 196 (gfpowb 196 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_197: "gfmulw 197 (gfpowb 197 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_198: "gfmulw 198 (gfpowb 198 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_199: "gfmulw 199 (gfpowb 199 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_200: "gfmulw 200 (gfpowb 200 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_201: "gfmulw 201 (gfpowb 201 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_202: "gfmulw 202 (gfpowb 202 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_203: "gfmulw 203 (gfpowb 203 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_204: "gfmulw 204 (gfpowb 204 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_205: "gfmulw 205 (gfpowb 205 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_206: "gfmulw 206 (gfpowb 206 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_207: "gfmulw 207 (gfpowb 207 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_208: "gfmulw 208 (gfpowb 208 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_209: "gfmulw 209 (gfpowb 209 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_210: "gfmulw 210 (gfpowb 210 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_211: "gfmulw 211 (gfpowb 211 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_212: "gfmulw 212 (gfpowb 212 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_213: "gfmulw 213 (gfpowb 213 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_214: "gfmulw 214 (gfpowb 214 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_215: "gfmulw 215 (gfpowb 215 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_216: "gfmulw 216 (gfpowb 216 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_217: "gfmulw 217 (gfpowb 217 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_218: "gfmulw 218 (gfpowb 218 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_219: "gfmulw 219 (gfpowb 219 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_220: "gfmulw 220 (gfpowb 220 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_221: "gfmulw 221 (gfpowb 221 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_222: "gfmulw 222 (gfpowb 222 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_223: "gfmulw 223 (gfpowb 223 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_224: "gfmulw 224 (gfpowb 224 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_225: "gfmulw 225 (gfpowb 225 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_226: "gfmulw 226 (gfpowb 226 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_227: "gfmulw 227 (gfpowb 227 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_228: "gfmulw 228 (gfpowb 228 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_229: "gfmulw 229 (gfpowb 229 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_230: "gfmulw 230 (gfpowb 230 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_231: "gfmulw 231 (gfpowb 231 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_232: "gfmulw 232 (gfpowb 232 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_233: "gfmulw 233 (gfpowb 233 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_234: "gfmulw 234 (gfpowb 234 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_235: "gfmulw 235 (gfpowb 235 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_236: "gfmulw 236 (gfpowb 236 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_237: "gfmulw 237 (gfpowb 237 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_238: "gfmulw 238 (gfpowb 238 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_239: "gfmulw 239 (gfpowb 239 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_240: "gfmulw 240 (gfpowb 240 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_241: "gfmulw 241 (gfpowb 241 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_242: "gfmulw 242 (gfpowb 242 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_243: "gfmulw 243 (gfpowb 243 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_244: "gfmulw 244 (gfpowb 244 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_245: "gfmulw 245 (gfpowb 245 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_246: "gfmulw 246 (gfpowb 246 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_247: "gfmulw 247 (gfpowb 247 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_248: "gfmulw 248 (gfpowb 248 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_249: "gfmulw 249 (gfpowb 249 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_250: "gfmulw 250 (gfpowb 250 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_251: "gfmulw 251 (gfpowb 251 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_252: "gfmulw 252 (gfpowb 252 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_253: "gfmulw 253 (gfpowb 253 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_254: "gfmulw 254 (gfpowb 254 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemma inv_255: "gfmulw 255 (gfpowb 255 254) = 1"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

lemmas inv_facts = inv_1 inv_2 inv_3 inv_4 inv_5 inv_6 inv_7 inv_8 inv_9 inv_10 inv_11 inv_12 inv_13 inv_14 inv_15 inv_16 inv_17 inv_18 inv_19 inv_20 inv_21 inv_22 inv_23 inv_24 inv_25 inv_26 inv_27 inv_28 inv_29 inv_30 inv_31 inv_32 inv_33 inv_34 inv_35 inv_36 inv_37 inv_38 inv_39 inv_40 inv_41 inv_42 inv_43 inv_44 inv_45 inv_46 inv_47 inv_48 inv_49 inv_50 inv_51 inv_52 inv_53 inv_54 inv_55 inv_56 inv_57 inv_58 inv_59 inv_60 inv_61 inv_62 inv_63 inv_64 inv_65 inv_66 inv_67 inv_68 inv_69 inv_70 inv_71 inv_72 inv_73 inv_74 inv_75 inv_76 inv_77 inv_78 inv_79 inv_80 inv_81 inv_82 inv_83 inv_84 inv_85 inv_86 inv_87 inv_88 inv_89 inv_90 inv_91 inv_92 inv_93 inv_94 inv_95 inv_96 inv_97 inv_98 inv_99 inv_100 inv_101 inv_102 inv_103 inv_104 inv_105 inv_106 inv_107 inv_108 inv_109 inv_110 inv_111 inv_112 inv_113 inv_114 inv_115 inv_116 inv_117 inv_118 inv_119 inv_120 inv_121 inv_122 inv_123 inv_124 inv_125 inv_126 inv_127 inv_128 inv_129 inv_130 inv_131 inv_132 inv_133 inv_134 inv_135 inv_136 inv_137 inv_138 inv_139 inv_140 inv_141 inv_142 inv_143 inv_144 inv_145 inv_146 inv_147 inv_148 inv_149 inv_150 inv_151 inv_152 inv_153 inv_154 inv_155 inv_156 inv_157 inv_158 inv_159 inv_160 inv_161 inv_162 inv_163 inv_164 inv_165 inv_166 inv_167 inv_168 inv_169 inv_170 inv_171 inv_172 inv_173 inv_174 inv_175 inv_176 inv_177 inv_178 inv_179 inv_180 inv_181 inv_182 inv_183 inv_184 inv_185 inv_186 inv_187 inv_188 inv_189 inv_190 inv_191 inv_192 inv_193 inv_194 inv_195 inv_196 inv_197 inv_198 inv_199 inv_200 inv_201 inv_202 inv_203 inv_204 inv_205 inv_206 inv_207 inv_208 inv_209 inv_210 inv_211 inv_212 inv_213 inv_214 inv_215 inv_216 inv_217 inv_218 inv_219 inv_220 inv_221 inv_222 inv_223 inv_224 inv_225 inv_226 inv_227 inv_228 inv_229 inv_230 inv_231 inv_232 inv_233 inv_234 inv_235 inv_236 inv_237 inv_238 inv_239 inv_240 inv_241 inv_242 inv_243 inv_244 inv_245 inv_246 inv_247 inv_248 inv_249 inv_250 inv_251 inv_252 inv_253 inv_254 inv_255

lemma inv_all: "\<forall>a::8 word. a \<noteq> 0 \<longrightarrow> gfmulw a (gfpowb a 254) = 1"
proof -
  have "\<forall>n\<in>set [0..<256]. word_of_nat n \<noteq> (0::8 word) \<longrightarrow> gfmulw (word_of_nat n) (gfpowb (word_of_nat n) 254) = 1"
    by (simp add: upt_rec inv_facts)
  then show ?thesis unfolding all_byte by (simp add: atLeast0LessThan[symmetric])
qed

end
