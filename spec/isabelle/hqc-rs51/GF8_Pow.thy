theory GF8_Pow
  imports GF_Bridge HQC_GF8.GF8_Alpha
begin

text \<open>Square and multiply (gfpowb, GF256B.gfPow on words) is the power in gf8, and alpha has order 255.\<close>

lemma sqi_rep: "sqi (Rep_gf8 x) i = Rep_gf8 (x ^ (2 ^ i))"
proof (induction i)
  case 0 then show ?case by (simp add: sqi_def)
next
  case (Suc i)
  have "sqi (Rep_gf8 x) (Suc i) = gfmulw (sqi (Rep_gf8 x) i) (sqi (Rep_gf8 x) i)" by (simp add: sqi_def)
  also have "\<dots> = Rep_gf8 (x ^ (2 ^ i) * x ^ (2 ^ i))" by (simp add: Suc times_gf8.rep_eq)
  also have "x ^ (2 ^ i) * x ^ (2 ^ i) = x ^ (2 ^ Suc i)" by (simp add: power_add[symmetric] mult_2)
  finally show ?case .
qed

lemma pow_fold:
  "foldl (\<lambda>acc i. if bit e i then gfmulw acc (sqi (Rep_gf8 x) i) else acc) 1 [0..<k]
   = Rep_gf8 (x ^ take_bit k (unat (e :: 8 word)))"
proof (induction k)
  case 0 then show ?case by (simp add: one_gf8.rep_eq)
next
  case (Suc k)
  have b: "bit (unat e) k = bit e k" by (simp add: bit_simps)
  show ?case
    by (simp add: Suc sqi_rep take_bit_Suc_from_most b power_add flip: times_gf8.rep_eq) (simp add: mult.commute)
qed

lemma gfpowb_pow: "gfpowb (Rep_gf8 x) e = Rep_gf8 (x ^ unat e)"
proof -
  have "take_bit 8 (unat e) = unat e" using unat_lt2p[of e] by (simp add: take_bit_nat_eq_self_iff)
  then show ?thesis using pow_fold[of e x 8] by (simp add: gfpowb_fold)
qed

lemma alpha_255: "alpha ^ 255 = 1"
proof -
  have "alpha ^ 255 = alpha ^ 254 * alpha" by (simp add: power_Suc2[symmetric])
  then have "Rep_gf8 (alpha ^ 255) = gfmulw (Rep_gf8 (alpha ^ 254)) (Rep_gf8 alpha)"
    by (simp only: times_gf8.rep_eq)
  also have "\<dots> = gfmulw 246 3" by (simp add: pow_rep_tab alpha_rep ptab_def)
  also have "\<dots> = 1" by (simp add: gfmulw_def xtimew_def)
  finally show ?thesis by (simp add: one_gf8.rep_eq Rep_gf8_inject[symmetric])
qed

lemma alpha_pow_mod: "alpha ^ (m mod 255) = alpha ^ m"
proof -
  have "alpha ^ m = alpha ^ (255 * (m div 255) + m mod 255)" by simp
  also have "\<dots> = (alpha ^ 255) ^ (m div 255) * alpha ^ (m mod 255)" by (simp only: power_add power_mult)
  finally show ?thesis by (simp add: alpha_255)
qed

end
