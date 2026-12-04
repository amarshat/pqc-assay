theory GF8_Field
  imports GF8_Ring
begin

text \<open>GF(2^8) modulo 0x11B as an Isabelle field: bytes with XOR as addition and gfmulw (HQC v5.1.0's
  shift-and-add multiplication, GF256B.gfMul) as multiplication; the inverse is a^254 by square and
  multiply, as GF256B.gfPow a 254.\<close>

typedef gf8 = "UNIV :: 8 word set" by simp

setup_lifting type_definition_gf8

instantiation gf8 :: field
begin
lift_definition zero_gf8 :: gf8 is 0 .
lift_definition one_gf8 :: gf8 is 1 .
lift_definition plus_gf8 :: "gf8 \<Rightarrow> gf8 \<Rightarrow> gf8" is xor .
lift_definition minus_gf8 :: "gf8 \<Rightarrow> gf8 \<Rightarrow> gf8" is xor .
lift_definition uminus_gf8 :: "gf8 \<Rightarrow> gf8" is "\<lambda>x. x" .
lift_definition times_gf8 :: "gf8 \<Rightarrow> gf8 \<Rightarrow> gf8" is gfmulw .
lift_definition inverse_gf8 :: "gf8 \<Rightarrow> gf8" is "\<lambda>a. gfpowb a 254" .
definition divide_gf8 :: "gf8 \<Rightarrow> gf8 \<Rightarrow> gf8" where "divide_gf8 a b = a * inverse b"

lemma gfpowb_0: "gfpowb 0 254 = 0"
  by (simp add: gfpowb_def gfmulw_def xtimew_def)

instance
proof
  fix a b c :: gf8
  show "a + b + c = a + (b + c)" by transfer (simp add: ac_simps)
  show "a + b = b + a" by transfer (simp add: ac_simps)
  show "0 + a = a" by transfer simp
  show "- a + a = 0" by transfer simp
  show "a - b = a + - b" by transfer simp
  show "a * b * c = a * (b * c)" by transfer (rule gfmulw_assoc)
  show "a * b = b * a" by transfer (rule gfmulw_comm)
  show "1 * a = a" by transfer (simp add: gfmulw_comm gfmulw_one)
  show "(a + b) * c = a * c + b * c" by transfer (rule gfmulw_xor_left)
  show "(0::gf8) \<noteq> 1" by transfer simp
  show "a \<noteq> 0 \<Longrightarrow> inverse a * a = 1" by transfer (simp add: gfmulw_comm inv_all)
  show "a div b = a * inverse b" by (simp add: divide_gf8_def)
  show "inverse (0::gf8) = 0" by transfer (rule gfpowb_0)
qed
end

lemma gf8_char2: "(1::gf8) + 1 = 0" by transfer simp

end
