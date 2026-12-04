theory BM_Step
  imports BM_Word HQC_RS.RS_GF8
begin

text \<open>The word-level Berlekamp-Massey step (BM_Word) against the abstract step RS_BM.bm_step at gf8.\<close>

definition g8 :: "16 word \<Rightarrow> gf8" where "g8 w = Abs_gf8 (ucast w)"

definition byte :: "16 word \<Rightarrow> bool" where "byte w \<longleftrightarrow> unat w < 256"

lemma Rep_g8: "Rep_gf8 (g8 w) = ucast w"
  by (simp add: g8_def Abs_gf8_inverse)

lemma ucast_xor16: "(ucast (xor a b :: 16 word) :: 8 word) = xor (ucast a) (ucast b)"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma g8_xor: "g8 (xor a b) = g8 a + g8 b"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 plus_gf8.rep_eq ucast_xor16)

lemma g8_0: "g8 0 = 0"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 zero_gf8.rep_eq)

lemma ucast_ucast_8: "(ucast (ucast (w :: 8 word) :: 16 word) :: 8 word) = w"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma g8_gmw: "g8 (gmw a b) = g8 a * g8 b"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 times_gf8.rep_eq gmw_def ucast_ucast_8)

lemma g8_ginvw: "g8 (ginvw a) = inverse (g8 a)"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 inverse_gf8.rep_eq ginvw_def ucast_ucast_8)

lemma ucast_ucast_tb: "(ucast (ucast w :: 8 word) :: 16 word) = take_bit 8 w"
  by (rule bit_word_eqI) (auto simp: bit_simps)

lemma byte_ucast: "byte w \<longleftrightarrow> ucast (ucast w :: 8 word) = w"
  by (simp add: byte_def ucast_ucast_tb word_unat_eq_iff unsigned_take_bit_eq take_bit_nat_eq_self_iff)

lemma byte_xor: "byte a \<Longrightarrow> byte b \<Longrightarrow> byte (xor a b)"
  unfolding byte_ucast ucast_ucast_tb by (simp add: take_bit_xor)

lemma byte_gmw: "byte (gmw a b)"
  unfolding byte_ucast gmw_def by (simp add: ucast_ucast_8)

lemma byte_ginvw: "byte (ginvw a)"
  unfolding byte_ucast ginvw_def by (simp add: ucast_ucast_8)

lemma byte_0: "byte 0" by (simp add: byte_def)

lemma g8_inj: "byte a \<Longrightarrow> byte b \<Longrightarrow> g8 a = g8 b \<Longrightarrow> a = b"
  unfolding byte_ucast by (metis Rep_g8)

lemma g8_eq0: "byte a \<Longrightarrow> g8 a = 0 \<longleftrightarrow> a = 0"
  using g8_inj[of a 0] byte_0 g8_0 by auto

lemma drop15_sub:
  assumes a: "a < 32768" and b: "b < 32768"
  shows "drop_bit 15 (word_of_nat a - word_of_nat b :: 16 word) = (if a < b then 1 else 0)"
proof -
  have e: "(word_of_nat a - word_of_nat b :: 16 word) = word_of_int (int a - int b)" by simp
  have m: "((int a - int b) mod 65536) div 32768 = (if a < b then 1 else 0)"
  proof (cases "a < b")
    case True
    define x where "x = int a - int b + 65536"
    have x1: "32768 \<le> x" and x2: "x < 65536" using a b True by (simp_all add: x_def)
    have "(int a - int b) mod 65536 = x mod 65536" by (simp add: x_def)
    also have "\<dots> = x" using x1 x2 by (simp add: mod_pos_pos_trivial)
    finally have mx: "(int a - int b) mod 65536 = x" .
    have "x div 32768 = 1 + (x - 32768) div 32768" using x1 by (simp add: div_pos_geq)
    also have "(x - 32768) div 32768 = 0" using x1 x2 by (simp add: div_pos_pos_trivial)
    finally show ?thesis using True mx by simp
  next
    case False
    then have y1: "0 \<le> int a - int b" and y2: "int a - int b < 32768" using a by simp_all
    then show ?thesis using False by (simp add: mod_pos_pos_trivial div_pos_pos_trivial)
  qed
  have u: "uint (drop_bit 15 (word_of_int k :: 16 word)) = (k mod 2 ^ LENGTH(16)) div 2 ^ 15" for k
    by (subst unsigned_drop_bit_eq) (simp only: uint_word_of_int_eq drop_bit_eq_div take_bit_eq_mod mod_mod_trivial)
  have p: "(2::int) ^ LENGTH(16) = 65536" "(2::int) ^ 15 = 32768" by simp_all
  have "uint (drop_bit 15 (word_of_int (int a - int b) :: 16 word)) = (if a < b then 1 else 0)"
    by (simp only: u p m)
  then show ?thesis unfolding e
    by (cases "a < b") (simp_all add: word_uint_eq_iff)
qed

lemma grow_mask:
  "a < 32768 \<Longrightarrow> b < 32768 \<Longrightarrow> - drop_bit 15 (word_of_nat a - word_of_nat b :: 16 word) = (if a < b then -1 else 0)"
  by (simp add: drop15_sub)

lemma dm_mask:
  assumes "byte d"
  shows "- drop_bit 15 (- d) = (if d = 0 then 0 else -1)"
proof -
  have u: "unat d < 256" using assms by (simp add: byte_def)
  have "drop_bit 15 (word_of_nat 0 - word_of_nat (unat d) :: 16 word) = (if 0 < unat d then 1 else 0)"
    by (rule drop15_sub) (use u in simp_all)
  then show ?thesis by (simp add: unat_eq_zero)
qed

lemma sel_on: "sel (-1) a b = a" unfolding sel_def by (rule bit_word_eqI) (auto simp: bit_simps)
lemma sel_off: "sel 0 a b = b" by (simp add: sel_def)

lemma degx_word:
  assumes "-1 \<le> rh" and "rh < int mu"
  shows "(word_of_nat mu - word_of_int rh + word_of_nat lv :: 16 word) = word_of_nat (nat (int mu - rh) + lv)"
proof -
  have i: "int (nat (int mu - rh) + lv) = int mu - rh + int lv" using assms by simp
  have "(word_of_nat (nat (int mu - rh) + lv) :: 16 word) = word_of_int (int (nat (int mu - rh) + lv))"
    by (simp only: of_int_of_nat_eq)
  also have "\<dots> = word_of_int (int mu - rh + int lv)" by (simp only: i)
  also have "\<dots> = word_of_nat mu - word_of_int rh + word_of_nat lv" by simp
  finally show ?thesis by simp
qed

lemma pmask_rel:
  assumes d: "byte d" and L: "L < 16384" and B: "lv < 16384" and M: "mu < 16384"
    and r1: "-1 \<le> rh" and r2: "rh < int mu"
  shows "pmask d (word_of_nat L) (word_of_nat mu) (word_of_int rh) (word_of_nat lv)
       = (if d \<noteq> 0 \<and> L < nat (int mu - rh) + lv then -1 else 0)"
proof -
  have dx: "nat (int mu - rh) + lv < 32768" using r1 M B by simp
  have Lx: "L < 32768" using L by simp
  show ?thesis
    unfolding pmask_def degx_word[OF r1 r2] dm_mask[OF d] grow_mask[OF Lx dx]
    by simp
qed
lemma w16_le: "i < 65536 \<Longrightarrow> j < 65536 \<Longrightarrow> (word_of_nat i \<le> (word_of_nat j :: 16 word)) \<longleftrightarrow> i \<le> j"
  by (simp add: word_le_nat_alt unat_of_nat)

lemma w16_less: "i < 65536 \<Longrightarrow> j < 65536 \<Longrightarrow> (word_of_nat i < (word_of_nat j :: 16 word)) \<longleftrightarrow> i < j"
  by (simp add: word_less_nat_alt unat_of_nat)

lemma w16_suc: "(word_of_nat mu + 1 :: 16 word) = word_of_nat (Suc mu)" by simp

lemma gf8_minus: "(a :: gf8) - b = a + b"
  by transfer simp

lemma sig_rel:
  assumes T: "T \<le> 32" and mu: "mu < 2 * T"
    and B: "\<forall>i\<le>T. byte (sgL ! i) \<and> byte (xL ! i)"
    and Sg: "\<forall>i\<le>T. g8 (sgL ! i) = coeff s i" and Xg: "\<forall>i\<le>T. g8 (xL ! i) = coeff b i"
    and b0: "coeff b 0 = 0" and bd: "\<And>i. Suc mu < i \<Longrightarrow> coeff b i = 0"
    and i: "i \<le> T"
  shows "byte (sigW T (word_of_nat mu) q sgL xL ! i)"
    and "g8 (sigW T (word_of_nat mu) q sgL xL ! i) = coeff (s - smult (g8 q) b) i"
proof -
  have nth: "sigW T (word_of_nat mu) q sgL xL ! i
      = (if 1 \<le> i \<and> i \<le> Suc mu then xor (sgL ! i) (gmw q (xL ! i)) else sgL ! i)"
  proof -
    have "(1 \<le> (word_of_nat i :: 16 word) \<and> word_of_nat i \<le> (word_of_nat mu + 1 :: 16 word)
           \<and> (word_of_nat i :: 16 word) \<le> word_of_nat T) \<longleftrightarrow> 1 \<le> i \<and> i \<le> Suc mu"
      using i T mu w16_le[of 1 i] w16_le[of i "Suc mu"] w16_le[of i T] by (simp only: w16_suc) auto
    then show ?thesis using i unfolding sigW_def by (simp del: upt_Suc)
  qed
  show "byte (sigW T (word_of_nat mu) q sgL xL ! i)"
    unfolding nth using B i by (auto intro: byte_xor byte_gmw)
  show "g8 (sigW T (word_of_nat mu) q sgL xL ! i) = coeff (s - smult (g8 q) b) i"
  proof (cases "1 \<le> i \<and> i \<le> Suc mu")
    case True then show ?thesis unfolding nth using Sg Xg i by (simp add: g8_xor g8_gmw gf8_minus mult.commute)
  next
    case False
    then have "coeff b i = 0" using b0 bd by (cases "i = 0") auto
    then show ?thesis unfolding nth using False Sg i by auto
  qed
qed

lemma and_sel:
  "xor (Bit_Operations.and (if c then -1 else 0) a) (Bit_Operations.and (Bit_Operations.not (if c then -1 else 0)) b)
   = (if c then a else (b :: 16 word))"
  by (cases c) simp_all

lemma x_rel:
  assumes B: "\<forall>i\<le>T. byte (sgL ! i) \<and> byte (xL ! i)"
    and Sg: "\<forall>i\<le>T. g8 (sgL ! i) = coeff s i" and Xg: "\<forall>i\<le>T. g8 (xL ! i) = coeff b i"
    and b0: "coeff b 0 = 0" and i: "i \<le> T"
  shows "byte (xW T (if c then -1 else 0) sgL xL ! i)"
    and "g8 (xW T (if c then -1 else 0) sgL xL ! i) = coeff (X * (if c then s else b)) i"
proof -
  have nth: "xW T (if c then -1 else 0) sgL xL ! i = (if i = 0 then xL ! 0 else if c then sgL ! (i - 1) else xL ! (i - 1))"
    using i unfolding xW_def by (cases i) (simp_all add: and_sel nth_Cons' del: upt_Suc)
  show "byte (xW T (if c then -1 else 0) sgL xL ! i)" unfolding nth using B i by auto
  show "g8 (xW T (if c then -1 else 0) sgL xL ! i) = coeff (X * (if c then s else b)) i"
    unfolding nth X_mult using Sg Xg b0 i by (cases i) auto
qed

lemma g8_foldl_xor:
  "g8 (foldl xor z ws) = g8 z + sum_list (map g8 ws)"
  by (induction ws arbitrary: z) (simp_all add: g8_xor add.assoc)

lemma byte_foldl_xor:
  "byte z \<Longrightarrow> \<forall>w\<in>set ws. byte w \<Longrightarrow> byte (foldl xor z ws)"
  by (induction ws arbitrary: z) (simp_all add: byte_xor)

lemma dm_rel:
  assumes T: "T \<le> 32" and mu: "Suc mu < 2 * T" and ls: "length synL = 2 * T"
    and SY: "\<forall>i<2 * T. byte (synL ! i) \<and> g8 (synL ! i) = S i"
    and Sg: "\<forall>i\<le>T. byte (sL ! i) \<and> g8 (sL ! i) = coeff s i"
    and s0: "coeff s 0 = 1" and dg: "degree s \<le> L" and LT: "L \<le> T" and Lm: "L \<le> Suc mu"
  shows "byte (dmW T synL (word_of_nat mu) sL d)"
    and "g8 (dmW T synL (word_of_nat mu) sL d) = disc S s L (Suc mu)"
proof -
  define g where "g l = (if l \<le> Suc mu then coeff s l * S (Suc mu - l) else 0)" for l
  define F where "F i = (if i \<le> Suc mu then gmw (sL ! i) (synL ! (Suc mu - i)) else 0)" for i
  have c: "word_of_nat mu + 1 < 2 * (word_of_nat T :: 16 word)"
    using mu T w16_less[of "Suc mu" "2 * T"] by (simp add: add.commute)
  have z: "(synL @ [0]) ! unat (word_of_nat mu + 1 :: 16 word) = synL ! Suc mu"
  proof -
    have "unat (word_of_nat mu + 1 :: 16 word) = Suc mu"
      using mu T by (simp only: w16_suc unat_of_nat) simp
    then show ?thesis using mu ls by (simp add: nth_append)
  qed
  have m: "map (\<lambda>i. if (word_of_nat i :: 16 word) \<le> word_of_nat mu + 1
                      then gmw (sL ! i) ((synL @ [0]) ! unat (word_of_nat mu + 1 - word_of_nat i :: 16 word)) else 0)
               [1..<Suc T] = map F [1..<Suc T]"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set [1..<Suc T]"
    then have i: "1 \<le> i" "i \<le> T" by auto
    have le: "((word_of_nat i :: 16 word) \<le> word_of_nat mu + 1) \<longleftrightarrow> i \<le> Suc mu"
      using i T mu w16_le[of i "Suc mu"] by (simp add: add.commute)
    show "(if (word_of_nat i :: 16 word) \<le> word_of_nat mu + 1
            then gmw (sL ! i) ((synL @ [0]) ! unat (word_of_nat mu + 1 - word_of_nat i :: 16 word)) else 0) = F i"
    proof (cases "i \<le> Suc mu")
      case True
      have "(word_of_nat mu + 1 - word_of_nat i :: 16 word) = word_of_nat (Suc mu - i)"
        using True by (simp add: of_nat_diff)
      then have "unat (word_of_nat mu + 1 - word_of_nat i :: 16 word) = Suc mu - i"
        using mu T by (simp add: unat_of_nat)
      moreover have "Suc mu - i < 2 * T" using mu by simp
      ultimately show ?thesis using True le ls by (simp add: F_def nth_append)
    next
      case False then show ?thesis using le by (simp add: F_def)
    qed
  qed
  have dmw: "dmW T synL (word_of_nat mu) sL d = foldl xor (synL ! Suc mu) (map F [1..<Suc T])"
    unfolding dmW_def using c by (simp only: if_True z m)
  have bF: "\<forall>w\<in>set (map F [1..<Suc T]). byte w" by (auto simp: F_def byte_gmw byte_0)
  show "byte (dmW T synL (word_of_nat mu) sL d)"
    unfolding dmw by (rule byte_foldl_xor) (use SY mu bF in auto)
  have gF: "map (g8 \<circ> F) [1..<Suc T] = map g [1..<Suc T]"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set [1..<Suc T]"
    then have "i \<le> T" by auto
    then show "(g8 \<circ> F) i = g i" using Sg SY mu by (simp add: F_def g_def g8_gmw g8_0)
  qed
  have lst: "sum_list (map g [1..<Suc T]) = (\<Sum>l\<in>{1..T}. g l)"
    by (simp only: sum_set_upt_conv_sum_list_nat[symmetric] set_upt atLeastLessThanSuc_atLeastAtMost)
  have split: "(\<Sum>l\<le>T. g l) = g 0 + (\<Sum>l\<in>{1..T}. g l)"
    by (simp add: atMost_atLeast0 sum.atLeast_Suc_atMost)
  have disc: "disc S s L (Suc mu) = (\<Sum>l\<le>T. g l)"
    unfolding disc_def
  proof (rule sum.mono_neutral_cong_left)
    show "finite {..T}" by simp
    show "{..L} \<subseteq> {..T}" using LT by auto
    show "\<forall>l\<in>{..T} - {..L}. g l = 0" using dg by (auto simp: g_def coeff_eq_0)
    show "\<And>l. l \<in> {..L} \<Longrightarrow> coeff s l * S (Suc mu - l) = g l" using Lm by (simp add: g_def)
  qed
  show "g8 (dmW T synL (word_of_nat mu) sL d) = disc S s L (Suc mu)"
    unfolding dmw g8_foldl_xor map_map gF lst disc split using SY mu s0 by (simp add: g_def)
qed

definition rel :: "nat \<Rightarrow> nat \<Rightarrow> gf8 bmst \<Rightarrow> wst \<Rightarrow> bool" where
  "rel T mu st W \<longleftrightarrow> (case W of (sgL, smL, xL, dS, dSm, dSr, r, d_r, d_m) \<Rightarrow>
     length sgL = Suc T \<and> length xL = Suc T
     \<and> (\<forall>i\<le>T. byte (sgL ! i) \<and> g8 (sgL ! i) = coeff (sg st) i)
     \<and> (\<forall>i\<le>T. byte (xL ! i) \<and> g8 (xL ! i) = coeff (bb st) i)
     \<and> degree (sg st) \<le> T
     \<and> dS = word_of_nat (len st) \<and> dSr = word_of_nat (lb st) \<and> r = word_of_int (rr st)
     \<and> byte d_r \<and> g8 d_r = dr st \<and> byte d_m \<and> (mu < 2 * T \<longrightarrow> g8 d_m = dm st))"

lemma dmW_off:
  assumes a: "\<not> Suc mu < 2 * T" and m: "mu < 2 * T" and T: "T \<le> 32"
  shows "dmW T syn (word_of_nat mu) s d = d"
proof -
  have "\<not> (word_of_nat mu + 1 < 2 * (word_of_nat T :: 16 word))"
    using a m T w16_less[of "Suc mu" "2 * T"] by (simp add: add.commute)
  then show ?thesis by (simp add: dmW_def)
qed

lemma len_sigW[simp]: "length (sigW T m q a b) = Suc T" by (simp add: sigW_def del: upt_Suc)
lemma len_xW[simp]: "length (xW T p a b) = Suc T" by (simp add: xW_def)

theorem step_rel:
  fixes S :: "nat \<Rightarrow> gf8"
  assumes inv: "bm_inv S \<nu> mu st" and lam0: "coeff Lam 0 = 1" and lamgen: "\<And>N. gen S Lam \<nu> N"
    and nuT: "\<nu> \<le> T" and T: "T \<le> 32" and mu: "mu < 2 * T"
    and ls: "length synL = 2 * T" and SY: "\<forall>i<2 * T. byte (synL ! i) \<and> g8 (synL ! i) = S i"
    and R: "rel T mu st W"
  shows "rel T (Suc mu) (bm_step S mu st) (bmStepW T synL W (word_of_nat mu))"
proof -
  obtain sgL smL xL dS dSm dSr r d_r d_m where W: "W = (sgL, smL, xL, dS, dSm, dSr, r, d_r, d_m)"
    by (cases W) auto
  from R W mu have lsg: "length sgL = Suc T" and lx: "length xL = Suc T"
    and Sg: "\<forall>i\<le>T. byte (sgL ! i) \<and> g8 (sgL ! i) = coeff (sg st) i"
    and Xg: "\<forall>i\<le>T. byte (xL ! i) \<and> g8 (xL ! i) = coeff (bb st) i"
    and wS: "dS = word_of_nat (len st)" and wSr: "dSr = word_of_nat (lb st)" and wr: "r = word_of_int (rr st)"
    and bdr: "byte d_r" and gdr: "g8 d_r = dr st" and bdm: "byte d_m" and gdm: "g8 d_m = dm st"
    unfolding rel_def by auto
  from inv obtain sr where leq: "int (len st) = rr st + 1 - int (lb st)"
    and rlo: "-1 \<le> rr st" and rhi: "rr st < int mu"
    and bbe: "bb st = X ^ nat (int mu - rr st) * sr" and dsr: "degree sr \<le> lb st"
    and lnu: "len st \<le> \<nu>"
    unfolding bm_inv_def by blast
  have inv': "bm_inv S \<nu> (Suc mu) (bm_step S mu st)" by (rule bm_inv_step[OF inv lam0 lamgen])
  define degX where "degX = nat (int mu - rr st) + lb st"
  define pr where "pr = (dm st \<noteq> 0 \<and> len st < degX)"
  have sL: "len st < 16384" using lnu nuT T by simp
  have sB: "lb st < 16384" using leq rhi mu T by simp
  have sM: "mu < 16384" using mu T by simp
  have pm: "pmask d_m dS (word_of_nat mu) r dSr = (if pr then -1 else 0)"
    unfolding wS wSr wr pmask_rel[OF bdm sL sB sM rlo rhi] pr_def degX_def
    using g8_eq0[OF bdm] gdm by simp
  have q: "g8 (gmw d_m (ginvw d_r)) = dm st / dr st"
    by (simp add: g8_gmw g8_ginvw gdm gdr divide_inverse)
  have kpos: "1 \<le> nat (int mu - rr st)" using rhi by simp
  have b0: "coeff (bb st) 0 = 0" using kpos by (simp add: bbe coeff_Xpow_mult)
  have dbb: "degree (bb st) \<le> Suc mu"
  proof -
    have "degree (bb st) \<le> nat (int mu - rr st) + degree sr" unfolding bbe by (rule degree_Xpow_mult)
    also have "\<dots> \<le> Suc mu" using dsr leq rlo rhi by linarith
    finally show ?thesis .
  qed
  have bd: "\<And>i. Suc mu < i \<Longrightarrow> coeff (bb st) i = 0" using dbb by (simp add: coeff_eq_0)
  have st': "sg (bm_step S mu st) = sg st - smult (dm st / dr st) (bb st)"
    "bb (bm_step S mu st) = X * (if pr then sg st else bb st)"
    "len (bm_step S mu st) = (if pr then degX else len st)"
    "lb (bm_step S mu st) = (if pr then len st else lb st)"
    "rr (bm_step S mu st) = (if pr then int mu else rr st)"
    "dr (bm_step S mu st) = (if pr then dm st else dr st)"
    "dm (bm_step S mu st) = disc S (sg (bm_step S mu st)) (len (bm_step S mu st)) (Suc mu)"
    by (simp_all add: bm_step_def Let_def pr_def degX_def)
  from inv' have s0': "coeff (sg (bm_step S mu st)) 0 = 1"
    and dg': "degree (sg (bm_step S mu st)) \<le> len (bm_step S mu st)"
    and leq': "int (len (bm_step S mu st)) = rr (bm_step S mu st) + 1 - int (lb (bm_step S mu st))"
    and rhi': "rr (bm_step S mu st) < int (Suc mu)"
    and lnu': "len (bm_step S mu st) \<le> \<nu>"
    unfolding bm_inv_def by blast+
  define sgL' where "sgL' = sigW T (word_of_nat mu) (gmw d_m (ginvw d_r)) sgL xL"
  have Sg': "\<forall>i\<le>T. byte (sgL' ! i) \<and> g8 (sgL' ! i) = coeff (sg (bm_step S mu st)) i"
  proof (intro allI impI conjI)
    fix i assume i: "i \<le> T"
    have B: "\<forall>i\<le>T. byte (sgL ! i) \<and> byte (xL ! i)" using Sg Xg by blast
    have S1: "\<forall>i\<le>T. g8 (sgL ! i) = coeff (sg st) i" using Sg by blast
    have X1: "\<forall>i\<le>T. g8 (xL ! i) = coeff (bb st) i" using Xg by blast
    show "byte (sgL' ! i)" unfolding sgL'_def by (rule sig_rel(1)[OF T mu B S1 X1 b0 bd i])
    show "g8 (sgL' ! i) = coeff (sg (bm_step S mu st)) i"
      unfolding sgL'_def using sig_rel(2)[OF T mu B S1 X1 b0 bd i, of "gmw d_m (ginvw d_r)"] q st'(1) by simp
  qed
  have Xg': "\<forall>i\<le>T. byte (xW T (if pr then -1 else 0) sgL xL ! i)
                \<and> g8 (xW T (if pr then -1 else 0) sgL xL ! i) = coeff (bb (bm_step S mu st)) i"
  proof (intro allI impI conjI)
    fix i assume i: "i \<le> T"
    have B: "\<forall>i\<le>T. byte (sgL ! i) \<and> byte (xL ! i)" using Sg Xg by blast
    have S1: "\<forall>i\<le>T. g8 (sgL ! i) = coeff (sg st) i" using Sg by blast
    have X1: "\<forall>i\<le>T. g8 (xL ! i) = coeff (bb st) i" using Xg by blast
    show "byte (xW T (if pr then -1 else 0) sgL xL ! i)" by (rule x_rel(1)[OF B S1 X1 b0 i])
    show "g8 (xW T (if pr then -1 else 0) sgL xL ! i) = coeff (bb (bm_step S mu st)) i"
      using x_rel(2)[OF B S1 X1 b0 i, of pr] st'(2) by simp
  qed
  have LT': "len (bm_step S mu st) \<le> T" using lnu' nuT by simp
  have Lm': "len (bm_step S mu st) \<le> Suc mu" using leq' rhi' by linarith
  have dmrel: "byte (dmW T synL (word_of_nat mu) sgL' d_m)
      \<and> (Suc mu < 2 * T \<longrightarrow> g8 (dmW T synL (word_of_nat mu) sgL' d_m) = dm (bm_step S mu st))"
  proof (cases "Suc mu < 2 * T")
    case True
    show ?thesis using dm_rel[OF T True ls SY Sg' s0' dg' LT' Lm'] True st'(7) by simp
  next
    case False
    then show ?thesis using dmW_off[OF False mu T] bdm by simp
  qed
  have dX: "(word_of_nat mu - word_of_int (rr st) + word_of_nat (lb st) :: 16 word) = word_of_nat degX"
    unfolding degX_def by (rule degx_word[OF rlo rhi])
  show ?thesis
    unfolding W bmStepW_def
    apply (simp only: prod.case Let_def)
    apply (simp only: pm sgL'_def[symmetric] rel_def prod.case)
    using Sg' Xg' dmrel lsg lx LT' dg' st' wS wSr wr bdm gdm bdr gdr dX
    apply (cases pr)
     apply (simp_all add: sel_on sel_off sgL'_def)
    done
qed

lemma g8_1: "g8 1 = 1"
  by (rule Rep_gf8_inject[THEN iffD1]) (simp add: Rep_g8 one_gf8.rep_eq)

lemma byte_1: "byte 1" by (simp add: byte_def)

lemma rel_init:
  assumes T1: "1 \<le> T" and SY: "\<forall>i<2 * T. byte (synL ! i) \<and> g8 (synL ! i) = S i"
  shows "rel T 0 (bm_init S) (st0W T synL)"
proof -
  have sg: "\<forall>i\<le>T. byte ((1 # replicate T 0) ! i) \<and> g8 ((1 # replicate T (0::16 word)) ! i) = coeff (1 :: gf8 poly) i"
    by (auto simp: nth_Cons' byte_0 byte_1 g8_0 g8_1 coeff_1)
  have xx: "\<forall>i\<le>T. byte ((0 # 1 # replicate (T - 1) 0) ! i)
              \<and> g8 ((0 # 1 # replicate (T - 1) (0::16 word)) ! i) = coeff (X :: gf8 poly) i"
    using T1 by (auto simp: nth_Cons' byte_0 byte_1 g8_0 g8_1 coeff_pCons split: nat.split)
  have s0: "byte (synL ! 0) \<and> g8 (synL ! 0) = S 0" using SY T1 by auto
  show ?thesis
    unfolding rel_def st0W_def bm_init_def using sg xx s0 T1 by (simp add: byte_1 g8_1)
qed

theorem run_rel:
  fixes S :: "nat \<Rightarrow> gf8"
  assumes lam0: "coeff Lam 0 = 1" and lamgen: "\<And>N. gen S Lam \<nu> N"
    and nuT: "\<nu> \<le> T" and T1: "1 \<le> T" and T: "T \<le> 32"
    and ls: "length synL = 2 * T" and SY: "\<forall>i<2 * T. byte (synL ! i) \<and> g8 (synL ! i) = S i"
  shows "m \<le> 2 * T \<Longrightarrow> rel T m (bm_run S m) (runW T synL m)"
proof (induction m)
  case 0 then show ?case by (simp add: runW_def rel_init[OF T1 SY])
next
  case (Suc m)
  then have m: "m < 2 * T" by simp
  have inv: "bm_inv S \<nu> m (bm_run S m)" by (rule bm_inv_run[OF lam0 lamgen])
  have "rel T (Suc m) (bm_step S m (bm_run S m)) (bmStepW T synL (runW T synL m) (word_of_nat m))"
    by (rule step_rel[OF inv lam0 lamgen nuT T m ls SY Suc.IH]) (use m in simp)
  then show ?case by (simp add: runW_def)
qed

text \<open>After 2t word-level steps on the syndromes of an error with at most t nonzero positions, the sigma
  words are bytes and read as the coefficients of the error locator.\<close>

theorem runW_locator:
  fixes e :: "nat \<Rightarrow> gf8"
  assumes n: "n \<le> 255" and E: "E \<subseteq> {..<n}" and enz: "\<And>j. j \<in> E \<Longrightarrow> e j \<noteq> 0"
    and nu: "card E \<le> T" and T1: "1 \<le> T" and T: "T \<le> 32"
    and ls: "length synL = 2 * T"
    and SY: "\<forall>i<2 * T. byte (synL ! i) \<and> g8 (synL ! i) = synd alpha E e i"
  shows "length (fst (runW T synL (2 * T))) = Suc T"
    and "\<forall>i\<le>T. byte (fst (runW T synL (2 * T)) ! i)
              \<and> g8 (fst (runW T synL (2 * T)) ! i) = coeff (locator alpha E) i"
proof -
  have fin: "finite E" using E finite_subset by blast
  have R: "rel T (2 * T) (bm_run (synd alpha E e) (2 * T)) (runW T synL (2 * T))"
    by (rule run_rel[OF coeff_0_locator[OF fin] locator_gen[OF alpha_nz alpha_inj_n[OF n] E] nu T1 T ls SY]) simp
  have L: "sg (bm_run (synd alpha E e) (2 * T)) = locator alpha E" by (rule bm_correct_gf8[OF n E enz nu])
  obtain a b c d f g h k l where W: "runW T synL (2 * T) = (a, b, c, d, f, g, h, k, l)" by (cases "runW T synL (2 * T)") auto
  from R L show "length (fst (runW T synL (2 * T))) = Suc T"
    and "\<forall>i\<le>T. byte (fst (runW T synL (2 * T)) ! i)
              \<and> g8 (fst (runW T synL (2 * T)) ! i) = coeff (locator alpha E) i"
    unfolding W rel_def by auto
qed

end
