import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace AtgBrocardVariant

theorem triangular_discriminant {n k : ℕ}
    (h : n.factorial + 1 = k * (k + 1) / 2) :
    8 * n.factorial + 9 = (2 * k + 1) ^ 2 := by
  have evenProduct : (k * (k + 1)) % 2 = 0 := by
    calc
      (k * (k + 1)) % 2 = (k % 2 * ((k % 2 + 1) % 2)) % 2 := by
        rw [Nat.mul_mod k (k + 1) 2, Nat.add_mod k 1 2]
      _ = 0 := by
        have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
        rcases hcases with hr | hr <;> rw [hr]
  have hProduct : (n.factorial + 1) * 2 = k * (k + 1) := by
    rw [h]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero evenProduct)
  nlinarith only [hProduct]

theorem nonsquare_of_residue {M p a n residue : ℕ}
    (hp : p.Prime) (hp4 : p % 4 = 3) (hd : p ∣ M)
    (hra : 0 < a ∧ a < p)
    (hr : residue = n.factorial % M)
    (hc : (8 * residue + 9 + a * a) % p = 0)
    (k : ℕ) : 8 * n.factorial + 9 ≠ k ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hres : (residue : ZMod p) = (n.factorial : ZMod p) := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).2
    change residue % p = n.factorial % p
    rw [hr, Nat.mod_mod_of_dvd _ hd]
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 (Nat.dvd_of_mod_eq_zero hc)
  push_cast at hz
  rw [hres] at hz
  intro hk
  have hkz := congrArg (fun x : ℕ => (x : ZMod p)) hk
  push_cast at hkz
  rw [hkz] at hz
  have ha : (a : ZMod p) ≠ 0 := by
    intro hzero
    exact Nat.not_dvd_of_pos_of_lt hra.1 hra.2 ((ZMod.natCast_eq_zero_iff _ _).1 hzero)
  have hx : (k : ZMod p) ^ 2 = -(a : ZMod p) ^ 2 := by
    exact eq_neg_of_add_eq_zero_left (by simpa [pow_two] using hz)
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' ha hx hp4

def residueStep (M n residue : ℕ) : ℕ :=
  (residue * (n + 1)) % M

theorem residueStep_eq (M n : ℕ) :
    residueStep M n (n.factorial % M) = (n + 1).factorial % M := by
  unfold residueStep
  rw [Nat.factorial_succ, Nat.mul_comm (n + 1)]
  exact Nat.mod_mul_mod _ _ _


def sweep (M : ℕ) (primes : List ℕ) (n residue : ℕ) :
    List (ℕ × ℕ) → Option ℕ
  | [] => some residue
  | (p,a) :: rest =>
    if n == 2 || (primes.contains p && decide (0 < a ∧ a < p) &&
        (8 * residue + 9 + a * a) % p == 0) then
      sweep M primes (n + 1) (residueStep M n residue) rest
    else none

structure FiniteCertificate (M lo hi first last : ℕ) : Prop where
  endpoint : first = lo.factorial % M → last = hi.factorial % M
  exclude : first = lo.factorial % M →
    ∀ n, lo ≤ n → n < hi → n ≠ 2 → ∀ k, 8 * n.factorial + 9 ≠ k ^ 2

theorem FiniteCertificate.join {M lo mid hi first half last : ℕ}
    (left : FiniteCertificate M lo mid first half)
    (right : FiniteCertificate M mid hi half last) :
    FiniteCertificate M lo hi first last := by
  constructor
  · intro h
    exact right.endpoint (left.endpoint h)
  · intro h n hlow hhigh hne k
    by_cases hn : n < mid
    · exact left.exclude h n hlow hn hne k
    · exact right.exclude (left.endpoint h) n (Nat.le_of_not_gt hn) hhigh hne k

theorem certificate_of_sweep {M : ℕ} {primes : List ℕ}
    (valid : ∀ p ∈ primes, p.Prime ∧ p % 4 = 3 ∧ p ∣ M)
    {ws : List (ℕ × ℕ)} {n residue last : ℕ}
    (h : sweep M primes n residue ws = some last) :
    FiniteCertificate M n (n + ws.length) residue last := by
  induction ws generalizing n residue with
  | nil =>
    simp only [sweep, Option.some.injEq] at h
    subst last
    simp only [List.length_nil, Nat.add_zero]
    exact ⟨id, fun _ _ hlo hhi => False.elim ((Nat.not_lt_of_ge hlo) hhi)⟩
  | cons w rest ih =>
    obtain ⟨p,a⟩ := w
    simp only [sweep] at h
    split at h
    next hc =>
      have hrest := ih h
      have heq : n + (List.length (List.cons (p,a) rest)) = n + 1 + rest.length := by
        simp
        omega
      rw [heq]
      constructor
      · intro hr
        apply hrest.endpoint
        rw [hr, residueStep_eq]
      · intro hr i hlo hhi hne k
        rcases Nat.eq_or_lt_of_le hlo with hieq | hilt
        · subst i
          have hn : (n == 2) = false := by simp [hne]
          simp only [hn, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem,
            decide_eq_true_eq, beq_iff_eq] at hc
          obtain ⟨⟨hmem, ha⟩, hzero⟩ := hc
          obtain ⟨hp, hp4, hd⟩ := valid p hmem
          exact nonsquare_of_residue hp hp4 hd ha hr hzero k
        · exact hrest.exclude (by rw [hr, residueStep_eq]) i hilt hhi hne k
    next _ =>
      contradiction

end AtgBrocardVariant

namespace AtgBrocardVariant
private def finiteModuli : List ℕ := [90007, 90011, 90019, 90023, 90031, 90059, 90067, 90071, 90107, 90127, 90163, 90187, 90191, 90199]
private def finiteModulus : ℕ := 2319957773308849401178328601715477959726324349060494319763682786773557
private theorem finiteValid :
    ∀ p ∈ finiteModuli, p.Prime ∧ p % 4 = 3 ∧ p ∣ finiteModulus := by
  intro p hp
  simp only [finiteModuli, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by norm_num, by decide, by decide⟩

-- The modular exponentiation here proposes data. The soundness proof below
-- checks the resulting negative square witness rather than assuming the search is correct.
private def witnessPow (p base : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, exponent =>
    if exponent = 0 then 1 else
      let root := witnessPow p base fuel (exponent / 2)
      let squared := root * root % p
      if exponent % 2 = 0 then squared else (squared * base) % p

private def findWitness (ps : List ℕ) (residue : ℕ) : ℕ × ℕ :=
  match ps with
  | [] => (0, 0)
  | p :: rest =>
    let candidate := (8 * residue + 9) % p
    let a := witnessPow p (p - candidate) 22 ((p + 1) / 4)
    if a > 0 ∧ (candidate + a * a) % p = 0 then (p, a)
    else findWitness rest residue

private def findWitnesses (M : ℕ) (ps : List ℕ) (n residue : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | count + 1 =>
    (if n = 2 then (0, 0) else findWitness ps residue) ::
      findWitnesses M ps (n + 1) (residueStep M n residue) count

private theorem findWitnesses_length (M : ℕ) (ps : List ℕ) (n residue count : ℕ) :
    (findWitnesses M ps n residue count).length = count := by
  induction count generalizing n residue with
  | zero => rfl
  | succ count ih => simp [findWitnesses, ih]

private def readPrimeIndex : ℕ → ℕ → ℕ × ℕ
  | 0, encoded => (0, encoded)
  | fuel + 1, encoded =>
    if encoded % 2 = 0 then (0, encoded / 2)
    else
      let next := readPrimeIndex fuel (encoded / 2)
      (next.1 + 1, next.2)

private def indexedWitnesses (M : ℕ) (ps : List ℕ) (n residue encoded : ℕ) :
    ℕ → List (ℕ × ℕ)
  | 0 => []
  | count + 1 =>
    let next := readPrimeIndex 64 encoded
    let p := (ps[next.1]?).getD 0
    let candidate := (8 * residue + 9) % p
    let a := witnessPow p (p - candidate) 22 ((p + 1) / 4)
    (p, a) :: indexedWitnesses M ps (n + 1) (residueStep M n residue) next.2 count

private def blockData0 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 0 1 0x1c733dd297d263297d2d55d73113114fa76e52476fb62defdc342727e12e188210a0d55ce0a5518ebaafcf0661600326b529d38fb6783ef57553b00ce9f34b6a55ed09dcb76c8fac7e40fd105b20dad232a231db6eaf824670f9ea34eb6e2a556fca8e414450b6e130e6b58d651f5d7ac8a5d85ae8bb38d9a02500fcef407738f490f8f86b3add49a6e056bb898f096460856d8233100254ba0680584d31b1671d772e61d2cdcf34d54ccb9ec208decbc9e2a90b932eb11042c836aba18c9a0f8c7ed4b57aa9b469ccc535af49066df20b18482277ea39fe820f981fc35e6e03c590db9f2779d4be2321c05afd38133dfc427c5ff719dc17a2c566331676e7df 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block0 :
    FiniteCertificate finiteModulus 0 1024 1 1022199318150436321955997733378241995778428044355103517953368424438789 := by
  exact certificate_of_sweep finiteValid (ws := blockData0) (by decide +kernel)

private def blockData1 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 1024 1022199318150436321955997733378241995778428044355103517953368424438789 0x1ca1cfe5942a595e24aa57d975075ae6806105aaa3c4dbffadecfe0aacdc2f8f4057206df6490c948cb72664547523f739e90c17bba32ffdf6c78f78c14458934dd664411a80236a02757ee1ad208a12def82b29a1deee7bb79a52cf0ea4da459e14094664ae28bc9708afef93fd8a94284aa412d25fde67d6b633a291ad5cbc069c3780b8864e23f75f8b42925b34bf0df494e9cbdaf677a0854b0f7639239339780ad32216177ee1ace6c55ea586904f1649080477c9f0abccaf220bbb2db8b480006545ecec6bd703467761eb5a863e0520069a3f159b40a9ee45b316b04853d091ea18b2387ecba637ce5eaa42b2dc296b147dd02f4ef3899118a 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block1 :
    FiniteCertificate finiteModulus 1024 2048 1022199318150436321955997733378241995778428044355103517953368424438789 2177570643003891679473258975534926378890448854043966809952252861295983 := by
  exact certificate_of_sweep finiteValid (ws := blockData1) (by decide +kernel)

private def blockData2 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 2048 2177570643003891679473258975534926378890448854043966809952252861295983 0x3d8a63b121d4c381bd114cf45929a4ecbba035c1c8bd572fe2e49236434f7af0bc042211e0c82251ec6605eda3c2da86d2ca9ca3dfe1fe4a9d6559e80c9fe15cc6508e8452ee5656208ce341119ca6d46fb8aa945463245a3394142add0030047037e48ec86d678e3312636b0b3ab4f3aa76f880e9873698e79991fe2007fdd6eabeaf94227306c8fcd85f9c4fa5819c099b6c025840535f2845194492ed899cb7f54a8f7aea0026f388d25ebb1723b7ee801202fc7af2005e0d397b75bc93330bc458ab932c4d8261777e219d7cff3c39b26bd356799d2eede75f8344e613dbecf6554b6c830a2fa9aec9ed41aed3e253e6d2965987a138f713395db 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block2 :
    FiniteCertificate finiteModulus 2048 3072 2177570643003891679473258975534926378890448854043966809952252861295983 1101164625734075909496373604803911599112286675312504517564422636763345 := by
  exact certificate_of_sweep finiteValid (ws := blockData2) (by decide +kernel)

private def blockData3 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 3072 1101164625734075909496373604803911599112286675312504517564422636763345 0x3fcd3bf145a0e8370e05dea001e4b2174bf58b8ae72e4519afac7f0c432e07ce8b0a3ab809d9a63100d722e208c1e0ea7137eb71194f68c613e962f6742c9b386c2770ebc9bcc09731224777aa45aae9c617e5dc59deae702f3f3769859852875f08d21f1ea72bd3db7859467510cea5f2f0934dbbe927deffa841c3eee27499b31f5c279cf56b84b37fa9ab85c2092944b94cb5b460e5fec21356018347cf11ef41bf9b55e7181c5e6b69d711808c638d2ec86f23a6e646971f8604c6ac6e3e47c5397dc7cc16c247638a3321374f54718474b04f0106c44a0d1fdd7ebd9ecc7d7b59953548f2c9dde2961e043d0920145819a61cb5afa18f7badf2953718386 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block3 :
    FiniteCertificate finiteModulus 3072 4096 1101164625734075909496373604803911599112286675312504517564422636763345 797148853398363407285305655180449744425210654374727379409264849928774 := by
  exact certificate_of_sweep finiteValid (ws := blockData3) (by decide +kernel)

private def blockData4 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 4096 797148853398363407285305655180449744425210654374727379409264849928774 0x14a3b31660a59d8b1c0682b237a0ade81a5cc230e88442c6d0ce3750f0142ad0ac6d147e8c46d1e018293e958a14db1f35d1504cd362e6490f78ba74080be83eeb151954eb1752375b49625667a6c4d1b698af5899f6b4946f73e2462d07aa01df853beb8a3c08ab8d9a42f84b46154eaf9188a840808b7ec0e378a58150d19663b7ec41caa218a7ed55660f142a3ad8b34c98784f41513bec8c5491106b97d9a1b77705ed74751e829a6f0616450a6b8a135037b126f3713b03ab4081be364678a0f5a527a0e7186e4be3dafe971cdfaa7db14ff3ca2f423e7f50c6effa462dde038ab4fdeec9d42068a498ccce1b69f48a3ebe91f98e4 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block4 :
    FiniteCertificate finiteModulus 4096 5120 797148853398363407285305655180449744425210654374727379409264849928774 977864291731538650252079290176935109652515173358292323744605242775588 := by
  exact certificate_of_sweep finiteValid (ws := blockData4) (by decide +kernel)

private def blockData5 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 5120 977864291731538650252079290176935109652515173358292323744605242775588 0xfe9e8496063e474f1900bfa2cf1042f7355b8ef3bb3c0ebffdaa5ea9272aab192c7414f18b52dbdf8e4bc9a0a54fbdd0329c21b45f48f9379ba5cd074f443baa43d0a92d57af434f9410e08ccad6ca4ef36e414789b36db17e6c63e1e11f55e592e76994ea59eb65586f14e158f3cbe89cc9b6736437b6ea1b56655be96be33048cc3cd598c468a9b349c495cb53a323d9272662a29acf9dd88f6777ba67540096e411217b3222aad791e40924d2ea893e0bb47aa7ef8ce8d950e972686a9d94bdddf32cb41ae3bc21f90360a7a76aa157c7e5356785d8a9810d8dc272dd856fd0e0aec7143da650fa5a3071f40b9d810d5622b852539d6da2a43f699a6e9163672cb5b 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block5 :
    FiniteCertificate finiteModulus 5120 6144 977864291731538650252079290176935109652515173358292323744605242775588 1846155140848858554559074388889849253090464424601957633492430748840459 := by
  exact certificate_of_sweep finiteValid (ws := blockData5) (by decide +kernel)

private def blockData6 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 6144 1846155140848858554559074388889849253090464424601957633492430748840459 0x8348b9dbfeeeb3c4d98dbba0382515123ab0c22ab294374eea239716eb12b46a343dfb07c6e94d793ba451b3ec61cdf772174646435a11b430bad1599b2c76f9234c8d4206d876920741bc938c0bdbf5c5d192b136fbc1e653abc9ed4a435d09a78c97898873c9c3d2a60e28a9dbcace4f6ed7bcb4a1c576462c9f1deb607532d4df52c172efbe43204b4d02a6de1d28455c4538473115a9bb679dcef913301b13e9d00ffa8b2dbb8acb063735e011bd3131dc7592431560d5de45532c5db50aa8c295995dca5a6f5b7dfb20fca228e9fc8898834bfdbcde416135446d69563a1aa8c3930e6f83289616ec917663ceaac9b2cd535edac1f2fa529b96137ddd116b 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block6 :
    FiniteCertificate finiteModulus 6144 7168 1846155140848858554559074388889849253090464424601957633492430748840459 435544696668177283852674178529997288774685130161023989132759539213534 := by
  exact certificate_of_sweep finiteValid (ws := blockData6) (by decide +kernel)

private def blockData7 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 7168 435544696668177283852674178529997288774685130161023989132759539213534 0x1b17bd955d6e7ef5169e85aefaf6dea0999ee867e28766c395bdd41f3db05eb92f058e27814cd2a6fac78571c22816fe7df74ee7179ad20a762b7aad446c38b717bdeab1476c56d17c765ae7a12df06203767c4a9153bebbe35915ed8ab59396f6b8775f5a478f1cc5219319216278fb3a09a2cc13c2dea1796e6372bc27263a3f04bde1bfe748b40c6ea7bea78a44081c6b125f70bb67f5721a08e7473dd166578f09e94128c3c115090a3449f269af665cae4b66fb8f1920e0c70eb5be8f967f1e42674a0a37af1bbcf4f4e460d5bb46821ddefe5afcb06c682d6c2865790e8ce2dc05b10ccd34a6c468127bf691c47f9816133b056271133f3387d0fb89d45b63ce4ed7fa09c188 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block7 :
    FiniteCertificate finiteModulus 7168 8192 435544696668177283852674178529997288774685130161023989132759539213534 771754693311112383254690992923875583823332952034510882563084423470350 := by
  exact certificate_of_sweep finiteValid (ws := blockData7) (by decide +kernel)

private def blockData8 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 8192 771754693311112383254690992923875583823332952034510882563084423470350 0x1905f34ec9c139fbbb33d06c2da4b76de5388e3ab56b66a92c2284da05bd90f57eb1bc0975f9df41d4b4df6efc39229f904ab636404d015615b7d999ff61b5e6d2cdb271cd0aa43d300bc7d8f9dbfd5c04954d9b642b4062433621ad37982c239d53b74600e76c28c019df2f87c472175be4e2690793f54e80a4c850e06b8af3f52eb45234665f356b5d6c0d453f28355bff6810583642abf02b609f4f2b30b1b0d742eb23037dd3fadddbe727a8c36ab7de72ba7960d4af760d75c4f500a301c21782ddf1c5c3a25487cc74b5291b05f50884477cccf955cfb0a626cc2054824673b36fc8e333acb3276eddb3f9c28c7e9e6d42c4f996b6ca3af5bce02742457cfbaddc 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block8 :
    FiniteCertificate finiteModulus 8192 9216 771754693311112383254690992923875583823332952034510882563084423470350 490841754728803939449193259337462326223201877608022956443402927416842 := by
  exact certificate_of_sweep finiteValid (ws := blockData8) (by decide +kernel)

private def blockData9 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 9216 490841754728803939449193259337462326223201877608022956443402927416842 0x49a044b631c9577903cf9dd84316d66c4ebba810d7501ac91188035f8ddc7a02d4a0dc4182369f0760b65cab054e578531e97b29a32123a6983086a036248b24317f25910065569a174713bd1a18cfa78f0fe80f06822367aeafd8335e817db1524b5ba265fea0df0f62c5bf54800436482465aa201ad2914f9e7dfdd1dd97a2d2195c97e169c102308267d24e9a12d60f8df4f4777d3bbb217e6a4cc2db8b50bfd8b0021ae73a5823e9f6e77a7662db365c88041e74286227a12b16518d83bac7ba99b72c424498baf55959c4b9bb7dc3efe742fa07f55a7ec905c7fab8533e6687a7c9013c2f27449d242c7c4d612b83947f3281ad78796b 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block9 :
    FiniteCertificate finiteModulus 9216 10240 490841754728803939449193259337462326223201877608022956443402927416842 2057939495076722737244502043097330038880007559186498621981634345531483 := by
  exact certificate_of_sweep finiteValid (ws := blockData9) (by decide +kernel)

private def blockData10 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 10240 2057939495076722737244502043097330038880007559186498621981634345531483 0x20bc4a136e634d4291129e934d8fb9b0189419f737f4d24d64282a9dc6165d53b5ce94b4bd42a18b22683767e2ae15c70223c156e3f989b65ee95c9536a25b73a697929b86f546c6288f315205291d08c6ef2c44f56cda477773303d1da5aa6a83c8a9f609032e0c219a1f5d7cc85c5460f3210b636a848d145fe92a2dc02a919ae4395c3237198b68e19f30af4a38921054b610b2bf94c85115d6452abad973edd0be12924aa75757c3226e5af7baf7e97cecc67bd27ae48efc2da4805c0add52ad7f1e2ddc6f09f24b2072436a09d6b63355eea3f54e4a7ed8e8da96a44bc66697659348ce563762ace83b6a32130a6605544703b96a5e0aff 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block10 :
    FiniteCertificate finiteModulus 10240 11264 2057939495076722737244502043097330038880007559186498621981634345531483 1699058777169570576766609883903464826380329325673040546917230845096856 := by
  exact certificate_of_sweep finiteValid (ws := blockData10) (by decide +kernel)

private def blockData11 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 11264 1699058777169570576766609883903464826380329325673040546917230845096856 0x3cb3ba04c6ff4e08a4ef5876a0386a14b16db4b11d70cb01bbc5be4de29f644b2b249e0043778eb0e5260ea536454c990c2a1e67df2e518fa13d81ef89b40ae7fd717cea87369f804a43d921276f1278770cb5f3cfb3ec387d4ec112cc909e3360e41a4287f7997165ae44490c354d4504c8146c0f204e8de1ac8650dd577dd0fa47d7fc9901b8ffcd3b1ff6e80a8df14654e4af2cb21a5078f1b644e635ac1cea3cf512bca86af7dad5d17fc0329f1ee53c536d0625095f2ebccef6a4e124db1f95f4277f9bbd8ba68322fa222a5d203416f9b66e7db7ddd9bc09ffba896ed14fcacce6490f3d8d494ffb777f44f592aaeec46d8cc099dfe839aa31e28a207a246990c25 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block11 :
    FiniteCertificate finiteModulus 11264 12288 1699058777169570576766609883903464826380329325673040546917230845096856 2080495069775757860774285254370285502438646053318781105596924504716484 := by
  exact certificate_of_sweep finiteValid (ws := blockData11) (by decide +kernel)

private def blockData12 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 12288 2080495069775757860774285254370285502438646053318781105596924504716484 0xf934350b054f516eba63d4ea995255133d4bfd536cc3ec46a68c69ba514267990e848077b6bee8638c2a18ed3d4137c07f3cc46e4f3052ff7e5e3bb9642c719207f795084da144b95d94d62fe03cbacd9c37a3e001d1fee586ba7049cd9654b5d21b1c20fa4e3ed98b61bf5e46b936ef211e7dc47edc2baa6b09b3029afcacf05456fd71ce089b3dccf19517153ca9f6c83c28b52fd5ef4dd6778dc300d56037eb533a54472cda9530ea8aced1a2912a3c31d1bd58500b6ebef2be77cca29451787499444f0a97305494b0384d596a9988be1df57e28f7cdfe22c7d9f28747e7c380933ad9dc6e9c05a4140bb5bcdc6676f5ab7fc0666c35ff4c87404c1ff27bd892658b1e3 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block12 :
    FiniteCertificate finiteModulus 12288 13312 2080495069775757860774285254370285502438646053318781105596924504716484 2295363808987722559356959150205893491411695273126631045943590318172352 := by
  exact certificate_of_sweep finiteValid (ws := blockData12) (by decide +kernel)

private def blockData13 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 13312 2295363808987722559356959150205893491411695273126631045943590318172352 0x72d641002a92dff26a3da8f0ac583ef77f154dde1d05378466229a19fefc656c4bdebe1d7ad11457ae7e28f2d35894a99efd795913826b37dfbc9289730ccad55e9d223675e7e38473b8b337c6e468ef6cec5dd5bc098fb5dbe4347ef2a49cdf0d6d948dbd37bc5cceed129b9478e4ac1d5a6da1418d5ffaf20ac47a677d91ccf40aa08de6f7522125d0cecdb9949a246704e6f83522eeb46c81395df811657c7009d377ce142c03b6110431fc077f07017da64e9899d928ce44f45e1c2ac81dafa5a6ce69cb2126628dbdb1bc73608a79dbbe0741a4ee0a9111f129ebab1d927851a1a5fd7d144b715ce140d25d77cb7bc9b6bd7b07aec3f5609265eb909d3a126d4b91a54aa 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block13 :
    FiniteCertificate finiteModulus 13312 14336 2295363808987722559356959150205893491411695273126631045943590318172352 286203619109925569704613062471307534059895731187888078599250170517112 := by
  exact certificate_of_sweep finiteValid (ws := blockData13) (by decide +kernel)

private def blockData14 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 14336 286203619109925569704613062471307534059895731187888078599250170517112 0xb09935a7a5ab4e313ca6227f1616a576149e203615ef98d708a73d8594d086f4113391e491ffe50fd6198b524224dc3fc2837b53994313dff32b00d082605a4070a10de54e452abea719bf48c92e15a5feb649d6f1dba095a9216f36ad8a4f0cb9fc5be4baea7e2f94ec67be7f97bca1377087d7579420f3162a66db9849a70d3cb0849af086b26bdceeef37dcecff019ff7a677c2523e67cdb2e23699cba75375681796f226e3540cbae13c4c7c49f687e70b4c65e4bcb7202498d51ac43476a42523edd008f32fa43a099ced42917c48e065a4e93ad7aa57e62aa59e7f4a4007274230c3a76f0a60407a3d4f2bfcd7d1c5f5704949cb5be4c292f29dd986d08ab 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block14 :
    FiniteCertificate finiteModulus 14336 15360 286203619109925569704613062471307534059895731187888078599250170517112 321978824920914569293207101323668834713211896810665727981684563900580 := by
  exact certificate_of_sweep finiteValid (ws := blockData14) (by decide +kernel)

private def blockData15 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 15360 321978824920914569293207101323668834713211896810665727981684563900580 0xf145933a7fd12dbd6b9624186e194938caf2736b23e69a225c7d51b0a16d6d7ed94950a8765eeb4cf25aea59e19f9a529aebf0a78957d43e9181f7415b453e13a6b56ee4e523f458d3493f0564879853e0cb03a9b3b81702acd01b969feb17babcd61b1ceb925dcfdeaeb89b54f9359d9282bdfaf6f48b357686b405625645c820f6a5de03113ec5ccf24b3ed69935307c9e92a773753cd2702ab6da1937c2610c6e3ffeb4709c122e227ef2ef3f3e27b39b681dacbc51f27baa71485a2516571ab20c6a1f0da7aa4263e1c1934cb54591109ddaeeda7d39a567c84c1a7c59846432afbdc8d47b7291cf25ad3c646ad04b106cdb7b13266f23e222fec66e84204458cc5edf6 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block15 :
    FiniteCertificate finiteModulus 15360 16384 321978824920914569293207101323668834713211896810665727981684563900580 1204206220550995123468279393723979495451705585126660498337014487202333 := by
  exact certificate_of_sweep finiteValid (ws := blockData15) (by decide +kernel)

private def blockData16 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 16384 1204206220550995123468279393723979495451705585126660498337014487202333 0x1a8668d1b772c1b454f6812fab77aa5e1559e8bca9828d6ac95fbca381aa7b5e2017501b93b1bbc2b8ff62e136b37d0d711dd1df91e70e454284884ac399ed56a66aea9a4b18bffeef3478edac9b10328353e0b0c815c36a4f10aba28d5661b78fbd15c5e45e0a6cb71b13fd1c20bef38e7f8cbcd5c9cbfbf821d7dc699bf99d984ffd5cc6852f368477865e1f407074fca330ceb56bd12a3565ef55f8f34dd63388474f5c9e98698c358846850afccd1d673a5b29faecb91174f1c9ac4662c1245b2ad7c8f610c1a5ca55dd5477ac6d7f8420def9ed69c4d85fe1209c7f8e2456d83384795dbbaec174c08ae1e6886c04ed00d7c128675c55b41dc1af831b76fea2a4ec5b6cc 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block16 :
    FiniteCertificate finiteModulus 16384 17408 1204206220550995123468279393723979495451705585126660498337014487202333 778068755542528125227470951129141582984496404473535056840254041849245 := by
  exact certificate_of_sweep finiteValid (ws := blockData16) (by decide +kernel)

private def blockData17 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 17408 778068755542528125227470951129141582984496404473535056840254041849245 0x618a84107ccb745c7c08db75754c049e4daca624ad36e912f61fda303c0037283da6cc64b02d69baa51088cd6603ce357c7b8c075d6296b1f6815313a2be0d311f25ecdb469c5d4775b892420e797541bfe0eba1a787cc28964ce7645196d17ce90d0872bade4e3fba2312c9d47d2f2929f2bfd8be801024368ddc338e6a0467b9bf9446312ede9a7c6505207530d134aef8fef5d98dff64ad934b619273d52d208b97990661933d0ce5a488cdaac100513d6481004542fd43721782cc4a63b676103b42218a1df8d77b8454f27147311643f95d75dc8a9111fec99b877dedfbe5c9ab1a30f6ec34482dff2ae6eb73750304232df6c839399255 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block17 :
    FiniteCertificate finiteModulus 17408 18432 778068755542528125227470951129141582984496404473535056840254041849245 902501955278988643607288128018668078471498800596991909190360781446522 := by
  exact certificate_of_sweep finiteValid (ws := blockData17) (by decide +kernel)

private def blockData18 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 18432 902501955278988643607288128018668078471498800596991909190360781446522 0x3ab0fcce511b602c6298835f6311cf0b31238c31ac80d3135f457483a76dfd0c477bf8eab0dc92cfe928dc56d8a2ab061f1b42cd3f6773b85986198bb3d9db9bc8825b5c72ad8273214801250e5e41e11f590dea36997c0a797cb67a059dd4c3b1ec780b9fee194dd27c8e713715429b5a18e05bdc332a66127a779455ab94b9e2bdfaebf96f0e7c908bf3eac724c957a25037ae16b75c6f970dc1d4d16bee9432f857a7e06bf38b9b0e2fbdb6cda7f77e79d96dd6f7eed3b627527697ed4988274f5c677f8fcba3cd44f9bc2b92d099f0c2c49f4581a97e62a55414014a2c279eedefd58421b60fd9bd88a68f69c87f64926011bec542cf96f235b1fe7d0da8275cc4982592dcc9ab8 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block18 :
    FiniteCertificate finiteModulus 18432 19456 902501955278988643607288128018668078471498800596991909190360781446522 1226038420791285247902306471201591126375945152085208572231166337738128 := by
  exact certificate_of_sweep finiteValid (ws := blockData18) (by decide +kernel)

private def blockData19 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 19456 1226038420791285247902306471201591126375945152085208572231166337738128 0x87d327ba63de114b02f270b9c7a23a273d2ef31b35bb872146cf9d6e09b77ab25bde9a78f0ccf11a7fee25efaffda54ff5437c9c70bd3f641824ca859411a294157d390cc102cc9cfa40d32c04539b9906bc725c6bf3a95e4381a4f81501c1e2233c072c7d105b83e741918e476254303e1550b5f9f3e87075c541a0ef1b4fc70015e70cbf6af3c869128135952eecc82c4f5224e1f1258577d7fdd52ca45b54fa27cd38ab18dd44e9cd5c91be004cbadcfb21cbdcf04e614487a27eec904240adc6f857d45848658afe1f5b272902f8ebcfdc6ccf8f2f90e42d907e69dc70115fb53ee77bb68efe76fc1d42f84c3152d5e3b700cbc38ce2d31939431b4faa67c88 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block19 :
    FiniteCertificate finiteModulus 19456 20480 1226038420791285247902306471201591126375945152085208572231166337738128 171746376033629953119988134314585473698253929662723888398981400151110 := by
  exact certificate_of_sweep finiteValid (ws := blockData19) (by decide +kernel)

private def blockData20 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 20480 171746376033629953119988134314585473698253929662723888398981400151110 0x2d7972cc50b5de630a0e498bb422003d8e2d7e3884c3abf1a161d498447379baaf7f0e3081213f823362932459327f99b26f5250b653106d82542c39e7e2c5d4abf5835b0cdd34a1be13666b3619c10413d45aa6929ba2effdfb899f59eb23a998d31a4f518d01cea012a869785058832c4253c60756a294da514cc57f10acefdaf71b8533ece6a8fb31e6d179e4ec3aa570292beb8114eabbd0e3887edccf42376c80da65b270f8efb5b4c83dcb2a849aedb1a3c746a4f3dbfd8ce9335540d66963fb016181ceaa1c133822b2f19d773dafd33bd42dd6abe4a298a695baf7eb48006f2d1b3c07bd2975c3f29e4e9d130d1f05f3e84c2726845bcb0abae4e4 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block20 :
    FiniteCertificate finiteModulus 20480 21504 171746376033629953119988134314585473698253929662723888398981400151110 1323644301241134687009748758264252959236843230165496772692933148224636 := by
  exact certificate_of_sweep finiteValid (ws := blockData20) (by decide +kernel)

private def blockData21 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 21504 1323644301241134687009748758264252959236843230165496772692933148224636 0x1a4b7ac14c73953a6884addd1b93e20d5c0c23f6b6c189cd74452b56a4c2a872893c77704e4257b5cee54fed65d7b673934d9170737e916b6e8a5760071c0de6d583e6305bbedfc520fa5bed7981423a75872ad46c13abf86690447e27cfdde11e36cb5df026f67c15afa8af95958793374ed356b95b6d4a78c477963415445136b9877d9fa4c2a6b6456eeaaf712a090e211085fe185e0795793c672cdbec7e1db6762ae218f70ed7c9a181a4c73bf05d08a854cb8b1c3d7922cfae14930c5105fcc11ef6fe0bc7f463ac542b2616cae77bd01ff99dd5f79416149abbf89b962206c3a1d8389cbe7c78d188cabc7ae324fbe210c850b1ce85404de3771c7de74ba6221eb6 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block21 :
    FiniteCertificate finiteModulus 21504 22528 1323644301241134687009748758264252959236843230165496772692933148224636 1293870366484048757173470316107780718004661524041371535096611160675050 := by
  exact certificate_of_sweep finiteValid (ws := blockData21) (by decide +kernel)

private def blockData22 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 22528 1293870366484048757173470316107780718004661524041371535096611160675050 0x2a8a1fdaad69e02006a5897381376a50904e80e29d577a0b7496d7e2ed01228bd9025cbd396331f27e40af595d5b8350a154fd8d4e0c67f7ae2906ceda63dfc4488d76e7bcf40540d4da7e22fd229991aaf9bd00119b4d916c559abda26e812a123f83cad4ddc98c1e2c66e49b94f82175708cc7f099d747b6905f23a9be432b9fb0a4518e903ab644e9d59d12878fc05b844cde603d7893c5894b83cc81a81da723964e4971006a5e2a299d496247484d97ad9194cb1b7f90dcb8f28d1bd439400a9cd07f2068b8ce3dc4eeb7d813d5ddd2f9f76821feb8f207ba9a0fbb9be05f98f638c6ee49a7ad1a85d5fceee048c424ba4f51c38cc73c13c988 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block22 :
    FiniteCertificate finiteModulus 22528 23552 1293870366484048757173470316107780718004661524041371535096611160675050 1908701671235727631883427055133421487218862122055904254347683682575402 := by
  exact certificate_of_sweep finiteValid (ws := blockData22) (by decide +kernel)

private def blockData23 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 23552 1908701671235727631883427055133421487218862122055904254347683682575402 0x55b2c00e8aa9ad981c604a20ec9997a1a9c5f2e90fbd6be25d97ba9472bb20cadb1c47c940378521c3b799a931f9d0f4beaec5b104b84902f89469925d3e7c8867de452fa753f1e41ad9a0906d6202cb7caa9c3b92104e47b3b6f7ccbc975255857f2dae144ae5a6c6687cc1cd67467e189a6454fdf4118ccc6b1f94c842f711bc18ea05eefdabdf2442e769adf9f5703d359f8f762041af1d8e0ab0e2f95be382e2a25ef1c285d238a7ea02b7c23c33aab0d9294f39127d6e0681a9abd974581c25aefa033b230effb0468803907ff65f3aae57f52cf00a52893fb193480c90f30da303678f3d03239b31eeb4dfbaa008e08041eff2bcab257a870f7bf64 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block23 :
    FiniteCertificate finiteModulus 23552 24576 1908701671235727631883427055133421487218862122055904254347683682575402 226755558987291927747486082295610391626995767403586126475865981292093 := by
  exact certificate_of_sweep finiteValid (ws := blockData23) (by decide +kernel)

private def blockData24 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 24576 226755558987291927747486082295610391626995767403586126475865981292093 0x3f6685e5c125a9aa8f508624c7917972f72fe37b5b9b0ad1991d6ff900637b595e9db344b71f230da70d78ccc4a4f89c8554de9903f986f300fe6f3868cbabc4176c6f5c7d683119f9a67213505390599910b2bcd7334d5cd62f705a5dcdf2c0879db2c2f2623e2085e43798f43e8a8b383098e1de78289c86411c65d93ca1f2b33157ea22c7bb64a04d33b614c545adfa68116f2276a3349a39d12a82a7c77875021b5e990f5dfea6d80141737b3846d8d9d5618abc8bb0ca18ced838b08a2294276ebf2fc42eee7b9f3074f14796e1e6264342710df0f13f49fb410c722d7179524cefd278535ab118a2ca0d233bcfca9c5b6b69ae0c418926414a5c 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block24 :
    FiniteCertificate finiteModulus 24576 25600 226755558987291927747486082295610391626995767403586126475865981292093 877334783963178060814016642685693967353810510650250023867933218338481 := by
  exact certificate_of_sweep finiteValid (ws := blockData24) (by decide +kernel)

private def blockData25 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 25600 877334783963178060814016642685693967353810510650250023867933218338481 0x3b24f147e510fa9cbbdde0ff68d9a35c61f4fc8ae52cd6e13053828a44c51fe29fb5650bbe746d3b712dcd0d05cab6e7d8d172eb478693d0042951ae37180fcd0610ed7bfec21e2bbad277fa794307aeb159230a58f3ad0438b2f9897e87823deee03912f1140e4bfc15a854b26344b891e8b36729e9a8d116b0fe6d4f370356414af43a8da04c8a8301cdfdf3d11f5b9d6325ad6fc48b608dee018584ee7d6755d71c044703630c31a215fc6f96f96f97f97f2014b2d3228de379390177a49decfa05f9eaaf29c510518d3eef921112ff16244ce962e28324ef9f8ab0480bbc56669ff72d77b4d7a36483284ee851b87bbc257d49d5ac864b343b830f1fa1d1c5d0 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block25 :
    FiniteCertificate finiteModulus 25600 26624 877334783963178060814016642685693967353810510650250023867933218338481 638556680385848563435864271889715056980842426418485210819763446113461 := by
  exact certificate_of_sweep finiteValid (ws := blockData25) (by decide +kernel)

private def blockData26 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 26624 638556680385848563435864271889715056980842426418485210819763446113461 0x79d35fb169c90af272577e6966bc7bc999caa680aaddf9ee18703ad5fcc6014fd25b663c7180154da6749c7b23fb08179b877e519e33d4946702b0a0146ae677c91e62171e55405eee5ea3719228305e8123317d794f4902b6f0a8622a5cf33ed15cbee6134d2041194b5dfed03d474544567f03c447e73b68225c9203809254c0a04d7669348b862ac6b436a9a7983d3651561c36f8bb6f456e50ecd192640efcfa3cf0bfed65ebebb28e86d420e59923e4d526acb2b34e5c9b06db2a11b1e1f12413ccc1d0cbb46384aaf88a88994d104234c9e6df317bd433ce7bd22da78c810825a5201713a790d77a4f05be79d0f5c8aa0aad996eccc1ef3da 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block26 :
    FiniteCertificate finiteModulus 26624 27648 638556680385848563435864271889715056980842426418485210819763446113461 425606463107354893148409031321227407818117141891390019531105106384642 := by
  exact certificate_of_sweep finiteValid (ws := blockData26) (by decide +kernel)

private def blockData27 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 27648 425606463107354893148409031321227407818117141891390019531105106384642 0x66793e0788868206d06502ec6530f7af5e1acbf1d491fc2b950340cebe1bd91f981a8dd1b8f298593dfac11b3df3731d1f17d55eae073d47bdb166003ea379f957add7c9a079dd5b8923c712c9aa7af426654c8befda30f3ae97fc4a892f5dbcacc8bbce7d251c621db1416b806d34e0ff12bc5d6db6afe0670c53e301816e584f5bed7a81a6aff70de91a4cfdfd4ed86c1e51cedae8ce3c76f8c8e4df8d3427ce2d49d769f445d96f42d53129a4eaccffe335c2307cd7124c5dc0627933fb2b655901205b7e84a159f1c51526d8de509c3d6acb47df2e45e2255ad54cd25e72196fb8f37dba3b502bf45843efeb5a6786e3f3598534bb5e6e38064b3ab042e95b19a87ee9056357604647 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block27 :
    FiniteCertificate finiteModulus 27648 28672 425606463107354893148409031321227407818117141891390019531105106384642 1819367843259483862870051997012481282228067841977417269108980010319941 := by
  exact certificate_of_sweep finiteValid (ws := blockData27) (by decide +kernel)

private def blockData28 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 28672 1819367843259483862870051997012481282228067841977417269108980010319941 0x2078f6a87e45e2e1052259141c89eeeb56c48e2df2fe1921c1bbd93486dcb5a0075f440f07cc967947001d0ab50b843dcfec9e1e0a1156ed5bac4db31936e755b9ae5de967b6291eeb0db6edac9d6d02a91bf2e04a77a36c6d5a00642a7c507a82331f7aeb4089717893b7535efa1f8392c5f36a1cf44bae7225a3336aaa3dab6915f1ae5c93b519cace1ce242186b31a1750bdf6d5aee3e9e1154e629ac7d2caa076a7e5ac53d35be716856ce249a081a5927eb8e65fc2ed194e8b80b69eb00c976ad4244dbaed3acd58844f196844e8071a9042f0af85bc3f2b5f1cf5337112743d092ab19c882d555e68bd74239cd819111a5f89f96fdbd70a584b22 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block28 :
    FiniteCertificate finiteModulus 28672 29696 1819367843259483862870051997012481282228067841977417269108980010319941 1034597652451417371851435046648424035650061500436553088149673998338595 := by
  exact certificate_of_sweep finiteValid (ws := blockData28) (by decide +kernel)

private def blockData29 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 29696 1034597652451417371851435046648424035650061500436553088149673998338595 0x686a00bfccfdcf6195cd1751d1bb631d8d3f2253f490529d96462b855cc8ae54bf73f65fed582f6f8070561d1dd9d8379a7b0c7d0c8b065e8fda02cb66483235182cf0eb33f484988e951f2518a0f6555ecb62a81fed710715429bb22a54230b3e2e75bae08fcadd073eb112a99818edaa967d20a8fb661173b4d14a3d5809f4488ecd44dc23cd69a28a6f3a54d87c47aebd74cc1db1790ae27c203984a3f72e093a5f2ccfa576fe5637afca13422fcf653ab6421f2b662ce134e0e608eef1792cbf406e901636293a1c13b6eb39b3a4dd7f69dd9fd4ae0e5051120ab6bcd787248982a02dca4e4efc039752534f298312c6f15b81f3684358682cb835fdda 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block29 :
    FiniteCertificate finiteModulus 29696 30720 1034597652451417371851435046648424035650061500436553088149673998338595 165703075818833080295653580320994457858990381112597233386268215914005 := by
  exact certificate_of_sweep finiteValid (ws := blockData29) (by decide +kernel)

private def blockData30 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 30720 165703075818833080295653580320994457858990381112597233386268215914005 0x163440e58944eb6d6c00432fb3a05fc63aa06d4c2a372378e1920b3c60d1c5dbe5908789de908953821fe702877bbd0cd978656c08ecc6b34eb0da7d88c9efda4a11c965ffb062f39e5c14e8d90230ee7208fbf8bbffb6ca1cc8e983be7e2986782d414b5ad2f381f6bff57f3fd51a154e95c85435eabc51e9fa7c30bfc93b54e502a605a95326868e3c3dd86403ce630b661bbfdb4ffa323e3b93c7d67114d6ff59fa2ccee212566d936d4d376e344be08b05d8ee2a4d5e76beba6f19ff93caf5206f6986b8c0b1ed755c98289214b5f0e7e33fe300dc0151f200e57374e05576b6eee7333586a8f07be1a3930e53a298e5ac431292a1ac14605bfd084b96cc928dc26 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block30 :
    FiniteCertificate finiteModulus 30720 31744 165703075818833080295653580320994457858990381112597233386268215914005 25817192426472326634692245595904101479095306425946078902160497861319 := by
  exact certificate_of_sweep finiteValid (ws := blockData30) (by decide +kernel)

private def blockData31 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 31744 25817192426472326634692245595904101479095306425946078902160497861319 0x2b4d4fe7b91d8997a9d1f51f567465b33ace0a89ec7a121a01655ca79cb8c287648ea2e0758bf9eeb843e1240c5781b13bfca8a7748fe7615e15387febf3e6d8c64665bd5e9c915f38b1b1897de4c3bdcb2aa884f8f21dbad53f5aa4ffa48b8ae05e3986c8f463dcb463e4e3c201ea489a4bbf92c0564a1f07dbc11efe0e51f13f519b268a9ce9a2753819f7d5c82fd5470977e45c6d9e23c7427761e65604da6d6ca4eae96f33183ff9899e5a766082f64ef679d5e6f8eeab927fdf64174fb2e32ea1fc68b83d6d5f43e6e41c79b117e378a5598a1cf1b64c2727990a8a92d53a7daa1fd40e56148e6da50e7bbde8db53677175b14d7625f344f2808492dd71c798117043e1ae664cd10 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block31 :
    FiniteCertificate finiteModulus 31744 32768 25817192426472326634692245595904101479095306425946078902160497861319 1384810416045035419712217775630218958827304977140634832623588280548253 := by
  exact certificate_of_sweep finiteValid (ws := blockData31) (by decide +kernel)

private def blockData32 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 32768 1384810416045035419712217775630218958827304977140634832623588280548253 0xa0825dcf39b77ea2dc6fd49e56bf81d1466334474607c759f7483a8ce610cdc7a18764787b72da61ace06ba6f91e585d9b86544f971fff6fb4131b063e40e1ab15926cb85c0f6ae1c0aaa4c1f1e9276dc581cd8c0f366169199b8e283ce6048d7b651e5486af30ebe0dae813843d511054153aa59f667f831f70301bf69148ec7b50a5632e9ab781875aa7b86d0963af55659f2f7cbec1edca0da19e04b48ece3d298a7f1d64ac26491e38d8149c94443cc509fd7a5c5b96dd253a36e42a75fc13f81f3e151f77dbbbcef7d63b1e2b8c33c07da01484f77b3720100c94c3e52562f923aa1af675d63eb0c04b0a6dea16415524a3a2adf7b18d0c3c6287908e 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block32 :
    FiniteCertificate finiteModulus 32768 33792 1384810416045035419712217775630218958827304977140634832623588280548253 876723689661398147582148409975690380537516484856205226138951972886655 := by
  exact certificate_of_sweep finiteValid (ws := blockData32) (by decide +kernel)

private def blockData33 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 33792 876723689661398147582148409975690380537516484856205226138951972886655 0xac0fa195235e7017779c91272dc943ed8efce65adfe4f0f42e9f478a76412ff7d21d1f533b9f0acad39b1c58f91c2dd87868b271112da3fcf4cb62a3821f20249811826764706079a19b3d869381b937db6b2ea202e3c05443c348dd2525c048f8d8f9ed54093401505fb24b4cb0a1708b367f597a719f0df0e4cc42cc54ccf204270a2c46d5211bab9dd748f83417cd573f0799a291b268b69586ba22670b216723ca1628139cf326c1914baf16ff554c1a1914a82e313c1e74402ba25d8ca44080c62012cf6e72e38e4cd23043dff6059cd480c66b33c8553a1f375ee696878798dd04becdb719b3a53bb3e2bd46eacb71295dc2bc5aa 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block33 :
    FiniteCertificate finiteModulus 33792 34816 876723689661398147582148409975690380537516484856205226138951972886655 299230543476140449650053437987024874845390003664696711233481528922014 := by
  exact certificate_of_sweep finiteValid (ws := blockData33) (by decide +kernel)

private def blockData34 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 34816 299230543476140449650053437987024874845390003664696711233481528922014 0x3340ba2e106cf4273fc94d5cf9bf0e216b5f6422f2b0c6ef5dfacaa3aa52007932efe27e244b23685fef8852aa4f2f743ade8defcc074669760828fc4d28f863f9aa17dc0f5d2fd924f30aa14a8a398ec59dca55ab95c461b8c66ed77a5bfd41108bae24afcb96f91d8f2fd61273354de62026d32983899e3f73ab7e7ec662d050021419e0b36cf96db55bb68bf35596c82fa2b477a842fbd203ed8d3f4810388bd06fef2510cfd4a6a1ee7e419bdf20c657170a97c6b7f392eae92e0056a3d4b9cfc780d38910cd59b43befcf596ebc81f24ce07e6791302b3932fa0d00676ad1fd59a0a47f2e4d7b105816a692f94276d87323aee89b06083f5b9b8d68f2a37f6963f02b2e3 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block34 :
    FiniteCertificate finiteModulus 34816 35840 299230543476140449650053437987024874845390003664696711233481528922014 645822520839345275126815927263445377828444855929994821782029072153401 := by
  exact certificate_of_sweep finiteValid (ws := blockData34) (by decide +kernel)

private def blockData35 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 35840 645822520839345275126815927263445377828444855929994821782029072153401 0x28dbf7ed2476b59f856508b7968006502f1eda2bb8c6afd270a8ef1a1ba39322c490481c843a702e1a5ea27a74d9a87c31a6cc2cfa2a0cf114e816f4d7ed6890003712a42660a84eaa038fb4aff5e298567e2a5e81a4b14db23723342e9c41c079b2868731ffa8abc3f7f10c0f1e9077e61341878fd217478b1ca0bd9baf719201e30ca3902565bc20fff3ce258663e4ed83126974bf205341aa70dec0c15f93b7035f23593a2bea22189d6b0cf2c425e9a4de90895d880a7d5492f6b09f70de020b69c4f24e9e6b306b215d9948cf1bfad8a71a610d42c05109f68210b3d007c61d5bcff5ec532e4fa266a53f07259b6c4e73844e34b 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block35 :
    FiniteCertificate finiteModulus 35840 36864 645822520839345275126815927263445377828444855929994821782029072153401 912384987067882987254939868018986192788053378557737895728771237789023 := by
  exact certificate_of_sweep finiteValid (ws := blockData35) (by decide +kernel)

private def blockData36 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 36864 912384987067882987254939868018986192788053378557737895728771237789023 0x111f250d6437561f99eb872dc2849c8d67fe1d1247f580737a124928172edff512c63ad4a6b03bfd1df7fce1a6c5eb92668748f8563c40f4caa6e9ff8160923848397a7ca8e4e60a5ee0a0c651ba438b096244bb0ae3dafd7622327cc4f6e4b6ba450e1a39809fd926d6ef1609e2f6ddc02806fe9f54224eaf9c574b159a05e989847b8094423737126abb9e388a8ffda944775c83486df0a4f0f13c43600040606fe10f961ed8be91e9e4bab8bcde3c87c3d22aa101a100ef745ac518eda056dd7d68bc369d8a48e62fcfe72d26c75308b18fc19043ffec08100e2f9417516443de31a4b9ceebb7f82d1f8694dab182f26bc5b3a3f067c6f93526246b 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block36 :
    FiniteCertificate finiteModulus 36864 37888 912384987067882987254939868018986192788053378557737895728771237789023 2149527994513303569850609824661629555843479401334745451060204583240655 := by
  exact certificate_of_sweep finiteValid (ws := blockData36) (by decide +kernel)

private def blockData37 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 37888 2149527994513303569850609824661629555843479401334745451060204583240655 0x2c6a6db53ce8b4300249f160d0f5f03069fe67c114149aae272a72b97f211ce405377a3e3b2ca5a06872f0daa9fa278a7ddfe77ea689563ce18e11cc72ec5eaf47831e48d3bbba98e2b29aa3aefe156403de881f906b48fc986b3744fc7e34792d05952effdf9ae914acb0f69c0f81ed8550e56125481a69cffed854d740492be64537e54a2b28d63841a463d3d0a89b98256ee8d685cb22be0936d3254a65cc48eb1173fca76de5333810fc21b4a13e51bfe9163eb88ef79492c3f6dd82d13a2129ecf7bc5f4f967fda9a0cf7c263c3a05b60949af5d198ae048c5fb84378e6af6e102e0f6b8a2dd7df674c6546a097b2715adf93d9ea94e0e343865c7cef47c492e167d 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block37 :
    FiniteCertificate finiteModulus 37888 38912 2149527994513303569850609824661629555843479401334745451060204583240655 2234685453585517650198634363232114352823290851116629240628879344798737 := by
  exact certificate_of_sweep finiteValid (ws := blockData37) (by decide +kernel)

private def blockData38 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 38912 2234685453585517650198634363232114352823290851116629240628879344798737 0x113ce5ff74862e043c4d94f0ded2ce53e09baf7b0655ea0632143da94a268ab1eb9dca03b00c8804b870a5f2525f51b16a401c7493c7271339d200e6c8300e3f45efab199ecf6f2299887e290200f6b78cfeaf66ecf8597c2db8eb49853b657bad049eb0918975467d4dde5348dadec33110726eff1b05c598a01c389dd4bbafda5b8492edcdad38bd3e6f5f8b80d4f47181a6060155ce157ef2a2fe57ea853f580fd40c4087bdc71df6ab95bc10792bc51520bee568e879f9bec5ca202b98f2a29a7dd1a6f92fa6c7ce31f738686946bfaaed4a9ba1cb5de8c8d7413f25ea0575db18e20e6e2617ab80a7a93089583c49e4814eea1a7af8291bd8b7fa81693e50 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block38 :
    FiniteCertificate finiteModulus 38912 39936 2234685453585517650198634363232114352823290851116629240628879344798737 2206907429985404895637248167547434304544004198690457320663519783880591 := by
  exact certificate_of_sweep finiteValid (ws := blockData38) (by decide +kernel)

private def blockData39 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 39936 2206907429985404895637248167547434304544004198690457320663519783880591 0x464215b73668e912910ff5ab75efe616643ef344a79114e75b5d4f1d3ab1daec3638d6e8a5a80eeb73248feb0e0a3a4dbed22c7716da242f556b6fe79cfdc4201f9fb36a64e760c23df947642f61045d44d4a766e1aa23a61b789e9df362d31eb94390166302d9a0ef463b4b4cd630a4ca809a8aa09d093cdd503d21ded0b60f8a72f353847eacf8108990bf1d65fc8bc5ea16c90a94a0080b38cc39d0c8fc654f87760e332332dc87b325f5fc20b89de443c1a477dbfa12f615a2afed7f26b1d453f3f2ed54024dc3e9a5d0c199fd484f0cdd25419468c2982ed8e706b58c7f4bb6ccbb4b5ee98228015fba972ed8c4ddd3bf37e13d5cd6e7f5289762d2d451a6c3 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block39 :
    FiniteCertificate finiteModulus 39936 40960 2206907429985404895637248167547434304544004198690457320663519783880591 1507017882882177997584440508060425739639915363107544542057684939647608 := by
  exact certificate_of_sweep finiteValid (ws := blockData39) (by decide +kernel)

private def blockData40 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 40960 1507017882882177997584440508060425739639915363107544542057684939647608 0x1b70f33fcc0200157c17a7ffd753b0d8a436ed679f6ccb3d118d6859ce9670997d8f7de5faa8c355af2c56c3c00ee5d445adef73295a432c23b03e5bda1d61cc6b15653b98274318eb2cea94bb2a35a118a9046703840d297b307ad5362453ebc68c755b8f6992eddb2774178d07b3d5e81b2dd8b8423576c4c6ff8c6b5b456383187ce3cb38faefd6ef3e2fc6265cc8a9a2b93e481b66e6e4d0399c880694cac1c63c5d3a3d865303e22d72f58a7532b4bc36e930d6b8a47e21c533ce710b326250378b52d0f6dd71f433498a785873210804c9d4b146d9c2547e5bc49074b666581662f5e83b8d2fc50536cc2e883643c1834dbef156c9cf0896288c8c5 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block40 :
    FiniteCertificate finiteModulus 40960 41984 1507017882882177997584440508060425739639915363107544542057684939647608 221467348576209784017921817567186563953724518961033988407584822378206 := by
  exact certificate_of_sweep finiteValid (ws := blockData40) (by decide +kernel)

private def blockData41 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 41984 221467348576209784017921817567186563953724518961033988407584822378206 0xab837e77ddb064bf5c349044701fd386c3bbf6f20dee68d850914a9220a97e20665792b02915c8e97d0ecc019962e03587700d3dc54754e420ca1af4c061741a5303b2104b50afcb2c4d0a840c54da2064be5bf7b72b239038e25022bc05acfd0a2cbd686c74347c7576a85d776ab780123c25f0af01e1c2bd779945246f0b62401939102d0fd274419806ef36b5d847c6676f45cd26a477b6df4a00d51c17f4f4979216f25475d9523880374b14ea66a780050c1be46e96d73b2e3d7ccf287df61672e381e605d2f6657c1765f9fca6589429a72c9145507277faed066f4956efaa982830d6ac2b9548c3329e590432606321c6 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block41 :
    FiniteCertificate finiteModulus 41984 43008 221467348576209784017921817567186563953724518961033988407584822378206 1637869227789529348248799555669234853874540461980333910464816959607799 := by
  exact certificate_of_sweep finiteValid (ws := blockData41) (by decide +kernel)

private def blockData42 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 43008 1637869227789529348248799555669234853874540461980333910464816959607799 0x3c449b883b2c377376b862ae3f587f400e30695842c8e94dc77f839ed3a09af2da30a57c67331e427f8824b644b772f29578c02a2861e6a772ffb72899e50b4c8466b4e31170314a90de6f2e30d99f6edd827e6e9ebab2f5796ee57fe40bfc2b1f9cc2a91c686781ea00743b1eb34994af04e5a73982487466639d529d9b7fef078e85bd5e7212b9ab9e3c735a96bc57a30c473e70779e9498da21c15b8f0b64e80b1766cb15db5db401389c927238699265862088fedc6f867dbdde783471187427cd15c5c109e9a8d67f85c9e410577f813c5af71a21b01ff1760922ecebc4ee7ae9171e3f4e98c48c82a33fbff28b85848bd8af469744b77d5d998ae42ac8fd90a 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block42 :
    FiniteCertificate finiteModulus 43008 44032 1637869227789529348248799555669234853874540461980333910464816959607799 348653941641592661381888132020381592335401564758187721200941991990214 := by
  exact certificate_of_sweep finiteValid (ws := blockData42) (by decide +kernel)

private def blockData43 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 44032 348653941641592661381888132020381592335401564758187721200941991990214 0x65428f7725b262a9e6527f623629d89c631b8af4f0c6ceeaea161522c393e01ccd0b839fac21f826db88efe41eac90400948e9aebf5ad23fadfd98d9dd72a52d507f5c81ee68bb9f2d6eff641232e1816ea744aafa52e05092f86413612ac24aaa2277e375c6c4188669931b43a47177221673698101bc19c07401ae2393dc75b463f69a6760a10b4cda289a6c149122959fb845a2b3008da2ee168b1f3eb0f5430fa485d469e179b91cd886e06576fc61aab284d9e095879d076660ecf418bc702c50f2ed0975801677a82f3ea4567810f9bd61ee081f1c9b1f98830bdd49ad9b727ae26e6abc73eebb825bc5754bc5540d52455dbef48be9d3ab7 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block43 :
    FiniteCertificate finiteModulus 44032 45056 348653941641592661381888132020381592335401564758187721200941991990214 2294049751128623499324346857787244743012591492305173274623132264214267 := by
  exact certificate_of_sweep finiteValid (ws := blockData43) (by decide +kernel)

private def blockData44 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 45056 2294049751128623499324346857787244743012591492305173274623132264214267 0xbb361b7bca793308f9550b9d3fd9fe63f71978ba185fcb7eb28a696f020eb40aa6744b19182e504b7dcc0e42b809657c3db397c3dbc186d164b83d791a192730fae264a83a082e2760b8fab8c5088844820b1e7cb9942a1caa6672bf824ec878e927dc7a5bddac88a3fe4ed8841705acd6013c60f4ed0ab3c5c3fb66e785f591db8e892779dd28ae8828dc3054f70807f3acf84d12b85bcac8f1a6bbf68407291198604b07453d29e6ad2d7b89a870add5af59a74d232a9db01ed4f34fb57f4d4017ebfd1af30833de84f038f676f2ac4ee815c52a3f9c2e193faa4f2a64a3b4a3ce702dfc12c95e6b0727f69dbf19dbaaabd17e2ca9a31085f4000f350835757 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block44 :
    FiniteCertificate finiteModulus 45056 46080 2294049751128623499324346857787244743012591492305173274623132264214267 1705034004465202657063764307955993620174802167267483439769197972197766 := by
  exact certificate_of_sweep finiteValid (ws := blockData44) (by decide +kernel)

private def blockData45 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 46080 1705034004465202657063764307955993620174802167267483439769197972197766 0x23d9416af868e9f6b555b4d5d90a8e432cfee5f53d39e3f645cfa422866708ad78fce14a265d769b56f54411d14c95950d427552555be707e4e7226eff2f701df91f908a4807ffb744e6c9d3798f0c24b9636c33afd32d1b0c220ff651a3de7f57da245a5f0e357835be5612f8c984255f47c711aab0502bdc74010b441a1294b6905f6d4f41c0678c7cb11abba246cb09ebd980a31f62f7d51f0012875d8d2ca4fb9cdfab99a832ae89d72ef23dc635e6eddade33a3402b6636673e3f9081f3c7b523126f5586c03480aaff98f55e5166a7eb556512747d5d6810ad8cb576592111c15e76bdeb021482ded50f2931c39a40b1cb5764c5ffe31afe24adf5fdc1da381f6790 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block45 :
    FiniteCertificate finiteModulus 46080 47104 1705034004465202657063764307955993620174802167267483439769197972197766 1447518672773728325849843297739423107403952725524339811575398564796036 := by
  exact certificate_of_sweep finiteValid (ws := blockData45) (by decide +kernel)

private def blockData46 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 47104 1447518672773728325849843297739423107403952725524339811575398564796036 0x2a9aa35068cbd51a7a6524320a131f37c1618c5d84d4a0024e6895577910db962132208739e3cd56f40b134b9be16853b8ff75bf58b9394738ea809439308dda94848484148edf549466d5ee8f748c70cfab70a779920d41d14e94095ee1494e52a3fb3b60ed6710116be1b8df2a68fc7223e4436963730c6c9565c39bfbfbe8c5fa6162cddfff3a10e9420e449c1fa4e4c83ce69448e6a512a2ff0ae3291d5a841cb911c75ac61ddeb44c3e63265ceec18ceaceecb7ac8e3ed94b19bf039bf258c367b01e03fdb54c2e0f050a39c8a7c0bb47b500cd49d47d5d19fd3ff2fbd4fb1eb8e49ee51ccb734d517976a45abd39b8523593cc2da6acaa5aed3b4fe93b6f 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block46 :
    FiniteCertificate finiteModulus 47104 48128 1447518672773728325849843297739423107403952725524339811575398564796036 1018630569321161277676630387147805233692283284931325732511501417176233 := by
  exact certificate_of_sweep finiteValid (ws := blockData46) (by decide +kernel)

private def blockData47 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 48128 1018630569321161277676630387147805233692283284931325732511501417176233 0x208ee667b4b83479c85df112e7023a543ac11c3f40c8b6db0ecd1522bb79b842540a574d7e12ea4b96207d17059865b22e9e5ca779c25c6c6feac4297539084dde743b017d761eea6855e551f71180d0c02ca6d05d5cc2da3986f51dba80a0b9ee294c25105c891ec04f20d787d014f40bde74f8179753e75b8daa55a670e00a813c09b908dfc2e2e7c43ae65d935843dad44960f5753e1f4fbb75a27005727b00bbe9762a787234ce0e2dbf5cdd6fb7935f5f87cb7e36dafebf5267a390491e55ef8ce123387c68d7c579b574c3dca1a126973444a9e15e8b262642b1199f4826d6c407e8e40fa118717f52f5d7819aace215b31c2b84c4879a6229 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block47 :
    FiniteCertificate finiteModulus 48128 49152 1018630569321161277676630387147805233692283284931325732511501417176233 577608768665368281737717536672291353541504280410522938670497370065894 := by
  exact certificate_of_sweep finiteValid (ws := blockData47) (by decide +kernel)

private def blockData48 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 49152 577608768665368281737717536672291353541504280410522938670497370065894 0x3a48ed88ae32633b1cadd1e5113b8a1ab8fabefe2b7b778ba3915789ad4a45a1f1d9ecdf45da5f739cdca77625ec325dba7d56e34b553b079c3556abce4a15bdc41b6ccbdb4586de66b5ddc7d1b4829005d4b81015fc80b68e5d315b1ac4f9211439b14d8eaa55cb5602a17d38b894663ae132bc03f1e9593a3eff8b1a6a15738163393bee72366c4601f0bbc821eb504bf0570e88c64081069a6e6ecd5c3f84ba0bc80a78d320f616504f2febca7f828570ce85e799d8855b20b0bb3da6c0ad7522021d3581999a0e96411f4e477b452ce10051ba76e2f40106fc18519f9a8c680de4ba92b2535846ebfc92e75288b228f2ba82a9533e74f6e881925f 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block48 :
    FiniteCertificate finiteModulus 49152 50176 577608768665368281737717536672291353541504280410522938670497370065894 1478886304929838568332453750333466164935795115580045988439202973530172 := by
  exact certificate_of_sweep finiteValid (ws := blockData48) (by decide +kernel)

private def blockData49 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 50176 1478886304929838568332453750333466164935795115580045988439202973530172 0x123f9336b06c21393751e9fe2076c2b301f0f9ad9fa408d7430ad941032a04e71349cb88a4e1fc746349300a8c13137def628136a36f1870a830ea887f0dde247670b9c352f3d43968f22eb83091d6b48d3be17b29d9b4bdb2d3a122477e831faf89d88381473b21fc3ec1ce3173d2faf72616137c52ad0e2d8f948283742755e38fb7cb13b4e3697d92390b07e2b8eed1e4d26514c6a8a56eb0bced749931a67c651c86f200eea7ee10ffa3edce47c6e3a8602478d09f979608f4f10be8611bd9aec6025580054d74c1a6f23555c0b42453c5d0a5cd2eb437f7c97a4b569322c8868f56aa2b25185ec33c85fd8b09b5a1ce15bccde09fc95cdc6571 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block49 :
    FiniteCertificate finiteModulus 50176 51200 1478886304929838568332453750333466164935795115580045988439202973530172 476426360331309761277621403444119656289810291810738725458793865726283 := by
  exact certificate_of_sweep finiteValid (ws := blockData49) (by decide +kernel)

private def blockData50 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 51200 476426360331309761277621403444119656289810291810738725458793865726283 0x20e34aec5e81a14b46932cb845b76b8e600128b9efa5485db434d8b92b4a30d818fc7872b2a6d0a6cac1b5f039b24e4a8c08b1db36821187456f6e1efd98258fe780d3ba45dfe01445cbff649ad24c0ab84513fef09fdc005a11782fd5eb75d0796279dc698b30ba6436cc24a36d23b1dda1ba14742c752a20c201805fb3b855f88f836b11a376d356a141631073f7ea905e0b8b6e50418c3a26127d60f80d556e7ab24cc78b6259456ac10b4a101a353c8520b861998b202dfae97971bad6aec471c4c2bba467560532beaeeee4ed6fc3d0e57a1af881956b8119126f8d1417413456ab5283c24901f931cdcdd238cdff59cdd190 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block50 :
    FiniteCertificate finiteModulus 51200 52224 476426360331309761277621403444119656289810291810738725458793865726283 2054455516137825475055933323783538009122933591048513470141817071387979 := by
  exact certificate_of_sweep finiteValid (ws := blockData50) (by decide +kernel)

private def blockData51 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 52224 2054455516137825475055933323783538009122933591048513470141817071387979 0x11582fc13502fe2b5258647c69e9fde692e1bd50cb3e2ab529a580cc03860139faed9f4005ba5ac427babff885d864bb9ceef93a5c0da0991ebdaae1938a107aae77b6679c9b470b728c1b2dd0d20b0211a6da4553aa7de00a4d56f3b1522a6de2f6e56b7781248718263c10c05298d4fca640103452b3ab8feb3aba4f8f8256aaf56b656951a465ffea3480207036b4f64570b81fb952f212b9b551420b23afd51aa9a0fca146c9a5f2b6f0688e76ce3bebc1e20ff5575d6a15dfcedf27bfdbdcafd0f043d4d6c4dbabf9af3d17eb6894f04fbd3366750d5d01bcdd33eea5f55e616e0f5baa57daffa1a90661f8824f00a7b6ceede577cfc17876cf4070fa56ad02637d4ebb14b 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block51 :
    FiniteCertificate finiteModulus 52224 53248 2054455516137825475055933323783538009122933591048513470141817071387979 2114763677230842664416930408051526035354655720597199588061261910437486 := by
  exact certificate_of_sweep finiteValid (ws := blockData51) (by decide +kernel)

private def blockData52 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 53248 2114763677230842664416930408051526035354655720597199588061261910437486 0x7c6cb2a797bb861c935b4154bfe00d39f0c370465f7e7f6eab3141183e226ced6aa4f538d72d995378622f706e03993708c0b0c81b30a11fdc0f4590677a99a8ad3f43adf3e7bea11a93572bed79e1fa561608fc645eaadc15688ff583c65a9e90a2617d44462197b200e1941659048aaa889609f8792712eae5cda6283e1718862034f16ce1077249a85da20d1843266824ec5994b1b2665ca19856eff4367c09a7b86292636a2f6d7ca4e1293ee6cc805f9c43aaf80ba2a964d5a91fd987e2057a1c29d46bb0029da1c71986abab8763240f95e41892e744116805d6d922b7f02ae53ccf8e2e3c99069c62400734ab4b7c4f0cd6ec 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block52 :
    FiniteCertificate finiteModulus 53248 54272 2114763677230842664416930408051526035354655720597199588061261910437486 1795669029241742416037003532126604196241352497250834539341526542839980 := by
  exact certificate_of_sweep finiteValid (ws := blockData52) (by decide +kernel)

private def blockData53 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 54272 1795669029241742416037003532126604196241352497250834539341526542839980 0x807b29e576192fd2a2aa3799d2e7cfacd76644b4f027cb77c74e41fea93c370843cec69354992852586c4c37cc7bbaf2289c3d3cf9df53130b7a39369a608646793eac12024dcb709e9101b251e4907d394112d8f60be42e84b88d69a6fd19edb36504841c01373aeaf526dcfef9ef5a6e9f2024d0b0cda866343dc4065f4d0e9310f1e4dcb6c6680bc09262494da29d704beb92e68dc8daeeee1ba33539de064c74761b2b8c35969dab2fa5cadf4006265a4e8c469a65e3757364b4c4cb755b869a634a940fd9509f6e3eee34115046cc7642d500979f4d3b9cf52b33967e11b3e562891c1ce80c52b6229f3bee81e01ad1e96967bd553739a694ac0a 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block53 :
    FiniteCertificate finiteModulus 54272 55296 1795669029241742416037003532126604196241352497250834539341526542839980 2019486267080347485086749517609308571343701414340863032516297578531152 := by
  exact certificate_of_sweep finiteValid (ws := blockData53) (by decide +kernel)

private def blockData54 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 55296 2019486267080347485086749517609308571343701414340863032516297578531152 0x52481ae64e6e2b8da10e21c4e16e354790b8e60de4834e9af5a80a2e14fed5ba8b27130e7b54df2b82d0c5dc5419d7a456ef635fb6ac277a000c1d9fab058fb468a010405220c553d6d22d078835c9da6180b1ad56105e0e0414d47ed46fcc4165db8ff60d0cd3db455433a21e8ff51ab964e322227cb788881fc28fa2fc96171408b4365fe140cffdd6972f8f5f96bad19854feb246e04829d25207a5d80c04d2bc9a536985cb558ab8b862b79a419106ddcf00acb515d603754c8f617721c91921b4ad30ff12ee323fe9fc4110e1f9d2ce617f74c95e624de82b157a72cec501ebe8bdb5b0c24cf7bdca0acfce7cc61b4f63053b04323beb 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block54 :
    FiniteCertificate finiteModulus 55296 56320 2019486267080347485086749517609308571343701414340863032516297578531152 1027657550743161765374108996816924214029322607292294316228838191133393 := by
  exact certificate_of_sweep finiteValid (ws := blockData54) (by decide +kernel)

private def blockData55 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 56320 1027657550743161765374108996816924214029322607292294316228838191133393 0xde7fbc81f0a5a204c771512c47bf33e57df79bd83c20545ab57f30c287556d324d3cae52d96e0531a65e6fb5680b99349eb511eb00bee6526995c48a722ae45d502c0427fc7d2e1cbf5fb1d95ae89836b43abd3971e6eb37ac12979aa34deb315875cf8d8c5fd597ff309acb85c45bdbad823832d6ee6a3d7fdc6ab3ee23cb3c4ae86905e8e3253de254bc91319186cd9a5ee9ecc5527ac4db8678ad0f1cf4ca6441f35383c0bf007a5d49f450f45c20d3977a49e41f596e9cb3889f13427934b3e1590c7d06f04ec5210c5f25b4ebd3ddbc49d575c5649d3038b4d4ba99879362ad6cc806b8137059f1ba5d6d7d6082df7f56a85d39fe677b07bc576242c2a71e2a9d8f48fb35d4 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block55 :
    FiniteCertificate finiteModulus 56320 57344 1027657550743161765374108996816924214029322607292294316228838191133393 1487181949122079441141834678072303055178703898783944540521358949535603 := by
  exact certificate_of_sweep finiteValid (ws := blockData55) (by decide +kernel)

private def blockData56 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 57344 1487181949122079441141834678072303055178703898783944540521358949535603 0x102fa931a74808f021b9010673087bc57a3b6baad30402efe3ae8f4dd9f576248f8e9b01798a17aa8ebb87e95cd3b8b4a3e69487717eba76e8a3b58c80a1d3a24bf441bd1231fe62ef84d07a90fd32ab343439cb52bb8eec2cd1a1146d980b933162d9cd322c292c5a4e70df1c10e0b1cd1c66f313975be85e581fbefb4a5a429ebd3b8f05ab73948aefa7bc69601acb61e7e15f5eb7170a7708582f8c5675c4de75ffd8a9a4f970805b782bd8a1a1e9d7a2d3aeaa8abf89cd03b18bfbb75894848e43a5d52647b88948dfdcd0680eec80b95805131e8def94aff19b412ec760be7a75c012e6612cba8e4237be7c055c37251cf7ceeca2d76ce769557413f38bc64b5ec 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block56 :
    FiniteCertificate finiteModulus 57344 58368 1487181949122079441141834678072303055178703898783944540521358949535603 2176472562353437616852071866733691285508178135964558680359263986476399 := by
  exact certificate_of_sweep finiteValid (ws := blockData56) (by decide +kernel)

private def blockData57 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 58368 2176472562353437616852071866733691285508178135964558680359263986476399 0x67b8258aea9543550f7a9368506348fd22da48cc9a2a5a04c680e332e5d9f4ac9f3648bebd676aa1e5998ffd30eac6309734e8cb6223b336a07e33e582bec844e77f0d92efa942778a5e0678b0a0b12e8011502490066f14c8ff26770179286ce30597c7ae761daae6c439c68b13d7c2a3e23250d48f2df3dde749a1f4f843e9e5c4af4327c20a41ea07ac365786cdd97f9d6af9712f3bb9fcee4100fc03d941363fe8fa20617f8371aed87dc741ca1257ee81e07c5cd5326cbc4d5d9dd90a330a79487c4db324c676409adf505e8143fbbbe5591eda7be96925a4f853c8c1f6ed001af1d88443232d4c91ba2fb8d201e1cac3b9cdce6b5952a690724a4 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block57 :
    FiniteCertificate finiteModulus 58368 59392 2176472562353437616852071866733691285508178135964558680359263986476399 1195582938481438465500791770542900674484194669484197598427833002068112 := by
  exact certificate_of_sweep finiteValid (ws := blockData57) (by decide +kernel)

private def blockData58 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 59392 1195582938481438465500791770542900674484194669484197598427833002068112 0x7534134ad8b1e9c9c526a3fd3f722d8456b4c020d84ab2d7df8e189d805ba610ea22f0242b89f5097c80e5069cdbfa4368a4132a8dfd1d5f2ff358de622dc2176f69e46e650bd2abf2bb1b795beb814d476e0db255d0343072a560c56ac75212f6121488992e5ce8d8e135a6842d7394646aa12f1dd3bf5476c0d68611f5c3d80fb9316fab6e674fb4993ded6cc82bcdac3ebb825dfa1c2e874070fa5957c7f0dffabe77eb557c2d9187cec20649f165bf968d5fdae86e0b3241e388df43a2e550d09a64add7bd5faf96221f7d9f39a17652d46160a771f6e19a39d1a4ef1787eed744adee2df120ea8fac450cbf94c0a4b460e23c8243b18645a1e6f479753057c6bad28f 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block58 :
    FiniteCertificate finiteModulus 59392 60416 1195582938481438465500791770542900674484194669484197598427833002068112 149594164065918312794629911381568370773399299099517952549887525082121 := by
  exact certificate_of_sweep finiteValid (ws := blockData58) (by decide +kernel)

private def blockData59 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 60416 149594164065918312794629911381568370773399299099517952549887525082121 0x417726983888667463c88a4ec6c04dd04b02cd92a0d9cbe48d36ec3cb75058bc79ecf7b04aa8b7290f27b32f8a424479224653e4d58405fe0b11eed0acea0c275e0c78f633126fde26409a407bde73b00fbd3e6e6f15b5acbf197077101b8eef9c32d86bee875b2c412e6b2e7621de1a30fa6edf0bdec74b1e923d91a5749cd1e91a2297e5c2cfebab5040bfa5e34f3cd415affc1ebb8bba6fd11016325bac3947ca8d49d21420f2adaf5b38af430604dfb4a267f347e3362c00259aee7d55ad060cf1c1f4cf00010b9189abd5d8067de033f3ab6116b73054e97a2bb38f3be73227e629ed052cbb954b85574feea0670fee27802c61b9c551155dfcc8bf6ce06 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block59 :
    FiniteCertificate finiteModulus 60416 61440 149594164065918312794629911381568370773399299099517952549887525082121 68212990915513863057431719907271677871874619367235958183613295589267 := by
  exact certificate_of_sweep finiteValid (ws := blockData59) (by decide +kernel)

private def blockData60 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 61440 68212990915513863057431719907271677871874619367235958183613295589267 0x138c1adb66455d6bbe75b50bb87b4593867eb5df500ccb7e011309dcb29d4924cf19937489c92bc2e9ac4f47a0fa2850c24e798ed1f715bbce82f1126a38283253c95b0b74878e3c0145cd633e2c49002a323310e28b67ccf935a52fb713a2773c8cd4c9e8d509e3882121e0acf1f5b2f3054abd16bf868654b0b375142071aa745fd62282dd3fd266120daea186dc0db76aff121a5d1f1983410016271cbbcf07553bfb2bb598391dd04426726017f3f51dd49d04d25dc5a336844ff3c22fc46288ee49e27f76b56e30a143be917ca8c6888459dd92d93ba11e55be4a3b4d4a28b5e4839928a0645751dedb8a1eb1ac405df28f3552590378ef 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block60 :
    FiniteCertificate finiteModulus 61440 62464 68212990915513863057431719907271677871874619367235958183613295589267 162436108139747238838362944338486900267075057699056564649776902232198 := by
  exact certificate_of_sweep finiteValid (ws := blockData60) (by decide +kernel)

private def blockData61 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 62464 162436108139747238838362944338486900267075057699056564649776902232198 0x144e8576862825333938b6b1f9d802276464e29b2a04a1d78b11ad8d0197a0f44b8576999e958778ef7937e3f3d4f354e341f5ccf26e52e35e68f36c5bb687cb56f7fd91790f47150d9bc5a9688d515d8d4e3f69f9c241b378cadc76753647aa851476ac041eebf035d05a48c6817107dfc1b0ce33be9905498fb193568e137351b11f54ea45941edb22b0b09e606d7b5e99f67b89e3e2d098ab1bffbf35f7183df256d3013ac739c080edb3e1ca2c2ebe2830d743467cad4f9230030c552fe7ae831bd9ee55aadcc8b6aebf2bb2ea494c7bc822a7a581c15a09e97d5491e2ca3dbf639e5db84f6246fea46d8c03f366d591925d049fd12119249aae50d2991910fc 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block61 :
    FiniteCertificate finiteModulus 62464 63488 162436108139747238838362944338486900267075057699056564649776902232198 19494760985128206719337399107588802605271500042634986739184938851444 := by
  exact certificate_of_sweep finiteValid (ws := blockData61) (by decide +kernel)

private def blockData62 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 63488 19494760985128206719337399107588802605271500042634986739184938851444 0x1900b6c3eaefa30da39232799931c8b9948b91806e9865e472b80e8714f027b03d413e98200b51d869136b6b07626625da33b629862c866562303101e83a6774520dd4801daf6f2ee1a2cf3bfd335ce47189b316494ad2a0a14bf8ec5378e1b44d836fd9e28bb789102d522f52d098f4676ad8323deec71d17dffc4de1c7f628457f928209a743354c38307970ab93b10ac597601215b6ac3a78cc82d343653798c6093a93113056ba7b16b0020c7c329f351b535cd785a94d1da84d4a28ca9228d666c5d116b9aacdb482d358d8c50225ee25b0267d798eaa79eb18d9acdca7877eb8520604ec0acc73b1067ff84f9d0c246a5f1 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block62 :
    FiniteCertificate finiteModulus 63488 64512 19494760985128206719337399107588802605271500042634986739184938851444 832380402474296279086885549846261829305760296555141009353959841092082 := by
  exact certificate_of_sweep finiteValid (ws := blockData62) (by decide +kernel)

private def blockData63 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 64512 832380402474296279086885549846261829305760296555141009353959841092082 0x7f204ee94f8333c4ebe57d1f86a39dd0d84ab1af883a3b91d10c253c394df1b63fef66ead738fa78b065aedf552dcd9f30b4f27d6b8648930236cbb7e6e30790099e694e3f7631ec4c9fd94cea343017592ce825938b1bf1f1c26df60ed954440d72ddf8a7a211b24dee95a7b7af55f8bd8889481e609f2daf629e6f060d29695d96895287fddf025b3b2972736904bd230331904ac5b5fa35633d4f4b5c1d736d6f569b90fe9c9dd7664d3b3213d69df16a142b5b15bc86f6dabc42723d949c46f1f44210707a12678f5d57990255d0a88550c87d3a262762786185648c3b66ab2125b892f433b571020fdeefbef694efc0d0bbdf5f73d5d314eafe4c9abc292fca74acf77232f80 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block63 :
    FiniteCertificate finiteModulus 64512 65536 832380402474296279086885549846261829305760296555141009353959841092082 160402131450411298851891921595954007197612870377683364899331504754618 := by
  exact certificate_of_sweep finiteValid (ws := blockData63) (by decide +kernel)

private def blockData64 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 65536 160402131450411298851891921595954007197612870377683364899331504754618 0x3b45eb22d5079d60d6fc55270661d0e5903ec309697b492eadfc086f88d23b693c721cd82ef6e0a22d3cefca0b60bebb9edeb3a6b614297cc18e2b33c3fedb6639957b36a43da54dbdcbf7c160767654cec68d538298200468afefae01c52c4900c421279a8e5976e54dd34126e98a4bcba3dacecc89c9e6b92f30611d4f9ff6102a57589d8730b306504a490c10c866d0721e0c9b1952c49009da0fbc0b031ca251b442d686a8e366f5e79c901f0bb72620ac6ad048a44bb7382488ba2738857c774f0b4e8581ee6ce8ead2a02b8dc6ab180dfec6146167edc3ae7c42273b9e0876178b02b214eea9ae90529a3efc4912d4dc349100 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block64 :
    FiniteCertificate finiteModulus 65536 66560 160402131450411298851891921595954007197612870377683364899331504754618 862283853834151876752612587006150521636920486049234125467579977887314 := by
  exact certificate_of_sweep finiteValid (ws := blockData64) (by decide +kernel)

private def blockData65 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 66560 862283853834151876752612587006150521636920486049234125467579977887314 0x6575e55cf9d770fffaa55258fd8301a7dee9bde221a7a306b6b3a5bb486d6db51b15ae86f8d389cf2ff6aba7b88240d5242ad1d3687b5bc5119595e716a1add31a63de0da163397b43f969c4ad2906d7ec0d6d72498fee791d4947246654d9e9f1e8c2b0d3836389db44886db0aea6223c3600ae9ce84dd319a6313dd2cfff17dc1d3188cb4e90a7a0fa390f5619e620e6c471c10d7144d8084c7a8f26e45891ac9ab02a7d598d5b36afe5288bc2a8522cc67fefae54e652e3d6f62e50b885da0688b1d0a7302b351a099914621527979e9d71074f323f2e36424868595458bae190e4227cd87331a51bc41bd204c4a7a30850d958fed66cc0ac28ed6e 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block65 :
    FiniteCertificate finiteModulus 66560 67584 862283853834151876752612587006150521636920486049234125467579977887314 340187242540133938729597603424518647078608346118031723225207441220432 := by
  exact certificate_of_sweep finiteValid (ws := blockData65) (by decide +kernel)

private def blockData66 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 67584 340187242540133938729597603424518647078608346118031723225207441220432 0x5f4f320aac23d26154637930798f1879afbcfd61a9fc565e2d72552ef47f3c82e5aaf2cd28d4bed4870e6b90b2d2cd26a44c45e6d2a0253a3a0c0daf4a4d4578155ff35827c79a2ddfcdc13b9b4c10242e4553f30d852dceff481ee753be5ee4158bdcb2b829cbb3f3af010371706bba4727af83067bdce017c949723da615da139e46de5a724025e0a81f712706bf2b2b08f47b0a8b16ac45a40805c306c9698891dfcdd680f68861641ba44b51a46f0f66c9b7100e342ec5f78881246dc9237c31bdffc9913aa29491bcf45cff48a876173b4df2472db8397f522d21b3e240d22586186afe4712ab9b0697ad8f274d47eae3a208d64e30eeb02243cd 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block66 :
    FiniteCertificate finiteModulus 67584 68608 340187242540133938729597603424518647078608346118031723225207441220432 426202525436886758078726478536672554498975726594525771483799852479855 := by
  exact certificate_of_sweep finiteValid (ws := blockData66) (by decide +kernel)

private def blockData67 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 68608 426202525436886758078726478536672554498975726594525771483799852479855 0x5eff5bf40f9c7bf5967c4531dcd20118e3b7641e50a376ec9e5f9ceb58093071aa72391be757a9932fd7cecc2a93410b274ed4691031957ff6c8a557b2275d03637df4b2e775faba0bf485118c1e9740f1f9f31822af4a25d91b45c56611ef5d9a325fb288188129cc95ff1b9bb8196d66cc8293f726168b72d3eac1ec7cf9bb8bcd97fc64db2aeab30d419c960cb5d9ad41a8b8519ecffb22d4e510d1f2502a6976974dbe93611f1b0023a6a704a987438899588c3a7ddef4f07effd58aca18bf1699e55da8afc6a9ae8210413d15dd6f85b0d8fcdb08014b3830d4520cfb11374e9bebcfae31605ee19aa80b21b832cf8465a86929df453ea9061c7597811e834b41 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block67 :
    FiniteCertificate finiteModulus 68608 69632 426202525436886758078726478536672554498975726594525771483799852479855 1225956766876625679851072310125151299544730322729915753876754241844964 := by
  exact certificate_of_sweep finiteValid (ws := blockData67) (by decide +kernel)

private def blockData68 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 69632 1225956766876625679851072310125151299544730322729915753876754241844964 0xe1b9d59248423116091a86fdab3a533ac0d1dfe71f636f29ce742ceb3df28b568f11caadfa8a57159402617a64b1ab119332fdbd9e872a5082844ff37fc095cd1c93a96cf6f2e14fddb12aeca6ecb9f22c0fb84bc30118ee9d79fcad7e31f4b50d917e346db846eca9e89923cf49d0f4e9279daec1bf3e74b5052568c781862e00bf977300072ebde82642b6957ef1c3b355f4573f124c088ed53fc37b5dec745f58603814038bffdc50bb6df036607e196d38ba3e1b29fd2ff8c8cb3c1267249435cc55cf1a4561d8265d3f86b6d6c2b44821caf949694bbb3b886c403993a111973660def92868414c075e09147740bcd3905765ced10a013fb47f69ed34fcdb99 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block68 :
    FiniteCertificate finiteModulus 69632 70656 1225956766876625679851072310125151299544730322729915753876754241844964 1998680497777796932776261637282317764098982171099085684126324458737074 := by
  exact certificate_of_sweep finiteValid (ws := blockData68) (by decide +kernel)

private def blockData69 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 70656 1998680497777796932776261637282317764098982171099085684126324458737074 0x264aa3df7702db97cca1ecc40652db48454f8e6fc1d3d90a102cd4547f8323be6236bac65cd1ee2b4e1aa55a1b630f2079d91e65e81f72fcb2cdb00a09d571860d69ce96730da840e44dda21072f5dadbd328f2580fedccff17d200c82b4320650e5fdc004d4f05fef3a9f1adf1e3bdb2eaa49ce1b0497183aeeca6c337ec9809889934d65f8307a2a8269b961d94bb6466f05aba87dc7c765e024f9a59cba993d440428409c8a0b67ffa62585b23dd2274fa05e7229547ffaf646ea366264f1d4e983d35275bc7d640abc75805a55f550e691aaa0c558f14c89e9ec0c9b70553ac005178ecd5fe429cd19f43e1c241fcdf606d963cc032106c5f748ed 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block69 :
    FiniteCertificate finiteModulus 70656 71680 1998680497777796932776261637282317764098982171099085684126324458737074 343522513641669790343533456691664159354014333231251918529749965751915 := by
  exact certificate_of_sweep finiteValid (ws := blockData69) (by decide +kernel)

private def blockData70 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 71680 343522513641669790343533456691664159354014333231251918529749965751915 0x63f5e5bc44b31a2a777003edd95a8fe3dcd5b4ce371b71b3a3ae7fd25bb8b50b04fbd0403ce91dd21dd17f93288d368e3215eb216738769e46c701f9031009c3f273cb09bb012d8d3fd6829c75d0f963be902fd84f396e9fb48dc4fd0a944bb08546b25461c3e3a3c89697d531897d9506e5a0cea21bf4f581d123b44b3357930bc463cb9e7cbfa29c4eafa474df071e1a621ec9a31129fbe4aef0f957d46d356999be1050c35da4d64327971bb82bcffd042eeca7e42ed622e521d3c550dc71218a5ac83f820d8165fd7504d4588e793277fe9db41a1e4e9799d9adf380b36ec5f29a38ef1d60dc7818a637c85ec154c84bd041ed867dfd6de813b7ef3f4f84bf453908427 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block70 :
    FiniteCertificate finiteModulus 71680 72704 343522513641669790343533456691664159354014333231251918529749965751915 646801591552438618367011680398637853460833470860364456583893351931298 := by
  exact certificate_of_sweep finiteValid (ws := blockData70) (by decide +kernel)

private def blockData71 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 72704 646801591552438618367011680398637853460833470860364456583893351931298 0xbb9d6de770ab938ea89fbb61320466b60619e35456262e3332074b51d642e73537bbab2514e0534ff69b585f00a9499d3ed3b97667d62bb980893e14cc16e0b49fc15383a0c2413e7052ad863aed674f4321f4268a486b6eb8723b8a34f9cfb8e2c9aa366e44084e4d98b563ab4e77b3097d8f24531d46871de5c57f3fbcf8b745a72c58456fe36e1ee3ef04958e7e05913f3f0fb325db1661418253de1657ff59a924ccffb520003e2bcd740ff7b2ae3adc8a0d3122d83cec6a602e60183073393ab4db5467d1b8d6cf04de9f2ba4e04220986f06a98f5e492553464fb769e3fa2d0bd4c4706899a99d6f511cf76adf18a7f73ca6ffdecb1e03c5e35e7ca177ed37b56df0c8 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block71 :
    FiniteCertificate finiteModulus 72704 73728 646801591552438618367011680398637853460833470860364456583893351931298 1547748768862285355087835331106861476610519262101373987359694732893867 := by
  exact certificate_of_sweep finiteValid (ws := blockData71) (by decide +kernel)

private def blockData72 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 73728 1547748768862285355087835331106861476610519262101373987359694732893867 0x868cff95b35bf5fdd39cc13429ed8f23d40207301ef882cd9991516585c807846a45693f3dfd209b23ad22a3419167d954135d4a1d9b6a378af8e22aa64ac3ea6a99b140a9577a523df5d3fc3d2298c2b4a51e449cdd1c8a2b957651c37fd8c5d0dccf439134da34983098e6678c6de53fef6be19c59be96e68afd42c7e1953af64350c10b30c689a2166d60f8f3e8b0a03b352dc2653fb3fbdd4ba4f12af70ea13db31ff2c690a7d62aeed20d67623c753e3e37cfdfed00fb5fe0306ee6abd77e5d4f1246b9cc50a94890c96b63e9366599e6b2f654bcb7c6e182d476745d27fc86ee20bf056b67a53c1faf221b8a65d5abaa4647fbcfe8d647a4549600a77ec9ef288b745c154 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block72 :
    FiniteCertificate finiteModulus 73728 74752 1547748768862285355087835331106861476610519262101373987359694732893867 1992091766473380399140897235703376732776588176110276614303924759296528 := by
  exact certificate_of_sweep finiteValid (ws := blockData72) (by decide +kernel)

private def blockData73 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 74752 1992091766473380399140897235703376732776588176110276614303924759296528 0x1fceba28c09c3a0c3904a15e5c5765587bdf6c618dbd222e84701b6ec93c38e3b45ea43527dff11cf43f3e5a172853859f5fc460317666dd0aee093d50f6e968f4a6ef3a3dc24a6623d31345c05f2402629ad60e4e6a4e863290438fccd887ed1a1ae065c2bede4690ce599720723d03c3366a71b594868254d208c3478d2ad6dcfb434bee9e4c82337b0210df01b650076286cb20fbf0d08854f2afd79ed4274c60adcff3156fc8a5596cab788ba744b26a498108952bac3e82b131e296890520c527e09824d4ec7d2eb5fb53694451b37586bb593587dd2b559b9a806d344b86abb7a3c4594c0513446e55ba4e3e5fac7e9f3b5f4a7e725b546 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block73 :
    FiniteCertificate finiteModulus 74752 75776 1992091766473380399140897235703376732776588176110276614303924759296528 2291165527899592252487209456762525087085363466652260284227381293765679 := by
  exact certificate_of_sweep finiteValid (ws := blockData73) (by decide +kernel)

private def blockData74 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 75776 2291165527899592252487209456762525087085363466652260284227381293765679 0x776db9b6dc45b036d2500cde0c4cc556d7d87c3799be6ac880707962f7e3c9af0a364078908f7cb1bf08ab0dd9bf5eef08e0a8ac2af361d622e0aa79cb59f10113bca061f9cae2623d681b76ad47ed0ef51856cd010ea30d8c5793ad8a6c61fe3b3958643c025f3496cb7779943ead027989c61568810fd29e8bfab016430668a47c464d7f3fd7c90e3c82803ae14d3c575183ee7cb0efb2f3fc14463fa9a5317ef2cd18a0287a748dbcd07f3518f6fff1e939db2e15e8ecef5c72eb74261fa8d1297d9db26b93c6addb2af7a529a1bb772b3f9a3c0af44bd4dda882de6d04c32254fa9657414225485626676bc9254eb72767a7127a6c3c9514b0ab8aad961907144 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block74 :
    FiniteCertificate finiteModulus 75776 76800 2291165527899592252487209456762525087085363466652260284227381293765679 2119235463833524985323913398734441773758108253233940245525696675232837 := by
  exact certificate_of_sweep finiteValid (ws := blockData74) (by decide +kernel)

private def blockData75 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 76800 2119235463833524985323913398734441773758108253233940245525696675232837 0x35fdb7972a8eb50889177c545d5d6477b312f7f99df5f71810205bac6b737940255890e1c5ca9806fa0cca3dc8bf6309958d916c9942938c242111fc703fe6e20ef71b0665aa61b3988397bf118e5b0e639b0f924a034df8a2df83bddfec686b065a6c7b8f98ebf8c5e8653ffee19db871314b776d1a51b1b9f18422fbef2285c4cf8d85727667b68c6e581121abb84da9c813979136a90e226883d31cde197de86061feb115a788ebcf6848ee3edf662bdb2454c9dcb4873031f065ab62413aa26ca4a6ee63e075c0893ccb6569b7df5d591ca8bd3551f3b75431369de6cb53fb453b42b6068f43b00d06001914d8ed37557ae0022b93515f9bbaa8394a59052 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block75 :
    FiniteCertificate finiteModulus 76800 77824 2119235463833524985323913398734441773758108253233940245525696675232837 1214178605666373391175168126095739124303788000199074450857641146380268 := by
  exact certificate_of_sweep finiteValid (ws := blockData75) (by decide +kernel)

private def blockData76 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 77824 1214178605666373391175168126095739124303788000199074450857641146380268 0x26128bffa9222600fc7e2edfd24016f66519527a1b8160c69ec73dfa2a42dd58ce067746f6d05056fedf41849b0fb86413749d9b9712875da45b86794853b38d28dee6d8f4587688b97e651e3613ccb9ad991320f6cc26510eef8943d89f9a3f5411401cfd56ddb7351630c66dfa0e42021c4cfdca9d470706d8443b102dfce7a0b80c8fdaefac0805a3b808db9be6b6cdd29109f38517ddc7d45f09faac9ec28a536fbcea58ca0a8961b10344220fabe762375553eae1b559a5d8edf0d6cd31a5a9ccb04a5d14e35125c16b85826f8e1a4cf1254cfc09458209e754f45042ae848edc5c966a7a6b8541ce990c2beced7ed3936f86108db6b035ab39f6 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block76 :
    FiniteCertificate finiteModulus 77824 78848 1214178605666373391175168126095739124303788000199074450857641146380268 1802306332222347818800983037167824879605045393848476500790843986879250 := by
  exact certificate_of_sweep finiteValid (ws := blockData76) (by decide +kernel)

private def blockData77 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 78848 1802306332222347818800983037167824879605045393848476500790843986879250 0x641d856a340c48dd7c69c211cd5d93fb4f526277e5e3b16e61c4ea71279e17ca1057a9e5f74278b14c8363a91bdf643c4215df49e9521dbcde392561b8816bcdd9e6d10984587a703b5d04782320b07aeaa900a75830bc3ffba139fc7170144c5782391bc746e2bec9624d9aa56182903f6c95ba23a7cf1fef1a37278ca877aa549bef04e992ecaea9c36bde5cedd08fc397bb1a3343999a56765938e930dab87bcd24318086bd238ad58045772fd2036312244433f3c4ddd7db77cb62a2a94cf44a482d75e1c2e658508c8a281d74ba52bf39f2e45e312611d021f8f6321a0892b24f8c6cdcee8cfea29364bfcc0d2a450692234f6cf5957e9078734fa 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block77 :
    FiniteCertificate finiteModulus 78848 79872 1802306332222347818800983037167824879605045393848476500790843986879250 1526737752908306979514717086899391991717298723144123759431838024922629 := by
  exact certificate_of_sweep finiteValid (ws := blockData77) (by decide +kernel)

private def blockData78 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 79872 1526737752908306979514717086899391991717298723144123759431838024922629 0x4c27150b71a3ac546eea0ec0fd302fc9273cad9d225a73ef1066d6791547d39f94bc3872a29e7834c155ec9fe69ceb65dd630aec5bc00d0013cd32464942b7940ff03d74420a4911112e2e32abbd9a299f1b8f0e71f18cc69a97cf0049296b8b3b5b8002239275eab693f7f4f5e30e58f2bf9dc58ee248db42364bb324c2365e8433f81a08184e157bfb822e8f6862f53086560ab2ec69293e07853de102942b3774266862d4f629f0699f9f26fb51ab6a31fdbe9b0b595d4250957be8d92a6880241c50ceec6ff0e7198c25b33ff2f72593bbb8d4c4e4e29a280026daedcee68d011406676d8d3ed1d4b6eeb445d0c6fd5270390676b95d36dae0752 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block78 :
    FiniteCertificate finiteModulus 79872 80896 1526737752908306979514717086899391991717298723144123759431838024922629 1062472307859621040233245591784048526025900371561098465971790770539146 := by
  exact certificate_of_sweep finiteValid (ws := blockData78) (by decide +kernel)

private def blockData79 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 80896 1062472307859621040233245591784048526025900371561098465971790770539146 0x16d0a6eb88687e9f63f2c215c274779955027b2605d3a5af64c3f1c834c5d23b3098d6dd9bd4aa71c284537c6a0d7d19bcf3a769863ca4d1b781eb48f53f7704e1d69e6a6d8ad65cdb4d4f923f23f12554494e4dbade4dec8b8865d788100b0615dc536b2667187d815d4f6ff26259f59c2698b01d5a9e806c4672ddbba33af6625aca2be492e1ecfb7404866c54ad1b1d7fcd999e06e77df4fa004a7f44cea70d9e002848531032c98a42810d024fc319a9c58861be6306297f8e1c4d9feeee856a2400144f147a6d144890a10f4986be13a71abde18f45eeeac3303f13399205912dbcc1db3651fa32809de83a6c38d01a1a8e7325af464b80 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block79 :
    FiniteCertificate finiteModulus 80896 81920 1062472307859621040233245591784048526025900371561098465971790770539146 59216627496494353021063341382559776781205381447254152257451465206674 := by
  exact certificate_of_sweep finiteValid (ws := blockData79) (by decide +kernel)

private def blockData80 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 81920 59216627496494353021063341382559776781205381447254152257451465206674 0xa073e9e44ae1dd60fac1dd0ad92b19ca9c64efe302f029b637cd8a2986dd5fb01fe091118584d6dd0bcfcafcd4bfb2d5008124b0f26839737d03e8dbac09b7374e8d783d517b6d5a1d339c84bf9f25279d667674f78f94c74fc75edcfa640667e0336eb241691baaae1d8bddb2ef5d4655be8322f579efcebce0b2255036ad196b7d2e74f43ac7d8fe88806b26fe2e0282b03b78f7e07fc1dbf91c73bfb132d09707473ee8db3182795ef6d29819b322a56866568c071460c15aeca0e86d6f1f2ebac33c728f6a470b9cc057c0f321a466a91cdc23013344ecb9b00f2e6a4e1306b64bff365df83d4e23c3113baffdf7e52d836b10524be404ec55ae4daa4f80dda117dbbfb491f 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block80 :
    FiniteCertificate finiteModulus 81920 82944 59216627496494353021063341382559776781205381447254152257451465206674 1295868695475786215155632427603062286291613872158185112194547609889701 := by
  exact certificate_of_sweep finiteValid (ws := blockData80) (by decide +kernel)

private def blockData81 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 82944 1295868695475786215155632427603062286291613872158185112194547609889701 0x73979b8d87f8b177ae354ff15faf6147c6e4d0846090a263964175e2f20a47875cbfd1b67f20f3166d7f9a3bbf20436981e0763fb5a64fad620e70b3d5e9374fbff0ce8be87b12c1db715bf7c7511e57ef7ada7981391463b48c90524b873fc76768c888c31543df8874fd2c7c9d5abddaa817fbd51069bf3520fcdbc40cdf91b01838461351ca7e07005e029be09abe96e2f89406da47e6ce2675084e5ac8f36bda800cf4cb7c8b404af812546e78c442fa54be6335c6e86649228c2ab9d640ef8d9e26910487fb714a6d515799e2c247099f45447e852a12602aa083a09a732a0065be3a19f177a687925679c23822e59dedf0eccf0cdf61aab3aeb41cf758fdcbd 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block81 :
    FiniteCertificate finiteModulus 82944 83968 1295868695475786215155632427603062286291613872158185112194547609889701 788936339733975942984734773101075020637894829292004137655900617417381 := by
  exact certificate_of_sweep finiteValid (ws := blockData81) (by decide +kernel)

private def blockData82 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 83968 788936339733975942984734773101075020637894829292004137655900617417381 0x27a379cd655c972cfe5335b4227a51e4441f7d9781eb581a121b0e2a243df20928120429043f3bf9f4b02a9124df45f094aa43ea275b2111c19a5c2a429d639727fc31b21d24da00ac1c18cbbf4c3b7ec4acc4a92cea26788613af3c5290f86402c7327d81f789baf1b8d32ad4d95dc2a4c2769852f032d27536993c4918828a4a67cc7fde8a97b00123cae8ed320b43de022a5387f6d7f682a68784bbc4aa1d81efe812d056c6008d5e52dc19c03118a10ca0b6537b15c470d5b4d5016e8e81c96a08d30362e3c2cec318ba93a521609a814c1d8f05b1ad5b717eea8c982e8d6aaf1e08ed9c97c475e6673c5c13b35e35925 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block82 :
    FiniteCertificate finiteModulus 83968 84992 788936339733975942984734773101075020637894829292004137655900617417381 1400764836867987785287801651996804749582317045236223744486233660003551 := by
  exact certificate_of_sweep finiteValid (ws := blockData82) (by decide +kernel)

private def blockData83 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 84992 1400764836867987785287801651996804749582317045236223744486233660003551 0x1b5bebac4dd2179e88535cbcbd9e0b79723b6a212018e2d178e771fa15a1016d4153f3be8a577fcff7d7c557f471c232d3092e2b107006847135cd977d15987148b4a8d79f571fd52b95866797993b0ba8d3ef21b45a2106493dffece56d522883d93b3a667838b87b77cfd5673c33b84c48e7c7718bb57cd7d4c5a1050b2797277deb194426d27a50d303b066f5dfb86a7c165af9f96688cf6523ab591d62d2736b085d138d3842e7f11817e87251e8696ae088aad6c63c770d2fc5dd71f9027805a4a8400b2778c0db32e76275ec425242fa069bdc27504363ff58730755bf0eb373cd8308d9f11413000e08bf93899664bf9a5ffe006f13c6f76b75033ab6915f4ea0f 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block83 :
    FiniteCertificate finiteModulus 84992 86016 1400764836867987785287801651996804749582317045236223744486233660003551 119203671704308419844551638946114359836134192744500705583145785353432 := by
  exact certificate_of_sweep finiteValid (ws := blockData83) (by decide +kernel)

private def blockData84 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 86016 119203671704308419844551638946114359836134192744500705583145785353432 0x69076505137f75b8d7bbc1bb034804ae2887a6c859b285c54312e2558de8257c35b416019ce0eda8b9f220a70f52af7c68310e158334f3261549b5be280f5e7c0cab826a5e1ef59a4895e6f06dac0335d9efad797dc78cec91ec93653918b91e2f9c573c82e501d9cad89e4a1bcce4cb7d66849d7cb34c4622a007251b349ffd02384f701bbbf3da0e6e1baa26f204dad481dff4cd14b7d0898fd2e2cf4ce96bd44ec99cf632ed7916a60a54b4081823c2337907b85200232f37f6cdf12f2ea7810999a9c37832e004f3f4e2211c2122459c64b2669a86f863629b5d522e8dd96e4a9c65f14fb021869091eca2e97665a27fa4fb86f9b65c4cb3a 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block84 :
    FiniteCertificate finiteModulus 86016 87040 119203671704308419844551638946114359836134192744500705583145785353432 1202109002303421126762876896637725824745731551970121777269173418836319 := by
  exact certificate_of_sweep finiteValid (ws := blockData84) (by decide +kernel)

private def blockData85 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 87040 1202109002303421126762876896637725824745731551970121777269173418836319 0x137c99c5647ae26bc9857b21af88c52f0c8cac204eb1b53612c778f1b09eba7436f2c7bb677bc7d2061b63972f869c8aabf6d6dfd8b52974916c9baca73527b65388e558dcbe7502e6fb30b5bd24cd6cd4fbfdbc16f646be1c53f31d25703c8d4b7fc76d9ea306b19b4b84da74a4ca60d73c62859df94aada22de05b5c04ad2500a86ab81477b2c3d4139df9464ddea8006649be3077fcb314d4d62df366c8b84817e7f4eed197a76b550faab42f6a9f67fa8250fd21025b2116702a987247e1b0b2f8ae2155088dfd43f02ef0ef6e129991c9de7a4239ba8708ff758f1bc93f134f7cc8cd0d643eebb63ab228732bd9c392ca0d1e0419b8edf38ac333955132859ffe211902d 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block85 :
    FiniteCertificate finiteModulus 87040 88064 1202109002303421126762876896637725824745731551970121777269173418836319 562825694656352534187813096494242805554575550254174690778279046550803 := by
  exact certificate_of_sweep finiteValid (ws := blockData85) (by decide +kernel)

private def blockData86 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 88064 562825694656352534187813096494242805554575550254174690778279046550803 0x3efebc996ec11350906d2f7dc5698228de4888a546529f3b039ac690c69b404c08ccf5e03bac2b82202b5c6e8807f73680f569be366fdaa065cb2dd3d61a956e6216ee93dc74b6dc3526104cc84cc78c4d13acb2946bf0fd5e249d74337eea529be75006edb5d33cd5bb1ad88ee9d905a88c2c853ea92bcce09a159eaa19b59a8ea4c927a5c7d64cf5e92cf8e5291ab93251ac7cc16390b760384bb6b9e62154fb032cf6f20fd00bd66d8b67f1b0e998ac16d0289eea821dbdc86ee542c065ba75f051da8212a0364434d489216f7eddf7267d702e44fbc92c4e778ebaf70c082311d66dd11bd8904fde42232988d1360c503f1442d3a1cfbfa06ff37f 1024
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block86 :
    FiniteCertificate finiteModulus 88064 89088 562825694656352534187813096494242805554575550254174690778279046550803 2303134322225860915127558906769444609472966066224705392168931871004324 := by
  exact certificate_of_sweep finiteValid (ws := blockData86) (by decide +kernel)

private def blockData87 : List (ℕ × ℕ) := indexedWitnesses finiteModulus finiteModuli 89088 2303134322225860915127558906769444609472966066224705392168931871004324 0x120b7cbb7887e41f03d7855ba5ab0476da3373961097ad8706c9e6154c0fc693c08a99f0bbf5c793d37d40fb505800de6f33e8e0ba9d68a6c2f5b20ea5e0d4209a3b9b8a4a0dcd7bac7fb1a86c5b0ec9443eabe9d13350185b9bdb44eadc829cbb125f8ab79c4bd02ae79ecd068fe0551b1c2c1a14f5c3d2375c55c431da0acae868c130337706180d7381c2c657e2ebbc00ca4099de749713166022812a8a58b85cfa512e29b9be64129afdf317c8432096b272a1786e2416c02a4a2066bf53c4946b74cfa726ab0ffede1b57b3487e805a3d4520131ad07b3e49b6615 912
set_option maxRecDepth 30000 in
set_option maxHeartbeats 2000000 in
private theorem block87 :
    FiniteCertificate finiteModulus 89088 90000 2303134322225860915127558906769444609472966066224705392168931871004324 1055858035590558897995585766355765789429965942810860825187453057840796 := by
  exact certificate_of_sweep finiteValid (ws := blockData87) (by decide +kernel)

private theorem finiteCertificate : FiniteCertificate finiteModulus 0 90000 1 1055858035590558897995585766355765789429965942810860825187453057840796 :=
  (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block0 block1) (FiniteCertificate.join block2 (FiniteCertificate.join block3 block4))) (FiniteCertificate.join (FiniteCertificate.join block5 (FiniteCertificate.join block6 block7)) (FiniteCertificate.join block8 (FiniteCertificate.join block9 block10)))) (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block11 block12) (FiniteCertificate.join block13 (FiniteCertificate.join block14 block15))) (FiniteCertificate.join (FiniteCertificate.join block16 (FiniteCertificate.join block17 block18)) (FiniteCertificate.join block19 (FiniteCertificate.join block20 block21))))) (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block22 block23) (FiniteCertificate.join block24 (FiniteCertificate.join block25 block26))) (FiniteCertificate.join (FiniteCertificate.join block27 (FiniteCertificate.join block28 block29)) (FiniteCertificate.join block30 (FiniteCertificate.join block31 block32)))) (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block33 block34) (FiniteCertificate.join block35 (FiniteCertificate.join block36 block37))) (FiniteCertificate.join (FiniteCertificate.join block38 (FiniteCertificate.join block39 block40)) (FiniteCertificate.join block41 (FiniteCertificate.join block42 block43)))))) (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block44 block45) (FiniteCertificate.join block46 (FiniteCertificate.join block47 block48))) (FiniteCertificate.join (FiniteCertificate.join block49 (FiniteCertificate.join block50 block51)) (FiniteCertificate.join block52 (FiniteCertificate.join block53 block54)))) (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block55 block56) (FiniteCertificate.join block57 (FiniteCertificate.join block58 block59))) (FiniteCertificate.join (FiniteCertificate.join block60 (FiniteCertificate.join block61 block62)) (FiniteCertificate.join block63 (FiniteCertificate.join block64 block65))))) (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block66 block67) (FiniteCertificate.join block68 (FiniteCertificate.join block69 block70))) (FiniteCertificate.join (FiniteCertificate.join block71 (FiniteCertificate.join block72 block73)) (FiniteCertificate.join block74 (FiniteCertificate.join block75 block76)))) (FiniteCertificate.join (FiniteCertificate.join (FiniteCertificate.join block77 block78) (FiniteCertificate.join block79 (FiniteCertificate.join block80 block81))) (FiniteCertificate.join (FiniteCertificate.join block82 (FiniteCertificate.join block83 block84)) (FiniteCertificate.join block85 (FiniteCertificate.join block86 block87)))))))

theorem triangular_classification_below (n k : ℕ) (hn : n < 90000)
    (h : n.factorial + 1 = k * (k + 1) / 2) : n = 2 := by
  by_contra hne
  exact finiteCertificate.exclude (by decide) n (Nat.zero_le n) hn hne (2 * k + 1)
    (triangular_discriminant h)

end AtgBrocardVariant

#print axioms AtgBrocardVariant.triangular_classification_below
