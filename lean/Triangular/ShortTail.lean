import Triangular.ChebBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Large-index estimate for the cutoff 90,000. The local coefficients follow
   F. Tariolle (arXiv:2612.26449v1), while the explicit Chebyshev
   estimates and LCM cost below are specialized to this proof. -/
namespace AtgBrocardVariant
open Real

def highCost (n : ℕ) := n.lcmUpto / (n/2).lcmUpto

theorem high_dvd (n : ℕ) : (n/2).lcmUpto ∣ n.lcmUpto := by
  rw [Nat.lcmUpto, Nat.lcmUpto]
  apply Finset.lcm_dvd
  intro m hm
  apply Finset.dvd_lcm
  simp only [Finset.mem_Icc] at *
  omega

theorem high_cost (n : ℕ) :
    0.928 * log (n.lcmUpto:ℝ) + 0.536 * log (highCost n:ℝ) ≤ 1.343 * n + 1280 := by
  have h := Cheb.cost n
  simp only [Cheb.P, Chebyshev.psi_eq_log_lcmUpto] at h
  rw [highCost, Nat.cast_div (high_dvd n) (by exact_mod_cast Nat.lcmUpto_ne_zero _),
      log_div (by exact_mod_cast Nat.lcmUpto_ne_zero _) (by exact_mod_cast Nat.lcmUpto_ne_zero _)]
  exact h

private theorem log_start : (11.4:ℝ) ≤ log 90000 := by
  rw [show (90000:ℝ) = 3^2 * 10^4 by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_ten_eq]
  norm_num
  linarith only [log_two_gt_d9, log_three_gt_d9, log_five_gt_d9]

theorem pronic_lower {n u : ℕ} (hn : 90000 ≤ n) (hu : 0 < u)
    (hf : 9 * u * (u+1) = 2 * n.factorial) :
    2 * (max (log ((u+1 : ℕ) : ℝ) / 3) 10 + 2.333)
      + 0.928 * log (n.lcmUpto)
      + 0.536 * log (highCost n : ℝ) + 1.392 * log 3 <
    0.464 * (log u + log ((u+1 : ℕ) : ℝ)) := by
  have hr : (90000 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_start.trans (log_le_log (by norm_num) hr)
  have hx : (0 : ℝ) < u := by exact_mod_cast hu
  have hy : (0 : ℝ) < ((u+1 : ℕ) : ℝ) := by positivity
  have hf' : (9 : ℝ) * u * ((u+1 : ℕ) : ℝ) = 2 * n.factorial := by exact_mod_cast hf
  have hprod := congrArg Real.log hf'
  rw [log_mul (by positivity) hy.ne', log_mul (by norm_num) hx.ne',
    log_mul (by norm_num) (by exact_mod_cast Nat.factorial_ne_zero n),
    show (9 : ℝ) = 3 ^ 2 by norm_num, log_pow, Nat.cast_ofNat] at hprod
  have hmain : 10.4 * (n : ℝ) - 2 ≤ log u + log ((u+1 : ℕ) : ℝ) := by
    linarith only [hprod, log_two_gt_d9, log_three_lt_d9, (Cheb.factorial_interval n).1,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]
  have hmono : ((u+1 : ℕ) : ℝ) ≤ 2 * u := by exact_mod_cast (show u+1 ≤ 2*u by omega)
  have haux := log_le_log hy hmono
  rw [log_mul (by norm_num) hx.ne'] at haux
  rcases le_total (log ((u+1 : ℕ) : ℝ) / 3) 10 with hs | hs
  · rw [max_eq_right hs]
    linarith only [hr, hmain, high_cost n, log_three_lt_d9]
  · rw [max_eq_left hs]
    linarith only [hr, hmain, high_cost n, haux, log_three_lt_d9,
      log_two_lt_d9]


private theorem many_copies {p k n : ℕ} (hp : Nat.Prime p) (hk : p*k ≤ n) :
    k ≤ n.factorial.factorization p := by
  have hle := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*k))
    (Nat.factorial_ne_zero n)).mpr (Nat.factorial_dvd_factorial hk) p
  rw [Nat.factorization_factorial_mul hp] at hle
  omega

private theorem product_orders {n u : ℕ} (hu : 0 < u)
    (hf : 9 * u * (u+1) = 2 * n.factorial) (p : ℕ) :
    (if p = 3 then 2 else 0) + ((u * (u+1)).factorization p) =
      (if p = 2 then 1 else 0) + n.factorial.factorization p := by
  rw [Nat.mul_assoc] at hf
  have h := congrArg (fun x : ℕ => x.factorization p) hf

  rw [Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_mul (by decide) (Nat.factorial_ne_zero n),
    show 9 = (3:ℕ)^2 by decide, Nat.prime_three.factorization_pow,
    Nat.prime_two.factorization] at h
  simpa [Finsupp.single_apply, eq_comm] using h

theorem required_orders {n u : ℕ} (hn : 21 ≤ n) (hu : 0 < u)
    (hf : 9 * u * (u+1) = 2 * n.factorial) :
    2 ≤ (u * (u+1)).factorization 2 ∧ 5 ≤ (u * (u+1)).factorization 3 := by
  have v₂ := product_orders hu hf 2
  have v₃ := product_orders hu hf 3
  norm_num at v₂ v₃
  have g₂ := many_copies (n:=n) (k:=1) Nat.prime_two (by omega)
  have g₃ := many_copies (n:=n) (k:=7) Nat.prime_three (by omega)
  omega

private theorem factor_cost {n u p : ℕ} (hn : 21 ≤ n) (hu : 0 < u)
    (hf : 9 * u * (u+1) = 2 * n.factorial) (hp : p.Prime) :
    let k := (u * (u+1)).factorization p
    (0 < k → 1 ≤ (n.lcmUpto).factorization p) ∧
    (k = 1 → 1 ≤ (highCost n).factorization p) := by
  have ho := product_orders hu hf p
  have hsmall : 0 < (u * (u+1)).factorization p → p ≤ n := by
    intro he
    by_contra! hn'
    rw [Nat.factorization_factorial_eq_zero_of_lt hn',
      if_neg (show p ≠ 2 by omega)] at ho
    omega
  constructor
  · exact fun he => hp.factorization_pos_of_dvd (Nat.lcmUpto_ne_zero n)
      ((hp.dvd_primorial_iff.mpr (hsmall he)).trans (Nat.primorial_dvd_lcmUpto n))
  · intro he
    have hdup := required_orders hn hu hf
    have h₂ : p ≠ 2 := by rintro rfl; omega
    have h₃ : p ≠ 3 := by rintro rfl; omega
    rw [if_neg h₂, if_neg h₃, he] at ho
    have lo : n/2 < p := by
      by_contra! hlow
      have htwice := many_copies hp (n:=n) (k:=2) (by omega)
      omega
    rw [highCost, Nat.factorization_div (high_dvd n), Finsupp.tsub_apply,
      Nat.factorization_lcmUpto (n/2) hp, Nat.log_of_lt lo, Nat.sub_zero]
    exact hp.factorization_pos_of_dvd (Nat.lcmUpto_ne_zero n)
      ((hp.dvd_primorial_iff.mpr (hsmall (by omega))).trans (Nat.primorial_dvd_lcmUpto n))

noncomputable def localGain (p : ℕ) (left : Bool) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if k = 1 then -1/2 else
    (if left then 0.309 else 0.155) * ((k : ℝ) - 2 - if p = 3 then 3 else 0)

noncomputable def atPrime (u v p : ℕ) : ℝ :=
  localGain p true (u.factorization p) + localGain p false (v.factorization p)

noncomputable def directed (u v : ℕ) : ℝ :=
  ∑ᶠ p : Nat.Primes, atPrime u v p.val * log p.val

private theorem directed_sum {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    directed u v = ∑ p ∈ (u*v).primeFactors, atPrime u v p * log p := by
  refine (finsum_subtype_eq_finsum_cond
    (f:=fun p => atPrime u v p * log p) Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
  intro p hp
  have hk : (u*v).factorization p ≠ 0 := by
    rw [Nat.factorization_mul hu.ne' hv.ne', Finsupp.add_apply]
    intro h
    have h₁ : u.factorization p = 0 := by omega
    have h₂ : v.factorization p = 0 := by omega
    simp [atPrime, localGain, h₁, h₂] at hp
  have hd : p ∈ (u*v).primeFactors := Finsupp.mem_support_iff.mpr hk
  exact iff_of_true (Nat.prime_of_mem_primeFactors hd) hd

private theorem partial_cost (s : Finset ℕ) (m : ℕ) :
    (∑ p ∈ s, (m.factorization p : ℝ) * log p) ≤ log m := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  calc
    _ ≤ ∑ p ∈ s ∪ m.primeFactors, (m.factorization p : ℝ) * log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro p _ _
      rcases Nat.eq_zero_or_pos p with rfl|hp
      · simp
      exact mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast hp))
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro p _ hp
      have hzero : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hzero]

private theorem local_cost (k a b p : ℕ)
    (h₁ : 0 < k → 1 ≤ a) (h₂ : k = 1 → 1 ≤ b) :
    0.464 * (k : ℝ) - 0.928 * a - 0.536 * b - 1.392 * ((3:ℕ).factorization p : ℝ) ≤
      localGain p true k + localGain p false k := by
  rw [Nat.prime_three.factorization, Finsupp.single_apply]
  have ha : (0:ℝ) ≤ a := by positivity
  have hb : (0:ℝ) ≤ b := by positivity
  by_cases hz : k = 0
  · subst k
    by_cases h : p = 3 <;> norm_num [localGain, h, eq_comm] <;> linarith
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast h₁ (Nat.pos_of_ne_zero hz)
  by_cases ho : k = 1
  · have hb' : (1:ℝ) ≤ b := by exact_mod_cast h₂ ho
    subst k
    by_cases h : p = 3 <;> norm_num [localGain, h, eq_comm] <;> linarith
  by_cases h : p = 3 <;> norm_num [localGain, h, eq_comm, hz, ho] <;> linarith

private theorem prime_identity {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    localGain p true ((u*(u+1)).factorization p) +
    localGain p false ((u*(u+1)).factorization p) =
    atPrime u (u+1) p + atPrime (u+1) u p := by
  rw [Nat.factorization_mul hu.ne' (Nat.succ_ne_zero _), Finsupp.add_apply]
  by_cases hd : p ∣ u
  · have hv : ¬ p ∣ u+1 := by
      intro hv
      have hc : u.Coprime (u+1) := Nat.coprime_self_add_right.mpr (by simp)
      exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hd hv)
    simp [atPrime, Nat.factorization_eq_zero_of_not_dvd hv, localGain]
  · simp [atPrime, Nat.factorization_eq_zero_of_not_dvd hd, localGain, add_comm]


private theorem prime_lower {n u : ℕ} (hn : 21 ≤ n) (hu : 0 < u)
    (hf : 9 * u * (u+1) = 2 * n.factorial) :
    0.464 * (log u + log ((u+1:ℕ):ℝ)) - 0.928 * log (n.lcmUpto)
      - 0.536 * log (highCost n : ℝ) - 1.392 * log 3 ≤
      directed u (u+1) + directed (u+1) u := by
  let s := (u*(u+1)).primeFactors
  have lower :
      (∑ p ∈ s, (0.464 * ((u*(u+1)).factorization p : ℝ)
        - 0.928 * ((n.lcmUpto).factorization p : ℝ)
        - 0.536 * ((highCost n).factorization p : ℝ)
        - 1.392 * ((3:ℕ).factorization p : ℝ)) * log p) ≤
      directed u (u+1) + directed (u+1) u := by
    rw [directed_sum hu (Nat.succ_pos _), directed_sum (Nat.succ_pos _) hu,
      Nat.mul_comm (u+1) u, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hps
    have hp := Nat.prime_of_mem_primeFactors hps
    obtain ⟨h₁, h₂⟩ := factor_cost hn hu hf hp
    rw [← add_mul, ← prime_identity hu hp]
    exact mul_le_mul_of_nonneg_right (local_cost _ _ _ _ h₁ h₂)
      (log_nonneg (by exact_mod_cast hp.one_le))
  have hm : (∑ p ∈ s, ((u*(u+1)).factorization p : ℝ) * log p) =
      log u + log ((u+1:ℕ):ℝ) := by
    rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul,
      log_nat_eq_sum_factorization, Finsupp.sum]
    rfl
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at lower
  have hc := partial_cost s 3
  rw [Nat.cast_ofNat] at hc
  linarith only [lower, hm, partial_cost s (n.lcmUpto),
    partial_cost s (highCost n), hc]

theorem fails_one_orientation {n u : ℕ} (hn : 90000 ≤ n) (hu : 0 < u)
    (hf : 9 * u * (u+1) = 2 * n.factorial) :
    (max (log ((u+1 : ℕ) : ℝ) / 3) 10 + 2.333 < directed u (u+1)) ∨
    (max (log ((u+1 : ℕ) : ℝ) / 3) 10 + 2.333 < directed (u+1) u) := by
  by_contra! hh
  linarith only [hh.1, hh.2, pronic_lower hn hu hf, prime_lower (n:=n) (by omega) hu hf]

end AtgBrocardVariant
