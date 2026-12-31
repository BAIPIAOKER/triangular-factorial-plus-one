import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith

namespace AtgBrocardVariant

theorem consecutiveFactors {n k : ℕ} (hn : 6 ≤ n)
    (h : n.factorial + 1 = k * (k + 1) / 2) :
    ∃ u : ℕ, 0 < u ∧ 9 * u * (u + 1) = 2 * n.factorial ∧
      u.Coprime (u + 1) := by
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
  have hfac3 : 3 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have hmod : (k * (k + 1)) % 3 = 2 := by
    rw [← hProduct]
    obtain ⟨q, hq⟩ := hfac3
    rw [hq]
    omega
  have hmod' : (k % 3 * ((k % 3 + 1) % 3)) % 3 = 2 := by
    rw [Nat.mul_mod k (k + 1) 3, Nat.add_mod k 1 3] at hmod
    exact hmod
  have hkmod : k % 3 = 1 := by
    have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hcases with hr | hr | hr
    · rw [hr] at hmod'
      contradiction
    · exact hr
    · rw [hr] at hmod'
      contradiction
  let u := k / 3
  have hk : k = 3 * u + 1 := by
    dsimp [u]
    omega
  have hIdentity : 9 * u * (u + 1) = 2 * n.factorial := by
    rw [hk] at hProduct
    nlinarith only [hProduct]
  refine ⟨u, ?_, hIdentity, ?_⟩
  · have hf : 0 < n.factorial := Nat.factorial_pos n
    by_contra! hu
    have huz : u = 0 := by omega
    rw [huz] at hIdentity
    omega
  · exact Nat.coprime_self_add_right.mpr (by simp)

end AtgBrocardVariant
