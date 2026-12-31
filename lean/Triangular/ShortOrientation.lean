import Triangular.ShortTail
import HeightBridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.SpectralBound.Inequality

/- Lean proof for MathOverflow 450771. This file uses the explicit
   global spectral theorem of OpenAI (d8a83e95f278), and the directed estimate
   of Florent Tariolle (064826230832), exactly as in his BrocardBound.lean.
   The local prime weights in Tail are compared by definitional equality.
   The original directed estimate has a separate global hypothesis. It is
   discharged here, before either application. -/
namespace AtgBrocardVariant

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Cyclic.Brocard

def OrientedHeightInput : Prop :=
  ∀ u : ℕ, 0 < u → 2 ≤ (u * (u + 1)).factorization 2 →
    5 ≤ (u * (u + 1)).factorization 3 →
    directed u (u + 1) ≤ max (Real.log ((u + 1 : ℕ) : ℝ) / 3) 10 + 2.333 ∧
    directed (u + 1) u ≤ max (Real.log ((u + 1 : ℕ) : ℝ) / 3) 10 + 2.333

private theorem cyclic_global : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

private theorem directed_bound {u v : ℕ} (h : PrimitiveSum u v 1)
    (h₂ : 2 ≤ (u * v).factorization 2) (h₃ : 5 ≤ (u * v).factorization 3) :
    directed u v ≤ max (logHt u v 1 / 3) 10 + 2.333 := by
  rw [Nat.factorization_mul h.a_pos.ne' h.b_pos.ne', Finsupp.add_apply] at h₂ h₃
  exact height_of_global cyclic_global h (by omega) h₃

theorem oriented_height : OrientedHeightInput := by
  intro u hu h₂ h₃
  have h : PrimitiveSum u (u+1) 1 :=
    ⟨hu, Nat.succ_pos _, by decide, Nat.coprime_self_add_right.mpr (by simp),
      by simp, by simp, Or.inr (Or.inl rfl)⟩
  have hleft := directed_bound h h₂ h₃
  rw [Nat.mul_comm u (u+1)] at h₂ h₃
  have hright := directed_bound h.bac h₂ h₃
  have hgt : 1 ≤ u := hu
  have hle : u ≤ u+1 := Nat.le_succ u
  rw [logHt, max_eq_left (show 1 ≤ u+1 by omega), max_eq_right hle] at hleft
  rw [logHt, max_eq_left hgt, max_eq_left hle] at hright
  exact ⟨hleft, hright⟩

end AtgBrocardVariant
