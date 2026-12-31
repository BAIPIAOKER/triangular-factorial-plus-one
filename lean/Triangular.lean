import Triangular.Finite90000
import Triangular.Infinite90000

/-!
# Triangular numbers of the form n! + 1

MathOverflow 450771, first question. The statement is given directly,
so checking this file requires no axiom or placeholder for the problem.
-/

namespace Triangular

/-- The unique indices for which n! + 1 is triangular are n = k = 2. -/
theorem classification (n k : ℕ) :
    n.factorial + 1 = k * (k + 1) / 2 ↔ n = 2 ∧ k = 2 := by
  constructor
  · intro h
    have hn : n = 2 := by
      by_cases small : n < 90000
      · exact AtgBrocardVariant.triangular_classification_below n k small h
      · exact False.elim (AtgBrocardVariant.exclude_large (Nat.le_of_not_gt small) h)
    subst n
    change 3 = k * (k + 1) / 2 at h
    have hk : k < 3 := by
      by_contra! hlarge
      have hl := Nat.mul_le_mul (show 3 ≤ k by omega) (show 4 ≤ k + 1 by omega)
      omega
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · contradiction
    · contradiction
    · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    decide

/-- The value formulation of the first question. -/
theorem solution : ∀ n k : ℕ, n.factorial + 1 = k * (k + 1) / 2 → n.factorial + 1 = 3 := by
  intro n k h
  have hn := ((classification n k).mp h).1
  subst n
  decide

end Triangular

#print axioms Triangular.classification
#print axioms Triangular.solution
