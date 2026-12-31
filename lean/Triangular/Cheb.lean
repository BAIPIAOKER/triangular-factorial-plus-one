import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Elementary control of the costs in the triangular-factorial problem.
   Uses the classical Chebyshev floor identity with denominators 2,3,5,30.
   See also Tariolle, arXiv:2612.33466, for weighted Mangoldt sums in related
   factorial equations. Here we need no tables or external prime estimates. -/
namespace AtgBrocardVariant.Cheb
open Finset Real
open ArithmeticFunction hiding log

noncomputable def P (n : ℕ) : ℝ := Chebyshev.psi n

noncomputable def W (n : ℕ) : ℝ :=
  log (n.factorial : ℝ) + log ((n/30).factorial : ℝ) -
    (log ((n/2).factorial : ℝ) + log ((n/3).factorial : ℝ) +
     log ((n/5).factorial : ℝ))

private theorem log_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, ArithmeticFunction.log m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ← ih, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n),
      ArithmeticFunction.log_apply, add_comm]

private theorem convolution (n d : ℕ) :
    log ((n/d).factorial : ℝ) =
      ∑ m ∈ Ioc 0 n, Λ m * ((n/m/d : ℕ) : ℝ) := by
  rw [log_sum, ← vonMangoldt_mul_zeta, sum_Ioc_mul_zeta_eq_sum]
  simp_rw [Nat.div_right_comm n d]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self n d)) ?_
  intro m hm hnot
  have hlt : n/d < m := lt_of_not_ge (fun h => hnot (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,h⟩))
  rw [Nat.div_right_comm n m, Nat.div_eq_of_lt hlt, Nat.cast_zero, mul_zero]

private theorem clipped (n d : ℕ) (hd : 0 < d) :
    P (n/d) = ∑ m ∈ Ioc 0 n, Λ m * (if d ≤ n/m then 1 else 0) := by
  simp only [P, Chebyshev.psi, Nat.floor_natCast, mul_ite, mul_one, mul_zero, ← sum_filter]
  have h : (Ioc 0 n).filter (fun m => d ≤ n/m) = Ioc 0 (n/d) := by
    ext m
    by_cases hm : 0 < m
    · simp only [mem_filter, mem_Ioc, hm, true_and, Nat.le_div_iff_mul_le hm,
        Nat.le_div_iff_mul_le hd]
      constructor
      · rintro ⟨_,h'⟩
        rwa [Nat.mul_comm]
      · intro h'
        exact ⟨(Nat.le_mul_of_pos_right _ hd).trans h', by rwa [Nat.mul_comm]⟩
    · simp [mem_Ioc, hm]
  rw [h]

private theorem window (k : ℕ) (hk : 0 < k) :
    let t : ℝ := (k : ℝ) + ((k/30:ℕ):ℝ) -
      (((k/2:ℕ):ℝ) + ((k/3:ℕ):ℝ) + ((k/5:ℕ):ℝ))
    t ≤ 1 ∧
    1 ≤ t + (if 6 ≤ k then 1 else 0) ∧
    1 ≤ t + (if 6 ≤ k then 1 else 0) - (if 7 ≤ k then 1 else 0) +
      (if 10 ≤ k then 1 else 0) := by
  have h₁ : k+k/30 ≤ k/2+k/3+k/5+1 := by omega
  have h₀ : k/2+k/3+k/5 ≤ k+k/30 := by omega
  have u : (k:ℝ) + ((k/30:ℕ):ℝ) ≤
      ((k/2:ℕ):ℝ) + ((k/3:ℕ):ℝ) + ((k/5:ℕ):ℝ) + 1 := by exact_mod_cast h₁
  have v : ((k/2:ℕ):ℝ) + ((k/3:ℕ):ℝ) + ((k/5:ℕ):ℝ) ≤
      (k:ℝ) + ((k/30:ℕ):ℝ) := by exact_mod_cast h₀
  dsimp only
  by_cases h : k = 6
  · subst k; norm_num
  by_cases h' : k < 10
  · have w : k/2+k/3+k/5+1 ≤ k+k/30 := by omega
    have w' : ((k/2:ℕ):ℝ) + ((k/3:ℕ):ℝ) + ((k/5:ℕ):ℝ) + 1 ≤
        (k:ℝ) + ((k/30:ℕ):ℝ) := by exact_mod_cast w
    rw [if_neg (show ¬10 ≤ k by omega)]
    by_cases h6 : 6 ≤ k
    · rw [if_pos h6, if_pos (show 7 ≤ k by omega)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rw [if_neg h6, if_neg (show ¬7 ≤ k by omega)]
      exact ⟨by linarith, by linarith, by linarith⟩
  rw [if_pos (show 6 ≤ k by omega), if_pos (show 7 ≤ k by omega),
      if_pos (show 10 ≤ k by omega)]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem floor_bounds (n : ℕ) :
    W n ≤ P n ∧ P n ≤ W n + P (n/6) ∧
    P n ≤ W n + P (n/6) - P (n/7) + P (n/10) := by
  have p : P n = ∑ m ∈ Ioc 0 n, Λ m * 1 := by simp [P, Chebyshev.psi]
  have t : log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, Λ m * ((n/m:ℕ):ℝ) := by
    simpa using convolution n 1
  rw [W, t, convolution n 30, convolution n 2, convolution n 3, convolution n 5,
    p, clipped n 6 (by decide), clipped n 7 (by decide), clipped n 10 (by decide)]
  simp only [← sum_add_distrib, ← sum_sub_distrib, ← mul_add, ← mul_sub]
  refine ⟨sum_le_sum ?_, sum_le_sum ?_, sum_le_sum ?_⟩ <;> intro m hm <;>
    obtain ⟨hm0, hmn⟩ := mem_Ioc.mp hm <;>
    have g := window (n/m) (Nat.div_pos hmn hm0) <;>
    apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  · exact g.1
  · exact g.2.1
  · exact g.2.2

end AtgBrocardVariant.Cheb

