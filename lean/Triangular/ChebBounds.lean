import Triangular.ChebEnvelope

namespace AtgBrocardVariant.Cheb
open Real

private theorem mono {m n : ℕ} (h : m ≤ n) : P m ≤ P n :=
  Chebyshev.psi_mono (by exact_mod_cast h)

theorem lower (n : ℕ) : 0.921 * (n:ℝ) - 63 ≤ P n := by
  let k := n/30
  have h : P (30*k) ≤ P n := mono (by dsimp [k]; omega)
  have t : (n:ℝ) ≤ 30 * (k:ℝ) + 29 := by
    exact_mod_cast (show n ≤ 30*k + 29 by dsimp [k]; omega)
  linarith only [h, t, (floor_bounds (30*k)).1, (envelope k).1]

private theorem first (n : ℕ) : P n ≤ 5.4 * (n:ℝ) + 0 := by
  have h := Chebyshev.psi_le_const_mul_self (x:=(n:ℝ)) (by positivity)
  rw [log_four_eq] at h
  unfold P
  exact h.trans (by
    rw [add_zero]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    linarith only [log_two_lt_d9])

private theorem improve (a b c d : ℝ) (ha : 0 ≤ a)
    (hc : 0.922 + a/6 ≤ c) (hd : b + 24 + 29*c ≤ d)
    (h : ∀ n : ℕ, P n ≤ a*(n:ℝ)+b) (n : ℕ) : P n ≤ c*(n:ℝ)+d := by
  let k := (n+29)/30
  have h₁ : P n ≤ P (30*k) := mono (by dsimp [k]; omega)
  have h₂ : 30*(k:ℝ) ≤ n + 29 := by
    exact_mod_cast (show 30*k ≤ n + 29 by dsimp [k]; omega)
  have h₃ := (floor_bounds (30*k)).2.1
  rw [show 30*k/6 = 5*k by omega] at h₃
  have h₄ := h (5*k)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₄
  have hc' : 0 ≤ c := by linarith
  have hr := mul_le_mul_of_nonneg_left h₂ hc'
  have hs := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k)
  linarith only [h₁,h₃,h₄,hr,hs,hd,(envelope k).2]

private theorem crude : ∀ n : ℕ, P n ≤ 1.1065 * (n:ℝ) + 365 := by
  have h₁ := improve _ _ 1.822 77 (by norm_num) (by norm_num) (by norm_num) first
  have h₂ := improve _ _ 1.226 137 (by norm_num) (by norm_num) (by norm_num) h₁
  have h₃ := improve _ _ 1.127 194 (by norm_num) (by norm_num) (by norm_num) h₂
  have h₄ := improve _ _ 1.110 251 (by norm_num) (by norm_num) (by norm_num) h₃
  have h₅ := improve _ _ 1.107 308 (by norm_num) (by norm_num) (by norm_num) h₄
  exact improve _ _ 1.1065 365 (by norm_num) (by norm_num) (by norm_num) h₅

theorem upper (n : ℕ) : P n ≤ 1.0856 * (n:ℝ) + 850 := by
  let k := (n+29)/30
  have h₁ : P n ≤ P (30*k) := mono (by dsimp [k]; omega)
  have h₂ : 30*(k:ℝ) ≤ n + 29 := by
    exact_mod_cast (show 30*k ≤ n + 29 by dsimp [k]; omega)
  have h₃ := (floor_bounds (30*k)).2.2
  rw [show 30*k/6 = 5*k by omega, show 30*k/10 = 3*k by omega] at h₃
  have h₄ := crude (5*k)
  have h₅ := crude (3*k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h₄ h₅
  have h₆ : 30*(k:ℝ) ≤ 7*((30*k/7:ℕ):ℝ)+6 := by
    exact_mod_cast (show 30*k ≤ 7*(30*k/7)+6 by omega)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,lower (30*k/7),(envelope k).2,Nat.cast_nonneg (α:=ℝ) k]

theorem cost (n : ℕ) :
    0.928 * P n + 0.536 * (P n - P (n/2)) ≤ 1.343 * n + 1280 := by
  have h : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by
    exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  linarith only [h,upper n,lower (n/2),Nat.cast_nonneg (α:=ℝ) n]

end AtgBrocardVariant.Cheb

