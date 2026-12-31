import Triangular.Cheb
namespace AtgBrocardVariant.Cheb
open Real

theorem factorial_interval (n : ℕ) :
    (n:ℝ) * (log n - 1) ≤ log (n.factorial:ℝ) ∧
    log (n.factorial:ℝ) ≤ (n:ℝ) * (log n - 1) + log n + 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
        log_mul (by positivity) (by exact_mod_cast Nat.factorial_ne_zero n)]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst n; norm_num
    have hp : (0:ℝ) < n := by exact_mod_cast h
    have hq : (0:ℝ) < (n:ℝ)+1 := by positivity
    have hl := log_le_sub_one_of_pos (div_pos hq hp)
    rw [log_div hq.ne' hp.ne'] at hl
    have hg := mul_le_mul_of_nonneg_right hl hp.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hg
    have hu := log_le_sub_one_of_pos (div_pos hp hq)
    rw [log_div hp.ne' hq.ne'] at hu
    have hh := mul_le_mul_of_nonneg_right hu hq.le
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hq.ne'] at hh
    exact ⟨by linarith only [ih.1, hg], by linarith only [ih.2, hh]⟩

private theorem tangent {x : ℝ} (hx : 0 < x) : log x ≤ x / 100000 + 11 := by
  have h := log_le_sub_one_of_pos (div_pos hx (by norm_num : (0:ℝ) < 100000))
  rw [log_div hx.ne' (by norm_num),
      show (100000:ℝ) = 10 ^ 5 by norm_num, log_pow, log_ten_eq, Nat.cast_ofNat] at h
  linarith only [log_five_lt_d9, log_two_lt_d9,h]

private theorem envelope_pos (k : ℕ) (hk : 0 < k) :
    0.921 * (30 * (k:ℝ)) - 36 ≤ W (30*k) ∧
      W (30*k) ≤ 0.922 * (30 * (k:ℝ)) + 24 := by
  have h : (0:ℝ) < k := by exact_mod_cast hk
  have l6 : log (6:ℝ) = log 2 + log 3 := by
    rw [show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l15 : log (15:ℝ) = log 3 + log 5 := by
    rw [show (15:ℝ) = 3*5 by norm_num, log_mul (by norm_num) (by norm_num)]
  have l30 : log (30:ℝ) = log 3 + (log 2 + log 5) := by
    rw [show (30:ℝ) = 3*10 by norm_num, log_mul (by norm_num) (by norm_num),log_ten_eq]
  rw [W, Nat.mul_div_cancel_left k (by decide : 0 < 30),
     Nat.div_eq_of_eq_mul_left (k:=15*k) (by decide : 0 < 2) (by ring),
     Nat.div_eq_of_eq_mul_left (k:=10*k) (by decide : 0 < 3) (by ring),
     Nat.div_eq_of_eq_mul_left (k:=6*k) (by decide : 0 < 5) (by ring)]
  have h30 := factorial_interval (30*k)
  have h15 := factorial_interval (15*k)
  have h10 := factorial_interval (10*k)
  have h6 := factorial_interval (6*k)
  have h1 := factorial_interval k
  have b30 := tangent (x := 30*k) (by positivity)
  have b15 := tangent (x := 15*k) (by positivity)
  have b10 := tangent (x := 10*k) (by positivity)
  have b6 := tangent (x := 6*k) (by positivity)
  have b1 := tangent h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h30 h15 h10 h6
  rw [log_mul (by norm_num) h.ne',l30] at h30 b30
  rw [log_mul (by norm_num) h.ne',l15] at h15 b15
  rw [log_mul (by norm_num) h.ne',log_ten_eq] at h10 b10
  rw [log_mul (by norm_num) h.ne',l6] at h6 b6
  constructor
  · linarith only [h1.1,h30.1,h15.2,h10.2,h6.2,b15,b10,b6,h,
      mul_le_mul_of_nonneg_right log_two_gt_d9.le h.le,
      mul_le_mul_of_nonneg_right log_three_gt_d9.le h.le,
      mul_le_mul_of_nonneg_right log_five_gt_d9.le h.le]
  · linarith only [h1.2,h30.2,h15.1,h10.1,h6.1,b30,b1,h,
      mul_le_mul_of_nonneg_right log_two_lt_d9.le h.le,
      mul_le_mul_of_nonneg_right log_three_lt_d9.le h.le,
      mul_le_mul_of_nonneg_right log_five_lt_d9.le h.le]

theorem envelope (k : ℕ) :
    0.921 * (30 * (k:ℝ)) - 36 ≤ W (30*k) ∧
      W (30*k) ≤ 0.922 * (30 * (k:ℝ)) + 24 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst k; norm_num [W]
  exact envelope_pos k h

end AtgBrocardVariant.Cheb

