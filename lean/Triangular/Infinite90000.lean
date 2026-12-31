import Triangular.Bridge
import Triangular.ShortOrientation

namespace AtgBrocardVariant

theorem exclude_large {n k : ℕ} (hn : 90000 ≤ n) :
    n.factorial + 1 ≠ k * (k + 1) / 2 := by
  intro h
  obtain ⟨u,hu,hf,_⟩ := consecutiveFactors (by omega) h
  obtain ⟨h₂,h₃⟩ := required_orders (by omega) hu hf
  obtain ⟨ha,hb⟩ := oriented_height u hu h₂ h₃
  rcases fails_one_orientation hn hu hf with hfail | hfail
  · exact (not_lt_of_ge ha) hfail
  · exact (not_lt_of_ge hb) hfail

end AtgBrocardVariant
