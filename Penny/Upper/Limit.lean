module

public import Penny.Upper.Certificate
public import Penny.Upper.Sharp

@[expose] public section

namespace Penny
open Filter Topology Example

/-- The order and the exact independence number of every trimmed square
patch. This is sharpness for the constructed graphs only. -/
theorem sharp_patches (m : ℕ) :
    Sharp (442 * m * m - 3 * m) (138 * m * m) :=
  certificate.sharp (by decide +kernel) (by decide +kernel) m

theorem square_patches (m : ℕ) : Bound (442 * m * m - 3 * m) (138 * m * m) :=
  (sharp_patches m).bound

/-- A strict improvement to the asymptotic upper bound in Erdős problem 1066. -/
theorem improved_upper :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 c) ∧
      c ≤ 69 / 221 ∧ (69 : ℝ) / 221 = 5 / 16 - 1 / 3536 := by
  obtain ⟨c,hc,h⟩ := limit_of_trimmed (by decide) (by decide) square_patches
  have h₀ : c ≤ 138 / 442 := by simpa using h
  exact ⟨c,hc,h₀.trans (by norm_num), by norm_num⟩

end Penny
