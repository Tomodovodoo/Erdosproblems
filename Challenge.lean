module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Erdős problem 1066

The vertices are the indices of an arbitrary finite configuration. Separation
forces the positions to be distinct. Edges occur at distance exactly one.
-/

@[expose] public section

open Filter Topology

namespace Erdos1066

noncomputable section

/-- Ordinary Euclidean distance on the plane. -/
def distance (u v : ℝ × ℝ) : ℝ :=
  Real.sqrt ((u.1 - v.1)^2 + (u.2 - v.2)^2)

/-- The largest size guaranteed in every unit-separated configuration of
`n` points. A selected pair must be strictly farther apart than one. -/
def g (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ x : Fin n → ℝ × ℝ,
    (∀ i j, i ≠ j → 1 ≤ distance (x i) (x j)) →
    ∃ s : Finset (Fin n), k ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 < distance (x i) (x j)}

end

/-- The limit exists and improves the asymptotic upper bound of 5/16. -/
theorem upper :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 c) ∧
      c ≤ 69 / 221 ∧ (69 : ℝ) / 221 = 5 / 16 - 1 / 3536 := by
  sorry

/-- A lower bound for every configuration size, including zero. -/
theorem lower (n : ℕ) : ⌈((5 - Real.sqrt 5) / 10) * n⌉₊ ≤ g n := by
  sorry

/-- The limiting independence ratio lies in the stated closed interval. -/
theorem bounds :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 c) ∧
      (5 - Real.sqrt 5) / 10 ≤ c ∧ c ≤ 69 / 221 := by
  sorry

end Erdos1066
