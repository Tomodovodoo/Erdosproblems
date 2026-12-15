module

public import Penny.Lower.Passage

/-!
# Returning to Euclidean distance
-/

@[expose] public section

namespace Penny
open Rows Filter Topology

/-- The finite lower bound includes the empty configuration. -/
theorem golden_lower (n : ℕ) : ⌈((5 - Real.sqrt 5) / 10) * n⌉₊ ≤ g n := by
  rw [extremal]
  intro z hz
  obtain ⟨F, scale⟩ := frame_exists z ((separated_iff z).mpr hz)
  obtain ⟨s,size,safe⟩ := F.independent
  rw [Fintype.card_fin] at size
  refine ⟨s, Nat.ceil_le.mpr size, ?_⟩
  intro i hi j hj _ e
  apply safe _ hi _ hj
  unfold Frame.Touch
  rw [scale]
  have h : d2 (z i) (z j) = 1 := Real.sqrt_eq_one.mp e
  rw [h,mul_one]

/-- Every limit of the ratios satisfies the same lower bound. -/
theorem golden_limit {c : ℝ} (hc : Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 c)) :
    (5 - Real.sqrt 5) / 10 ≤ c := by
  apply ge_of_tendsto hc
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (golden_lower n))

end Penny
