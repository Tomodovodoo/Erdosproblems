module

public import Penny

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

/-- Match the public maximum guarantee to the construction's minimum bound. -/
theorem g_eq (n : ℕ) : g n = Penny.g n := by
  let S := {k : ℕ | ∀ x : Fin n → ℝ × ℝ,
    (∀ i j, i ≠ j → 1 ≤ distance (x i) (x j)) →
    ∃ s : Finset (Fin n), k ≤ s.card ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 < distance (x i) (x j)}
  have iff_le (k : ℕ) : k ∈ S ↔ k ≤ Penny.g n := by
    rw [Penny.extremal]
    constructor
    · intro h x hx
      obtain ⟨s, hs, sep⟩ := h x hx
      exact ⟨s, hs, fun i hi j hj hij => (sep i hi j hj hij).ne'⟩
    · intro h x hx
      obtain ⟨s, hs, sep⟩ := h x hx
      exact ⟨s, hs, fun i hi j hj hij => lt_of_le_of_ne (hx i j hij)
        (Ne.symm (sep i hi j hj hij))⟩
  have hm : Penny.g n ∈ S := (iff_le _).mpr le_rfl
  have hb : ∀ k ∈ S, k ≤ Penny.g n := fun k => (iff_le k).mp
  exact le_antisymm (csSup_le ⟨_, hm⟩ hb) (le_csSup ⟨_, hb⟩ hm)

/-- The limit exists and improves the asymptotic upper bound of 5/16. -/
theorem upper :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 c) ∧
      c ≤ 69 / 221 ∧ (69 : ℝ) / 221 = 5 / 16 - 1 / 3536 := by
  simpa only [g_eq] using Penny.improved_upper

/-- A lower bound for every configuration size, including zero. -/
theorem lower (n : ℕ) : ⌈((5 - Real.sqrt 5) / 10) * n⌉₊ ≤ g n := by
  rw [g_eq]
  exact Penny.golden_lower n

/-- The limiting independence ratio lies in the stated closed interval. -/
theorem bounds :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 c) ∧
      (5 - Real.sqrt 5) / 10 ≤ c ∧ c ≤ 69 / 221 := by
  obtain ⟨c,hc,hu,_⟩ := upper
  exact ⟨c,hc,Penny.golden_limit (by simpa only [g_eq] using hc),hu⟩

end Erdos1066
