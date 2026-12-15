module

public import Solution
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Optional statement audit

This file is independent of the proof dependencies of Solution. It verifies
that the explicit two-coordinate formulation agrees with the graph
formulation on finite subsets of Mathlib's Euclidean plane.
-/

@[expose] public section

namespace Erdos1066.GraphForm
noncomputable section

open Finset SimpleGraph

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- The unit-distance graph on a subset of the Euclidean plane. -/
def contact (X : Set Point) : SimpleGraph X :=
  SimpleGraph.fromRel (fun i j => dist (i : Point) (j : Point) = 1)

lemma edge {X : Set Point} (i j : X) :
    (contact X).Adj i j ↔ dist (i : Point) (j : Point) = 1 := by
  rw [contact, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [dist_comm]
  · intro h
    exact ⟨fun e => by subst j; simp at h, Or.inl h⟩

def coords : Point ≃ ℝ × ℝ :=
  (EuclideanSpace.equiv (Fin 2) ℝ).toEquiv.trans (finTwoArrowEquiv ℝ)

lemma metric (u v : Point) : distance (coords u) (coords v) = dist u v := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rfl

variable {n m : ℕ} {X : Finset Point}

def Separated (X : Finset Point) : Prop :=
  (X : Set Point).Pairwise fun x y => 1 ≤ dist x y

lemma indexed (e : Fin n ≃ X) (x : Fin n → ℝ × ℝ)
    (hx : ∀ i, coords (e i) = x i) (h : Separated X) :
    m ≤ (contact (X : Set Point)).indepNum ↔
      ∃ s : Finset (Fin n), m ≤ s.card ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 < distance (x i) (x j) := by
  have eq (i j : Fin n) : distance (x i) (x j) = dist (e i : Point) (e j : Point) := by
    rw [← hx i, ← hx j, metric]
  constructor
  · intro hm
    obtain ⟨t, ht⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := contact (X : Set Point))
    refine ⟨t.map e.symm.toEmbedding, by rwa [Finset.card_map, ht.card_eq], ?_⟩
    intro i hi j hj ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hj
    have uv : u ≠ v := fun ev => ne (congrArg e.symm ev)
    have far := h u.property v.property (fun ev => uv (Subtype.ext ev))
    rw [eq]
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
    exact lt_of_le_of_ne far fun he => ht.isIndepSet hu hv uv ((edge u v).mpr he.symm)
  · rintro ⟨s,hs,safe⟩
    have a : (contact (X : Set Point)).IsIndepSet (s.map e.toEmbedding : Finset X) := by
      intro i hi j hj ne adj
      obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hj
      have far := safe u hu v hv (fun ev => ne (congrArg e ev))
      rw [eq] at far
      exact far.ne' ((edge _ _).mp adj)
    exact hs.trans (by simpa using a.card_le_indepNum)

/-- The guarantee expressed in terms of actual point sets and independence numbers. -/
def graphG (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset Point, X.card = n →
    (X : Set Point).Pairwise (fun x y => 1 ≤ dist x y) →
    m ≤ (contact (X : Set Point)).indepNum}

theorem graphG_eq (n : ℕ) : graphG n = g n := by
  classical
  unfold graphG g
  apply congrArg sSup
  ext m
  constructor
  · intro h x sep
    let f := fun i => coords.symm (x i)
    have cf (i) : coords (f i) = x i := coords.apply_symm_apply _
    have df (i j) : dist (f i) (f j) = distance (x i) (x j) := by
      rw [← metric, cf, cf]
    have inj : Function.Injective f := by
      intro i j e
      by_contra ne
      have a := sep i j ne
      rw [← df, e, dist_self] at a
      exact one_pos.not_ge a
    let X := Finset.univ.image f
    have sub (i : Fin n) : f i ∈ X := Finset.mem_image.mpr ⟨i, Finset.mem_univ _,rfl⟩
    let b : Fin n → X := fun i => ⟨f i, sub i⟩
    have surj : Function.Surjective b := by
      rintro ⟨u,hu⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      exact ⟨i,rfl⟩
    let e := Equiv.ofBijective b ⟨fun _ _ h => inj (congrArg Subtype.val h), surj⟩
    have card : X.card = n := by rw [Finset.card_image_of_injective _ inj, card_univ, Fintype.card_fin]
    have pair : Separated X := by
      intro i hi j hj ne
      change i ∈ Finset.univ.image f at hi
      change j ∈ Finset.univ.image f at hj
      obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
      rw [df]
      exact sep _ _ (fun ev => ne (congrArg _ ev))
    exact (indexed e x cf pair).mp (h X card pair)
  · intro h X card pair
    let e : Fin n ≃ X := (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans card)).symm
    apply (indexed e (fun i => coords (e i)) (fun _ => rfl) pair).mpr
    apply h
    intro i j ne
    rw [metric]
    exact pair (e i).property (e j).property (fun ev => ne (e.injective (Subtype.ext ev)))

open Filter Topology

theorem finite_bound (n : ℕ) : ⌈((5 - Real.sqrt 5) / 10) * n⌉₊ ≤ graphG n := by
  rw [graphG_eq]
  exact Erdos1066.lower n

theorem limit_bounds :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (graphG n : ℝ) / n) atTop (𝓝 c) ∧
      (5 - Real.sqrt 5) / 10 ≤ c ∧ c ≤ 69 / 221 := by
  simpa only [graphG_eq] using Erdos1066.bounds

end
end Erdos1066.GraphForm
