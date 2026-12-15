module

public import Mathlib.Analysis.Subadditive
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Data.List.Pairwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.List.Rotate

@[expose] public section

/-!
# Upper bounds for separated point sets

We use squared distances and a Boolean characteristic function on the plane.
Only values at the finite configuration in question enter the sum. The lemma
`guarantee_iff` identifies the function `g` by its original extremal property.
-/
namespace Penny
open Finset Filter Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def d2 (p q : Plane) : ℝ := (p.1 - q.1)^2 + (p.2 - q.2)^2

lemma d2_comm (p q : Plane) : d2 p q = d2 q p := by
  unfold d2
  ring

lemma d2_shift (p q t : Plane) : d2 (p + t) (q + t) = d2 p q := by
  simp [d2]

def Separated {A : Type} (x : A → Plane) : Prop :=
  ∀ i j, i ≠ j → 1 ≤ d2 (x i) (x j)

def Free (f : Plane → Bool) : Prop :=
  ∀ p q, f p = true → f q = true → d2 p q ≠ 1

def score {A : Type} [Fintype A] (x : A → Plane) (f : Plane → Bool) : ℕ :=
  ∑ i, (f (x i)).toNat

def Bound (n k : ℕ) : Prop :=
  ∃ x : Fin n → Plane, Separated x ∧ ∀ f, Free f → score x f ≤ k

def g (n : ℕ) : ℕ := sInf { k | Bound n k }

theorem present {A : Type} [Fintype A] {n k : ℕ}
    (hn : Fintype.card A = n) (x : A → Plane) (hx : Separated x)
    (hs : ∀ f, Free f → score x f ≤ k) : Bound n k := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  refine ⟨x ∘ e, ?_, ?_⟩
  · intro i j h
    exact hx _ _ (e.injective.ne h)
  · intro f hf
    exact le_trans (le_of_eq (Fintype.sum_equiv e _ (fun i => (f (x i)).toNat)
      (fun _ => rfl))) (hs f hf)

lemma bounds_add {m n k l : ℕ} (a : Bound m k) (b : Bound n l) :
    Bound (m + n) (k + l) := by
  obtain ⟨x, hx, h⟩ := a
  obtain ⟨y, hy, j⟩ := b
  let B : ℝ := ∑ i, |(x i).1|
  let C : ℝ := ∑ i, |(y i).1|
  let t : Plane := (B + C + 1, 0)
  have gap (i : Fin m) (r : Fin n) : 1 ≤ d2 (x i) (y r + t) := by
    have leB : |(x i).1| ≤ B :=
      single_le_sum (f := fun q => |(x q).1|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have leC : |(y r).1| ≤ C :=
      single_le_sum (f := fun q => |(y q).1|) (fun _ _ => abs_nonneg _) (mem_univ r)
    have g0 : (x i).1 - (y r + t).1 ≤ -1 := by
      change (x i).1 - ((y r).1 + (B + C + 1)) ≤ -1
      linarith [le_abs_self (x i).1, neg_le_abs (y r).1]
    unfold d2
    nlinarith [sq_nonneg ((x i).2 - (y r + t).2)]
  refine present (A := Fin m ⊕ Fin n) (by simp)
    (Sum.elim x (fun r => y r + t)) ?_ ?_
  · rintro (i|i) (r|r) hr
    · exact hx _ _ (fun e => hr (congrArg Sum.inl e))
    · exact gap i r
    · rw [d2_comm]
      exact gap r i
    · simp only [Sum.elim_inr, d2_shift]
      exact hy _ _ (fun e => hr (congrArg Sum.inr e))
  · intro f hf
    have hf' : Free (fun p => f (p + t)) := by
      intro p q hp hq
      rw [← d2_shift p q t]
      exact hf _ _ hp hq
    unfold score
    rw [Fintype.sum_sum_type]
    exact Nat.add_le_add (h f hf) (j _ hf')

lemma bound_self (n : ℕ) : Bound n n := by
  have one : Bound 1 1 := by
    refine ⟨fun _ => (0,0), fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩
    intro f _
    simp [score]
    cases f (0,0) <;> decide
  induction n with
  | zero => exact ⟨fun _ => (0,0), fun i => Fin.elim0 i, by simp [score]⟩
  | succ n ih => exact bounds_add ih one

lemma g_bound (n : ℕ) : Bound n (g n) :=
  Nat.sInf_mem (s := {k | Bound n k}) ⟨n, bound_self n⟩

lemma g_le {n k : ℕ} (h : Bound n k) : g n ≤ k :=
  Nat.sInf_le h

/-- The largest guaranteed number of selected sites. -/
theorem guarantee_iff (n a : ℕ) :
    a ≤ g n ↔ ∀ x : Fin n → Plane, Separated x → ∃ f, Free f ∧ a ≤ score x f := by
  constructor
  · intro h x hx
    by_cases ha : a = 0
    · exact ⟨fun _ => false, by simp [Free], by simp [ha]⟩
    by_contra hb
    have e : Bound n (a - 1) := by
      refine ⟨x, hx, ?_⟩
      intro f hf
      have : ¬ a ≤ score x f := fun p => hb ⟨f, hf, p⟩
      omega
    have := g_le e
    omega
  · intro h
    obtain ⟨x,hx,p⟩ := g_bound n
    obtain ⟨f,hf,z⟩ := h x hx
    exact z.trans (p f hf)

lemma subadd : Subadditive (fun n => (g n : ℝ)) := by
  intro m n
  change (g (m+n) : ℝ) ≤ ↑(g m) + ↑(g n)
  exact_mod_cast g_le (bounds_add (g_bound m) (g_bound n))

lemma bounded : BddBelow (Set.range fun n : ℕ => (g n : ℝ) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  positivity

end
end Penny

/-!
# The extremal function in the question

This identifies the Boolean formulation with the usual formulation using
subsets of the vertex set and Euclidean distance.
-/
namespace Penny
open Finset
noncomputable section

def distance (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1-q.1)^2+(p.2-q.2)^2)

lemma separated_iff {n : ℕ} (x : Fin n → Plane) :
    Separated x ↔ ∀ i j, i ≠ j → 1 ≤ distance (x i) (x j) := by
  simp only [Separated, distance, Real.one_le_sqrt, d2]

lemma marked_card {n : ℕ} (x : Fin n → Plane) (f : Plane → Bool) :
    score x f = (univ.filter (fun i => f (x i) = true)).card := by
  have E (i : Fin n) : (f (x i)).toNat = if f (x i) = true then 1 else 0 := by
    cases f (x i) <;> decide
  simp only [score, E, sum_boole, Nat.cast_id]

/-- Every separated configuration has an independent set of at least `a`
vertices precisely when `a ≤ g n`. -/
theorem extremal (n a : ℕ) :
    a ≤ g n ↔
      ∀ x : Fin n → ℝ × ℝ, (∀ i j, i ≠ j → 1 ≤ distance (x i) (x j)) →
      ∃ s : Finset (Fin n), a ≤ s.card ∧
        ∀ i ∈ s, ∀ j ∈ s, i ≠ j → distance (x i) (x j) ≠ 1 := by
  classical
  rw [guarantee_iff]
  constructor
  · intro h x hx
    obtain ⟨f,hf,hs⟩ := h x ((separated_iff x).mpr hx)
    refine ⟨univ.filter (fun i => f (x i) = true), (marked_card x f) ▸ hs, ?_⟩
    intro i hi j hj _
    have hne := hf _ _ (mem_filter.mp hi).2 (mem_filter.mp hj).2
    simpa only [distance, ne_eq, Real.sqrt_eq_one, d2] using hne
  · intro h x hx
    obtain ⟨s,hs,hq⟩ := h x ((separated_iff x).mp hx)
    let f := fun p : Plane => decide (∃ i ∈ s, x i = p)
    refine ⟨f, ?_, ?_⟩
    · intro p q hp hq'
      simp only [f, decide_eq_true_eq] at hp hq'
      obtain ⟨i,hi,rfl⟩ := hp
      obtain ⟨j,hj,rfl⟩ := hq'
      by_cases e : i = j
      · subst j
        simp [d2]
      have hne := hq i hi j hj e
      simpa only [distance, ne_eq, Real.sqrt_eq_one, d2] using hne
    · rw [marked_card]
      apply hs.trans
      apply card_le_card
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, decide_eq_true (show ∃ r ∈ s, x r = x i from ⟨i,hi,rfl⟩)⟩

end
end Penny

namespace Penny
open Filter Topology
noncomputable section

/-- Subadditivity converts a family of square patches with a linear
boundary loss into a bound for the limit at all positive integers. -/
theorem limit_of_trimmed {a b d : ℕ} (ha : d < a) (hb : 0 < b)
    (patch : ∀ m : ℕ, Bound (a * m * m - d * m) (b * m * m)) :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 c) ∧ c ≤ b / (a : ℝ) := by
  let c := subadd.lim
  refine ⟨c, subadd.tendsto_lim bounded, ?_⟩
  by_contra! h
  have ha₀ : 0 < a := Nat.zero_lt_of_lt ha
  have ha' : 0 < (a : ℝ) := by positivity
  have hc : 0 < c := (by positivity : 0 < (b : ℝ) / a).trans h
  have gap : 0 < c * a - b := sub_pos.mpr ((div_lt_iff₀ ha').mp h)
  obtain ⟨m, hm⟩ := exists_nat_gt ((d : ℝ) * c / (c * a - b))
  have hm' : 0 < m := by
    have : 0 < (m : ℝ) := lt_of_le_of_lt (by positivity) hm
    exact_mod_cast this
  have cut : d*m < a*m*m :=
    Nat.mul_lt_mul_of_pos_right (ha.trans_le (Nat.le_mul_of_pos_right _ hm')) hm'
  have hn := Nat.sub_pos_of_lt cut
  have e := subadd.lim_le_div bounded (n := a*m*m - d*m) hn.ne'
  have z : c * (↑(a*m*m - d*m) : ℝ) ≤ (↑(b*m*m) : ℝ) := by
    refine ((le_div_iff₀ (by positivity : 0 < (↑(a*m*m - d*m) : ℝ))).mp e).trans ?_
    exact_mod_cast g_le (patch m)
  rw [Nat.cast_sub cut.le] at z
  push_cast at z
  have H := mul_lt_mul_of_pos_right ((div_lt_iff₀ gap).mp hm) (by positivity : 0 < (m : ℝ))
  linarith

end
end Penny
