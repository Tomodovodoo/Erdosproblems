module

public import Penny.Upper.Assembly

@[expose] public section

/-!
# Keeping exactly the joints with both incident pieces present

An outward joint at the last row or column is dropped. We sum any weight
on this set of sites by collecting all copies of the same representative.
-/
namespace Penny
open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

def Atom.dir : Atom → Dir
  | .single .. => .here
  | .shared _ _ _ _ d => d

def Dir.keep (m i j : ℕ) : Dir → Bool
  | .here => true
  | .east => decide (i + 1 < m)
  | .north => decide (j + 1 < m)

def Atom.loss (x : Atom) : ℕ :=
  match x.dir with
  | .here => 0
  | _ => 1

abbrev Grid (m : ℕ) (xs : List Atom) := Fin m × Fin m × Fin xs.length

abbrev Inside (m : ℕ) (xs : List Atom) (a : Grid m xs) : Prop :=
  (xs.get a.2.2).dir.keep m a.1.val a.2.1.val = true

abbrev Retained (m : ℕ) (xs : List Atom) := {a : Grid m xs // Inside m xs a}

def perSite (m : ℕ) (w : ℕ → ℕ → Atom → ℕ) (x : Atom) :=
  ∑ i ∈ range m, ∑ j ∈ range m, if x.dir.keep m i j then w i j x else 0

lemma total_get {α : Type} (xs : List α) (w : α → ℕ) :
    total w xs = ∑ i : Fin xs.length, w (xs.get i) := by
  rw [← List.sum_ofFn, ← Function.comp_def w xs.get, ← List.map_ofFn, List.ofFn_get]
  rfl

lemma retained_sum (m : ℕ) (xs : List Atom) (w : ℕ → ℕ → Atom → ℕ) :
    (∑ a : Retained m xs, w a.val.1.val a.val.2.1.val (xs.get a.val.2.2)) =
      total (perSite m w) xs := by
  let g : Grid m xs → ℕ := fun a => w a.1.val a.2.1.val (xs.get a.2.2)
  rw [← Finset.sum_subtype (p := Inside m xs) (univ.filter (Inside m xs))
      (by simp) g, Finset.sum_filter, Fintype.sum_prod_type, total_get]
  simp only [Fintype.sum_prod_type, g, Inside, perSite]
  symm
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]

lemma count_one (m : ℕ) (x : Atom) :
    perSite m (fun _ _ _ => 1) x + x.loss * m = m*m := by
  cases m with
  | zero => simp [perSite]
  | succ m =>
    unfold perSite Atom.loss
    cases x.dir with
    | here => simp [Dir.keep]
    | east =>
      rw [Finset.sum_range_succ]
      simp only [Dir.keep, Nat.succ_lt_succ_iff, decide_eq_true_eq, lt_self_iff_false,
        ↓reduceIte, sum_const_zero, add_zero]
      have h : (∑ i ∈ range m, ∑ _j ∈ range (m+1), if i < m then 1 else 0 : ℕ) =
          m * (m+1) := by
        calc
          _ = ∑ _i ∈ range m, (m+1) := Finset.sum_congr rfl fun i hi => by
            simp [mem_range.mp hi]
          _ = _ := by simp
      rw [h]
      ring
    | north =>
      have h : (∑ j ∈ range (m+1), if Dir.north.keep (m+1) 0 j then 1 else 0 : ℕ) = m := by
        rw [Finset.sum_range_succ]
        simp only [Dir.keep, Nat.succ_lt_succ_iff, decide_eq_true_eq, lt_self_iff_false,
          ↓reduceIte, add_zero]
        calc
          _ = ∑ _j ∈ range m, (1 : ℕ) := Finset.sum_congr rfl fun j hj => by
            simp [mem_range.mp hj]
          _ = _ := by simp
      have hh (i : ℕ) : (∑ j ∈ range (m+1), if Dir.north.keep (m+1) i j then 1 else 0 : ℕ) = m := h
      simp only [hh, sum_const, card_range, smul_eq_mul]
      ring

lemma retained_card (m : ℕ) (xs : List Atom) :
    Fintype.card (Retained m xs) = xs.length*m*m - total Atom.loss xs*m := by
  have b : total (perSite m (fun _ _ _ => 1)) xs + total Atom.loss xs*m = xs.length*m*m := by
    induction xs with
    | nil => simp
    | cons x r ih =>
      simp only [total_cons, List.length_cons]
      rw [Nat.add_mul]
      have h := count_one m x
      linear_combination (norm := ring) h + ih
  have c := retained_sum m xs (fun _ _ _ => 1)
  simp only [sum_const, card_univ, smul_eq_mul, mul_one] at c
  omega

end Penny

namespace Penny
open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

lemma range_next (m : ℕ) (g : ℕ → ℕ) :
    (∑ i ∈ range m, if i+1 < m then g (i+1) else 0) ≤ ∑ i ∈ range m, g i := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ' g]
    simp only [lt_self_iff_false, ↓reduceIte, add_zero]
    apply le_trans _ (Nat.le_add_right _ _)
    apply Finset.sum_le_sum
    intro i _
    split <;> simp

lemma shift_retained (u v : P) (m : ℕ) (d : Dir) (w : Plane → ℕ) :
    (∑ i ∈ range m, ∑ j ∈ range m,
        if d.keep m i j then w (offset u v i j + (step u v d).val) else 0) ≤
      squareSum u v m w := by
  unfold squareSum
  cases d with
  | here => simp [Dir.keep, step]
  | east =>
    have e (i j : ℕ) : offset u v ↑i ↑j + (step u v .east).val =
        offset u v ↑(i+1 : ℕ) ↑j := by
      ext <;> simp [offset, step] <;> ring
    simp only [e, Dir.keep, decide_eq_true_eq]
    rw [Finset.sum_comm, Finset.sum_comm (s := range m) (t := range m)
      (f := fun i j => w (offset u v i j))]
    exact Finset.sum_le_sum fun j _ => range_next m (fun i => w (offset u v i j))
  | north =>
    have e (i j : ℕ) : offset u v ↑i ↑j + (step u v .north).val =
        offset u v ↑i ↑(j+1 : ℕ) := by
      ext <;> simp [offset, step] <;> ring
    simp only [e, Dir.keep, decide_eq_true_eq]
    exact Finset.sum_le_sum fun i _ => range_next m (fun j => w (offset u v i j))

noncomputable def contribution (u v : P) (m : ℕ) (f : Plane → Bool) :=
  perSite m (fun i j x => selected f (offset u v i j) x.site)

theorem charge_retained (u v : P) (m : ℕ) (x : Atom)
    (h : x.check u v) {f : Plane → Bool} (hf : Free f) :
    contribution u v m f x ≤
      squareSum u v m (fun t => total (credit f t) (x.seats u v)) := by
  cases x with
  | single i p =>
    simp [contribution, perSite, Atom.site, Atom.seats, Atom.dir, Dir.keep, squareSum,
      selected, credit, Local.weight, Seat.hit]
  | shared l p a b d =>
    let w := fun t => credit f t ⟨2*l,p,some a⟩
    let z := fun t => credit f t ⟨2*l+1,p.sub (step u v d),some b⟩
    have h0 (t : Plane) : selected f t p ≤ w t + z (t + (step u v d).val) :=
      one_joint (p := p) (a := a) (b := b) (r := step u v d) h hf t l
    simp only [Atom.seats, total_cons, total_nil, add_zero]
    rw [sum_add u v m w z]
    refine le_trans ?_ (Nat.add_le_add (le_refl _) (shift_retained u v m d z))
    unfold contribution perSite squareSum
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    have gate (keep : Bool) (x y z : ℕ) (le : x ≤ y + z) :
        (if keep then x else 0) ≤ y + (if keep then z else 0) := by
      cases keep <;> simp [le]
    exact gate (d.keep m i j) _ _ _ (h0 (offset u v i j))

abbrev pos (xs : List Atom) (m : ℕ) (a : Retained m xs) := (xs.get a.val.2.2).site

noncomputable def trimmed (u v : P) (xs : List Atom) (m : ℕ) (a : Retained m xs) : Plane :=
  physical ((pos xs m a).val + offset u v a.val.1.val a.val.2.1.val)

theorem score_retained (u v : P) (m : ℕ) (xs : List Atom) (f : Plane → Bool) :
    score (trimmed u v xs m) f = total (contribution u v m f) xs :=
  retained_sum m xs (fun i j x => selected f (offset u v i j) x.site)

theorem Certificate.upper_retained {t : Tree} {u v : P} {xs : List Atom} {ps : List Piece}
    {n k : ℕ} (h : Certificate t u v xs ps n k) (m : ℕ) {f : Plane → Bool} (hf : Free f) :
    score (trimmed u v xs m) f ≤ k*m*m := by
  have bound (ys : List Atom) (hy : ys.all (Atom.check u v)) :
      total (contribution u v m f) ys ≤
        squareSum u v m (fun r => total (credit f r) (ys.flatMap (Atom.seats u v))) := by
    induction ys with
    | nil => simp [squareSum]
    | cons x ys ih =>
      rw [List.all_cons, Bool.and_eq_true] at hy
      simp only [total_cons, List.flatMap_cons, total_append]
      rw [sum_add]
      exact Nat.add_le_add (charge_retained u v m x hy.1 hf) (ih hy.2)
  rw [score_retained]
  refine (bound xs h.contacts).trans ?_
  have b (z : Plane) : total (credit f z) (xs.flatMap (Atom.seats u v)) ≤ k := by
    rw [total_ordered _ h.matching, ← h.budget]
    exact sum_pieces h.locals hf z
  refine (sum_mono u v m _ _ b).trans ?_
  simp [squareSum]
  exact le_of_eq (by ring)
end Penny
