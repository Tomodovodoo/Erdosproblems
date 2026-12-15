module

public import Penny.Upper.Boxes

@[expose] public section

/-!
# Certifying all integer translates at once

The two periods are sufficiently close to the horizontal and vertical axes
that it is enough to test a cell against itself and four neighbors.
-/
namespace Penny
set_option autoImplicit false
set_option maxHeartbeats 600000

def here : Box := ⟨-17000,15000,-7000,11000⟩
def along : Box := ⟨0,0,13276,13277⟩
def across : Box := ⟨29306,29307,246,247⟩
def diagonal : Box := ⟨29306,29307,13523,13524⟩
def opposite : Box := ⟨-29307,-29306,13030,13031⟩

structure Valid (u v : P) (t : Tree) : Prop where
  east : along.covers u
  north : across.covers v
  ne : diagonal.covers (u.add v)
  diag_ok : Tree.cross (u.add v) diagonal 16 t t
  se : opposite.covers (u.sub v)
  opposite_ok : Tree.cross (u.sub v) opposite 16 t t
  hull : t.box.inside here
  ranged : t.ranged
  local_ok : t.packed
  east_ok : Tree.cross u along 16 t t
  north_ok : Tree.cross v across 16 t t

noncomputable def offset (u v : P) (i j : ℤ) : Plane :=
  ((i : ℝ) * u.val.1 + (j : ℝ) * v.val.1, (i : ℝ) * u.val.2 + (j : ℝ) * v.val.2)

@[simp] lemma offset_zero (u v : P) : offset u v 0 0 = 0 := by simp [offset]
@[simp] lemma offset_east (u v : P) : offset u v 1 0 = u.val := by simp [offset]
@[simp] lemma offset_north (u v : P) : offset u v 0 1 = v.val := by simp [offset]

lemma offset_sub (u v : P) (i j k l : ℤ) :
    offset u v (i-k) (j-l) = offset u v i j - offset u v k l := by
  ext <;> simp [offset] <;> ring

private lemma horiz {x y : Plane} (h : 1 < x.1 - y.1 ∨ x.1 - y.1 < -1) : 1 < metricSq x y := by
  unfold metricSq
  rcases h with h | h <;> nlinarith [sq_nonneg (x.2 - y.2)]

private lemma vert {x y : Plane} (h : 1 < x.2 - y.2 ∨ x.2 - y.2 < -1) :
    1 < metricSq x y := by
  unfold metricSq
  rcases h with h | h <;> nlinarith [sq_nonneg (x.1 - y.1)]

namespace Valid
variable {u v : P} {t : Tree}

lemma positive (h : Valid u v t) {p q : P} (hp : p ∈ t.pts) (hq : q ∈ t.pts)
    {i j : ℤ} (hij : 0 < i ∨ i = 0 ∧ 0 < j) :
    Safe p q (metricSq (p.val + offset u v i j) q.val) := by
  have U := Box.covers_sound h.east
  have V := Box.covers_sound h.north
  have P₁ := (Tree.located h.ranged hp).enlarge h.hull
  have P₂ := (Tree.located h.ranged hq).enlarge h.hull
  norm_num [Box.Has, along, across, here] at U V P₁ P₂
  have ux : u.val.1 = 0 := by linarith
  have uy : 131 / 10 ≤ u.val.2 := by linarith
  have vx : 29 ≤ v.val.1 := by linarith
  have vy : 0 ≤ v.val.2 := by linarith
  have vy' : v.val.2 ≤ 1 := by linarith
  by_cases h₁ : 2 ≤ j
  · have hj : (2 : ℝ) ≤ j := by exact_mod_cast h₁
    have a := mul_le_mul_of_nonneg_left vx (by linarith : 0 ≤ (j : ℝ))
    apply Safe.far
    apply horiz
    left
    simp only [offset, Prod.fst_add, ux, mul_zero, zero_add]
    linarith
  by_cases h₂ : j ≤ -2
  · have hj : (j : ℝ) ≤ -2 := by exact_mod_cast h₂
    have a := mul_le_mul_of_nonpos_left vx (by linarith : (j : ℝ) ≤ 0)
    apply Safe.far
    apply horiz
    right
    simp only [offset, Prod.fst_add, ux, mul_zero, zero_add]
    linarith
  rcases hij with hi|⟨rfl,hj⟩
  · have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (show (1 : ℤ) ≤ i by omega)
    have hu := mul_le_mul_of_nonneg_left uy (by linarith : 0 ≤ (i : ℝ))
    rcases (show j = -1 ∨ j = 0 ∨ j = 1 by omega) with rfl|rfl|rfl
    · by_cases hi1 : i = 1
      · subst i
        rw [show offset u v 1 (-1) = (u.sub v).val by
              ext <;> simp [offset] <;> ring]
        exact Tree.cross_sound (Box.covers_sound h.se) h.ranged h.ranged h.opposite_ok hp hq
      have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (show (2 : ℤ) ≤ i by omega)
      apply Safe.far
      apply vert
      left
      simp only [offset, Prod.snd_add, Int.cast_neg, Int.cast_one, neg_one_mul]
      linarith
    · by_cases hi1 : i = 1
      · subst i
        rw [offset_east]
        exact Tree.cross_sound (Box.covers_sound h.east) h.ranged h.ranged h.east_ok hp hq
      have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (show (2 : ℤ) ≤ i by omega)
      apply Safe.far
      apply vert
      left
      simp only [offset, Prod.snd_add, Int.cast_zero, zero_mul, add_zero]
      linarith
    · by_cases hi1 : i = 1
      · subst i
        rw [show offset u v 1 1 = (u.add v).val by
              ext <;> simp [offset]]
        exact Tree.cross_sound (Box.covers_sound h.ne) h.ranged h.ranged h.diag_ok hp hq
      have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (show (2 : ℤ) ≤ i by omega)
      apply Safe.far
      apply vert
      left
      simp only [offset, Prod.snd_add, Int.cast_one, one_mul]
      linarith
  · have hj1 : j = 1 := by omega
    subst j
    rw [offset_north]
    exact Tree.cross_sound (Box.covers_sound h.north) h.ranged h.ranged h.north_ok hp hq

theorem between (h : Valid u v t) {p q : P} (hp : p ∈ t.pts) (hq : q ∈ t.pts)
    {i j k l : ℤ} (ne : i ≠ k ∨ j ≠ l) :
    Safe p q (metricSq (p.val + offset u v i j) (q.val + offset u v k l)) := by
  have step {a b : P} (ha : a ∈ t.pts) (hb : b ∈ t.pts)
      {r s x y : ℤ} (hxy : 0 < r - x ∨ r - x = 0 ∧ 0 < s - y) :
      Safe a b (metricSq (a.val + offset u v r s) (b.val + offset u v x y)) := by
    have z := h.positive ha hb hxy
    rw [offset_sub] at z
    rwa [← metricSq_shift _ _ (offset u v x y), add_assoc, sub_add_cancel] at z
  by_cases e : 0 < i-k ∨ i-k = 0 ∧ 0 < j-l
  · exact step hp hq e
  rw [metricSq_comm]
  exact Safe.swap (step hq hp (by omega))

end Valid

abbrev PatchIndex (m : ℕ) (t : Tree) := Fin m × Fin m × Fin t.pts.length

noncomputable def patch (u v : P) (t : Tree) (m : ℕ) (i : PatchIndex m t) : Plane :=
  physical ((t.pts.get i.2.2).val + offset u v i.1.val i.2.1.val)

theorem Valid.safe {u v : P} {t : Tree} (h : Valid u v t) (m : ℕ)
    (a b : PatchIndex m t) (ne : a ≠ b) :
    Safe (t.pts.get a.2.2) (t.pts.get b.2.2)
      (d2 (patch u v t m a) (patch u v t m b)) := by
  rcases a with ⟨i,j,p⟩
  rcases b with ⟨k,l,q⟩
  simp only [patch, physical_d2]
  by_cases eq : i = k ∧ j = l
  · obtain ⟨rfl,rfl⟩ := eq
    rw [metricSq_shift]
    have w := Tree.packed_sound h.ranged h.local_ok
    rcases lt_or_gt_of_ne (show p ≠ q from fun e => ne (by rw [e])) with a|a
    · exact w.rel_get_of_lt a
    · rw [metricSq_comm]
      exact Safe.swap (w.rel_get_of_lt a)
  exact h.between (List.get_mem ..) (List.get_mem ..) (by omega)

end Penny
