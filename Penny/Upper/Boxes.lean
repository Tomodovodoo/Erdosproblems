module

public import Penny.Upper.Arithmetic

@[expose] public section

/-!
# Certifying all distances in two finite point lists

Nodes of a binary tree store outward-rounded bounding boxes. A pair of
boxes with a certified gap needs no further work. Any unresolved pair of
leaves must certify the exact distance one in the ring of coordinates, and at most one
of the two sites can be marked.
-/
namespace Penny
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Bounds are expressed in thousandths, before the vertical scaling by √3. -/
structure Box where
  xl : ℤ
  xh : ℤ
  yl : ℤ
  yh : ℤ

namespace Box
def Has (B : Box) (p : Plane) : Prop :=
  B.xl ≤ p.1 * (1000 : ℝ) ∧ p.1 * 1000 ≤ B.xh ∧
  B.yl ≤ p.2 * (1000 : ℝ) ∧ p.2 * 1000 ≤ B.yh

def covers (B : Box) (p : P) : Bool :=
  decide (B.xl * 2808000 ≤ p.x.middle - p.x.error) &&
  decide (p.x.middle + p.x.error ≤ B.xh * 2808000) &&
  decide (B.yl * 2808000 ≤ p.y.middle - p.y.error) &&
  decide (p.y.middle + p.y.error ≤ B.yh * 2808000)

theorem covers_sound {B : Box} {p : P} (h : B.covers p) : B.Has p.val := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have x := abs_le.mp p.x.estimate
  have y := abs_le.mp p.y.estimate
  have a' : (B.xl : ℝ) * 2808000 ≤ p.x.middle - (p.x.error : ℝ) := by exact_mod_cast a
  have b' : (p.x.middle : ℝ) + p.x.error ≤ (B.xh : ℝ) * 2808000 := by exact_mod_cast b
  have c' : (B.yl : ℝ) * 2808000 ≤ p.y.middle - (p.y.error : ℝ) := by exact_mod_cast c
  have d' : (p.y.middle : ℝ) + p.y.error ≤ (B.yh : ℝ) * 2808000 := by exact_mod_cast d
  simp only [Has, P.val]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def inside (A B : Box) : Bool :=
  decide (B.xl ≤ A.xl) && decide (A.xh ≤ B.xh) &&
  decide (B.yl ≤ A.yl) && decide (A.yh ≤ B.yh)

theorem Has.enlarge {A B : Box} {p : Plane} (h : A.Has p) (e : A.inside B) :
    B.Has p := by
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := e
  exact ⟨(Int.cast_le.mpr a).trans h.1, h.2.1.trans (Int.cast_le.mpr b),
    (Int.cast_le.mpr c).trans h.2.2.1, h.2.2.2.trans (Int.cast_le.mpr d)⟩

def add (A B : Box) : Box := ⟨A.xl+B.xl, A.xh+B.xh, A.yl+B.yl, A.yh+B.yh⟩

theorem Has.add {A B : Box} {p q : Plane} (h : A.Has p) (g : B.Has q) :
    (A.add B).Has (p+q) := by
  simp only [Has, Box.add, Int.cast_add, Prod.fst_add, Prod.snd_add] at *
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

def gap (al ah bl bh : ℤ) := max 0 (max (al-bh) (bl-ah))

private theorem gap_le {al ah bl bh : ℤ} {x y : ℝ}
    (l : al ≤ x * (1000 : ℝ)) (h : x*1000 ≤ ah)
    (l' : bl ≤ y * (1000 : ℝ)) (h' : y*1000 ≤ bh) :
    (gap al ah bl bh : ℝ)^2 ≤ (x-y)^2 * 1000000 := by
  have lg : 0 ≤ gap al ah bl bh := le_max_left _ _
  have lo : (0 : ℝ) ≤ ↑(gap al ah bl bh) := by exact_mod_cast lg
  have hi : (gap al ah bl bh : ℝ) ≤ |(x-y)*1000| := by
    simp only [gap, Int.cast_max, Int.cast_zero, Int.cast_sub, max_le_iff]
    exact ⟨abs_nonneg _, by linarith [le_abs_self ((x-y)*1000)],
      by linarith [neg_le_abs ((x-y)*1000)]⟩
  have z := pow_le_pow_left₀ lo hi 2
  rw [sq_abs, mul_pow] at z
  norm_num at z
  exact z

def apart (A B : Box) : Bool :=
  let x := gap A.xl A.xh B.xl B.xh
  let y := gap A.yl A.yh B.yl B.yh
  decide (1000000 < x*x + 3*y*y)

theorem apart_sound {A B : Box} {p q : Plane}
    (h : A.apart B) (e : A.Has p) (f : B.Has q) : 1 < metricSq p q := by
  have x := gap_le e.1 e.2.1 f.1 f.2.1
  have y := gap_le e.2.2.1 e.2.2.2 f.2.2.1 f.2.2.2
  simp only [apart, decide_eq_true_eq] at h
  have hr := (Int.cast_lt (R := ℝ)).mpr h
  push_cast at hr
  unfold metricSq
  linarith

def zero : Box := ⟨0,0,0,0⟩

theorem zero_has : zero.Has P.origin.val := by simp [Has, zero]

end Box

inductive Tree where
  | point : Box → P → Tree
  | node : Box → Tree → Tree → Tree

namespace Tree
def box : Tree → Box
  | .point B _ | .node B _ _ => B

def pts : Tree → List P
  | .point _ p => [p]
  | .node _ l r => l.pts ++ r.pts

def ranged : Tree → Bool
  | .point B p => B.covers p
  | .node B l r => l.ranged && r.ranged && l.box.inside B && r.box.inside B

theorem located {t : Tree} (h : t.ranged) {p : P} (hp : p ∈ t.pts) : t.box.Has p.val := by
  induction t with
  | point B z =>
    simp only [pts, List.mem_singleton] at hp
    subst z
    exact Box.covers_sound h
  | node B l r hl hr =>
    simp only [ranged, Bool.and_eq_true] at h
    rcases List.mem_append.mp hp with g|g
    · exact (hl h.1.1.1 g).enlarge h.1.2
    · exact (hr h.1.1.2 g).enlarge h.2

/-- The extra parameters give a translation of the left tree and a box for it. -/
def cross (u : P) (U : Box) : ℕ → Tree → Tree → Bool
  | 0, _, _ => false
  | t+1, l, r => (l.box.add U).apart r.box ||
    match l, r with
    | .point _ p, .point _ q => (p.add u).contact q && !(p.mark && q.mark)
    | .point _ _, .node _ a b => cross u U t l a && cross u U t l b
    | .node _ a b, .point _ _ => cross u U t a r && cross u U t b r
    | .node _ a b, .node _ c d =>
      cross u U t a c && cross u U t a d && cross u U t b c && cross u U t b d

theorem cross_sound {u : P} {U : Box} (hu : U.Has u.val)
    {t : ℕ} {l r : Tree} (hl : l.ranged) (hr : r.ranged)
    (h : cross u U t l r) {p q : P} (hp : p ∈ l.pts) (hq : q ∈ r.pts) :
    Safe p q (metricSq (p.val + u.val) q.val) := by
  induction t generalizing l r with
  | zero => simp [cross] at h
  | succ t ih =>
    rw [cross.eq_def, Bool.or_eq_true] at h
    rcases h with h | h
    · apply Safe.far
      exact Box.apart_sound h ((located hl hp).add hu) (located hr hq)
    cases l with
    | point b a =>
      simp only [pts, List.mem_singleton] at hp
      subst a
      cases r with
      | point b d =>
        simp only [pts, List.mem_singleton] at hq
        subst d
        change ((p.add u).contact q && !(p.mark && q.mark)) = true at h
        rw [Bool.and_eq_true] at h
        refine ⟨?_, ?_⟩
        · simpa only [P.val_add] using (P.contact_sound (p.add u) q h.1).ge
        intro a b
        have bad := h.2
        simp [a, b] at bad
      | node _ c d =>
        simp only [ranged, Bool.and_eq_true] at hr
        simp only [Bool.and_eq_true] at h
        rcases List.mem_append.mp hq with e|e
        · exact ih hl hr.1.1.1 h.1 (by simp [pts]) e
        · exact ih hl hr.1.1.2 h.2 (by simp [pts]) e
    | node _ a b =>
      simp only [ranged, Bool.and_eq_true] at hl
      cases r with
      | point _ _ =>
        simp only [Bool.and_eq_true] at h
        rcases List.mem_append.mp hp with e|e
        · exact ih hl.1.1.1 hr h.1 e hq
        · exact ih hl.1.1.2 hr h.2 e hq
      | node _ c d =>
        simp only [ranged, Bool.and_eq_true] at hr
        simp only [Bool.and_eq_true] at h
        rcases List.mem_append.mp hp with e|e <;> rcases List.mem_append.mp hq with f|f
        · exact ih hl.1.1.1 hr.1.1.1 h.1.1.1 e f
        · exact ih hl.1.1.1 hr.1.1.2 h.1.1.2 e f
        · exact ih hl.1.1.2 hr.1.1.1 h.1.2 e f
        · exact ih hl.1.1.2 hr.1.1.2 h.2 e f

def packed : Tree → Bool
  | .point _ _ => true
  | .node _ l r => l.packed && r.packed && cross P.origin Box.zero 16 l r

theorem packed_sound {t : Tree} (ht : t.ranged) (h : t.packed) :
    t.pts.Pairwise (fun p q => Safe p q (metricSq p.val q.val)) := by
  induction t with
  | point => simp [pts]
  | node B l r hl hr =>
    simp only [ranged, Bool.and_eq_true] at ht
    simp only [packed, Bool.and_eq_true] at h
    rw [pts, List.pairwise_append]
    refine ⟨hl ht.1.1.1 h.1.1, hr ht.1.1.2 h.1.2, ?_⟩
    intro p hp q hq
    simpa using cross_sound Box.zero_has ht.1.1.1 ht.1.1.2 h.2 hp hq

end Tree
end Penny
