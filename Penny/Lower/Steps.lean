module

public import Penny.Lower.Coordinates

/-!
# Horizontal steps and the two-neighbour rule

We allow any step in a small region that contains both ordinary horizontal
contacts and the links between two upper (or two lower) neighbours. To
prove uniqueness, compare the farther vector to the appropriate corner
of the region. This needs just two disk inequalities.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

structure StepVec (x y : ℝ) : Prop where
  long : 1 < x
  short : x < 2
  flat : |y| < 1
  bound : len x y < 12
  disk : len (x-1) (|y|+1) < 4

lemma wide_of_flat {x y : ℝ} (h : 4 ≤ len x y) (hy : |y| < 1) : 1 < |x| := by
  unfold len at h
  have e := (sq_lt_sq₀ (abs_nonneg y) (by norm_num : (0 : ℝ) ≤ 1)).mpr hy
  rw [sq_abs] at e
  apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg x)).mp
  rw [sq_abs]
  linarith

lemma narrow_of_steep {x y : ℝ} (h : len x y = 4) (hy : 1 < y) : |x| < 1 := by
  unfold len at h
  apply abs_lt.mpr
  constructor <;> nlinarith

lemma StepVec.flip {x y : ℝ} (s : StepVec x y) : StepVec x (-y) := by
  exact ⟨s.long, s.short, by simpa using s.flat, by simpa [len] using s.bound,
    by simpa using s.disk⟩

lemma StepVec.unit {x y : ℝ} (hx : 0 < x) (h : len x y = 4) (hy : |y| < 1) :
    StepVec x y := by
  have hw := wide_of_flat h.ge hy
  rw [abs_of_pos hx] at hw
  refine ⟨hw, ?_, hy, by rw [h]; norm_num, ?_⟩
  · unfold len at h
    nlinarith [sq_nonneg y]
  · unfold len at h ⊢
    nlinarith [sq_abs y]

/-- Difference of two unit displacements on the same side of a row. -/
lemma StepVec.pair {x y z w : ℝ} (h : x < z) (u : len x y = 4) (v : len z w = 4)
    (hy : 1 < y) (hw : 1 < w) (sep : 4 ≤ len (z-x) (w-y)) :
    StepVec (z-x) (w-y) := by
  obtain ⟨xl, xr⟩ := abs_lt.mp (narrow_of_steep u hy)
  obtain ⟨zl, zr⟩ := abs_lt.mp (narrow_of_steep v hw)
  unfold len at u v
  have hy2 : y ≤ 2 := by nlinarith [sq_nonneg x]
  have hw2 : w ≤ 2 := by nlinarith [sq_nonneg z]
  have hf : |w-y| < 1 := abs_lt.mpr (by constructor <;> linarith)
  have hl := wide_of_flat sep hf
  rw [abs_of_pos (sub_pos.mpr h)] at hl
  refine ⟨hl, by linarith, hf, ?_, ?_⟩
  · unfold len
    nlinarith [mul_pos (show 0 < z by linarith) (show 0 < x+1 by linarith),
      mul_pos (show 0 < y-1 by linarith) (show 0 < w-1 by linarith)]
  · unfold len
    rcases le_total y w with a | a
    · rw [abs_of_nonneg (sub_nonneg.mpr a)]
      have e1 : (z-x-1)^2 < z^2 := sq_lt_sq' (by linarith) (by linarith)
      have e2 : (w-y+1)^2 < w^2 := sq_lt_sq' (by linarith) (by linarith)
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr a)]
      have e1 : (z-x-1)^2 < (-x)^2 := sq_lt_sq' (by linarith) (by linarith)
      have e2 : (-(w-y)+1)^2 < y^2 := sq_lt_sq' (by linarith) (by linarith)
      linarith

private lemma close_ordered {x y z w : ℝ} (u : StepVec x y) (v : StepVec z w)
    (h : x ≤ z) : len (z-x) (w-y) < 4 := by
  have ex : (z-x)^2 < (z-1)^2 := sq_lt_sq' (by linarith [u.long]) (by linarith [u.long])
  have ey : (w-y)^2 < (|w|+1)^2 := by
    obtain ⟨yl,yr⟩ := abs_lt.mp u.flat
    exact sq_lt_sq' (by linarith [neg_le_abs w]) (by linarith [le_abs_self w])
  have hd := v.disk
  unfold len at hd ⊢
  linarith

lemma StepVec.close {x y z w : ℝ} (u : StepVec x y) (v : StepVec z w) :
    len (z-x) (w-y) < 4 := by
  rcases le_total x z with h | h
  · exact close_ordered u v h
  · rw [len_rev]
    exact close_ordered v u h

namespace Frame

variable {V : Type} (F : Frame V)

def Touch (i j : V) : Prop := len (F.x j-F.x i) (F.y j-F.y i) = 4
def Rise (i j : V) : Prop := F.Touch i j ∧ 1 < F.y j - F.y i
def Step (i j : V) : Prop := StepVec (F.x j-F.x i) (F.y j-F.y i)
def Share (i j : V) : Prop := ∃ k, F.Rise i k ∧ F.Rise j k

variable {F} {i j k : V}

lemma Touch.symm (e : F.Touch i j) : F.Touch j i := by
  unfold Touch
  rw [len_rev]
  exact e

lemma touch_symm (F : Frame V) (i j : V) : F.Touch i j → F.Touch j i := Touch.symm

lemma no_loop (F : Frame V) (i : V) : ¬ F.Touch i i := by simp [Touch, len]

lemma Touch.ne (e : F.Touch i j) : i ≠ j := by
  rintro rfl
  exact F.no_loop i e

lemma Rise.narrow (h : F.Rise i j) : |F.x j - F.x i| < 1 :=
  narrow_of_steep h.1 h.2

lemma Step.gap (h : F.Step i j) : F.x i + 1 < F.x j := by
  have e := StepVec.long h
  linarith

lemma Step.lt (h : F.Step i j) : F.x i < F.x j := by linarith [h.gap]

lemma Step.flat (h : F.Step i j) : |F.y j - F.y i| < 1 := StepVec.flat h
lemma Step.bound (h : F.Step i j) : len (F.x j - F.x i) (F.y j - F.y i) < 12 := StepVec.bound h

lemma Step.right (a : F.Step i j) (b : F.Step i k) : j = k := by
  by_contra e
  have ht := StepVec.close a b
  simp only [sub_sub_sub_cancel_right] at ht
  exact ht.not_ge (F.sep j k e)

lemma Step.left (a : F.Step j i) (b : F.Step k i) : j = k := by
  by_contra e
  have ht := StepVec.close a b
  simp only [sub_sub_sub_cancel_left] at ht
  exact ht.not_ge (F.sep k j (Ne.symm e))

lemma Touch.cases (h : F.Touch i j) :
    F.Step i j ∨ F.Step j i ∨ F.Rise i j ∨ F.Rise j i := by
  rcases lt_or_gt_of_ne (F.generic i j h) with e | e
  · have hw := wide_of_flat (show len _ _ = 4 from h).ge e
    rcases le_total (F.x i) (F.x j) with l | l
    · rw [abs_of_nonneg (sub_nonneg.mpr l)] at hw
      exact .inl (StepVec.unit (by linarith) h e)
    · rw [abs_of_nonpos (sub_nonpos.mpr l)] at hw
      exact .inr (.inl (StepVec.unit (by linarith) h.symm (by rwa [abs_sub_comm])))
  · right; right
    rcases lt_abs.mp e with l | l
    · exact .inl ⟨h, l⟩
    · exact .inr ⟨h.symm, by linarith⟩

lemma Rise.upper (u : F.Rise i j) (v : F.Rise i k) (h : F.x j < F.x k) :
    F.Step j k := by
  have s := F.sep j k (fun e => h.ne (congrArg F.x e))
  have p := StepVec.pair (sub_lt_sub_right h (F.x i)) u.1 v.1 u.2 v.2
  simp only [sub_sub_sub_cancel_right] at p
  exact p s

lemma Rise.lower (u : F.Rise j i) (v : F.Rise k i) (h : F.x j < F.x k) :
    F.Step j k := by
  have s := F.sep j k (fun e => h.ne (congrArg F.x e))
  have p := StepVec.pair (sub_lt_sub_left h (F.x i)) v.1 u.1 v.2 u.2
  simp only [sub_sub_sub_cancel_left] at p
  exact p s

lemma Rise.upper_x (u : F.Rise i j) (v : F.Rise i k) (h : j ≠ k) : F.x j ≠ F.x k := by
  intro e
  have s := F.sep j k h
  have hu : len _ _ = 4 := u.1
  have hv : len _ _ = 4 := v.1
  unfold len at s hu hv
  rw [e] at s hu
  nlinarith [u.2, v.2, sq_nonneg (F.x k - F.x i)]

lemma Rise.lower_x (u : F.Rise j i) (v : F.Rise k i) (h : j ≠ k) : F.x j ≠ F.x k := by
  intro e
  have s := F.sep j k h
  have hu : len _ _ = 4 := u.1
  have hv : len _ _ = 4 := v.1
  unfold len at s hu hv
  rw [e] at s hu
  nlinarith [u.2, v.2, sq_nonneg (F.x i - F.x k)]

end Frame
end
end Penny.Rows
