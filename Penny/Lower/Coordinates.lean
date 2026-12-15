module

public import Penny.Basic

/-!
# A generic frame in scaled coordinates

Rotate by a direction with slope `t` and use coordinates in units of
√3/2 horizontally and 1/2 vertically. Then the squared length multiplied
by four is `3*x^2 + y^2`. A contact has length squared four in this
metric. We avoid only contacts with vertical component ±1. The proof
permits equal abscissae and coincident projections of midpoints.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

def len (u v : ℝ) : ℝ := 3 * u ^ 2 + v ^ 2

lemma len_neg (u v : ℝ) : len (-u) (-v) = len u v := by simp [len]

lemma len_rev (u v w z : ℝ) : len (u-v) (w-z) = len (v-u) (z-w) := by
  unfold len
  ring

structure Frame (V : Type) where
  x : V → ℝ
  y : V → ℝ
  sep : ∀ i j, i ≠ j → 4 ≤ len (x j - x i) (y j - y i)
  generic : ∀ i j, len (x j - x i) (y j - y i) = 4 → |y j - y i| ≠ 1

variable {V : Type}

/-- The four forbidden directions of a pair are obtained by solving for
the slope of the rotation. This works also for degenerate configurations. -/
private lemma avoid_slope [Finite V] (u v : V → V → ℝ) (g : ℝ) (hg : 0 < g) :
    ∃ t : ℝ, ∀ i j, u i j ^ 2 + v i j ^ 2 = 1 → ∀ c : ℝ, 0 < c →
      |g * c * (u i j + t * v i j)| = 1 → |c * (v i j - t * u i j)| ≠ 1 := by
  let sign (b : Bool) : ℝ := if b then 1 else -1
  let bad (a : V × V × Bool × Bool) :=
    let x := u a.1 a.2.1
    let y := v a.1 a.2.1
    let i := sign a.2.2.1
    let j := sign a.2.2.2
    (i * y - g * j * x) / (i * x + g * j * y)
  have pick (x : ℝ) (hx : |x| = 1) : ∃ b, sign b = x := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hx with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range bad).bddAbove
  obtain ⟨t, tB⟩ := exists_gt B
  have ht : t ∉ Set.range bad := fun h => tB.not_ge (hB h)
  refine ⟨t, ?_⟩
  intro i j h c hc hx hy
  obtain ⟨b, hb⟩ := pick _ hx
  obtain ⟨d, hd⟩ := pick _ hy
  refine ht ⟨(i, j, b, d), ?_⟩
  simp only [bad, hb, hd]
  apply (div_eq_iff ?_).mpr
  · ring
  · have e : g * c * (u i j + t * v i j) * u i j +
        g * (c * (v i j - t * u i j)) * v i j = g*c := by
      linear_combination (g*c) * h
    rw [e]
    positivity

private lemma scaled (u v t g c : ℝ) (hg : 3 * g^2 = 1) (hc : c^2 * (1 + t^2) = 4) :
    len (g*c*(u+t*v)) (c*(v-t*u)) = 4 * (u^2+v^2) := by
  unfold len
  linear_combination c^2 * (u+t*v)^2 * hg + (u^2+v^2) * hc

theorem frame_exists [Finite V] (z : V → Plane) (hz : Separated z) :
    ∃ F : Frame V, ∀ i j, len (F.x j - F.x i) (F.y j - F.y i) = 4 * d2 (z i) (z j) := by
  let u := fun i j => (z j).1 - (z i).1
  let v := fun i j => (z j).2 - (z i).2
  let g := 1 / Real.sqrt 3
  have gp : 0 < g := by unfold g; positivity
  have hg : 3 * g^2 = 1 := by
    norm_num [g, Real.sq_sqrt]
  obtain ⟨t, ht⟩ := avoid_slope u v g gp
  let c := 2 / Real.sqrt (1 + t^2)
  have cp : 0 < c := by unfold c; positivity
  have hc : c^2 * (1 + t^2) = 4 := by
    unfold c
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  let X := fun i => g*c*((z i).1 + t*(z i).2)
  let Y := fun i => c*((z i).2 - t*(z i).1)
  have ex (i j) : X j - X i = g*c*(u i j+t*v i j) := by unfold X u v; ring
  have ey (i j) : Y j - Y i = c*(v i j-t*u i j) := by unfold Y u v; ring
  have ev (i j) : len (X j-X i) (Y j-Y i) = 4 * d2 (z i) (z j) := by
    rw [ex, ey, scaled _ _ _ _ _ hg hc, d2_comm]
    rfl
  have sep (i j) (h : i ≠ j) : 4 ≤ len (X j-X i) (Y j-Y i) := by
    rw [ev]
    linarith [hz i j h]
  have gen (i j) (he : len (X j-X i) (Y j-Y i) = 4) : |Y j-Y i| ≠ 1 := by
    rw [ex, ey] at he
    rw [ey]
    intro hv
    have hu : u i j ^ 2 + v i j ^ 2 = 1 := by
      linarith [scaled (u i j) (v i j) t g c hg hc]
    apply ht i j hu c cp _ hv
    have hv' := congrArg (fun x : ℝ => x^2) hv
    simp only [sq_abs] at hv'
    unfold len at he
    apply (sq_eq_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [sq_abs]
    linarith
  exact ⟨⟨X,Y,sep,gen⟩, ev⟩

end
end Penny.Rows
