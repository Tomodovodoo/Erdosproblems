module

public import Penny.Lower.Order

/-!
# A cross contact at its midpoint

At the vertical line through a contact midpoint both endpoint rows are
present and no third row lies between them. The comparison uses the full
interval between the two row heights, allowing each height to differ from
its endpoint ordinate by half a scaled unit.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {F : Frame V} {i j k l : V}

namespace Frame

def mid (F : Frame V) (i j : V) := (F.x i + F.x j) / 2

lemma Rise.start (e : F.Rise i j) : |F.mid i j - F.x i| < 1/2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp e.narrow
  unfold mid
  exact abs_lt.mpr (by constructor <;> linarith)

lemma Rise.stop (e : F.Rise i j) : |F.mid i j - F.x j| < 1/2 := by
  obtain ⟨hl,hr⟩ := abs_lt.mp e.narrow
  unfold mid
  exact abs_lt.mpr (by constructor <;> linarith)

lemma Rise.source_lt (a : F.Rise i k) (b : F.Rise j l) (h : F.x i + 1 < F.x j) :
    F.mid i k < F.mid j l := by
  linarith [(abs_lt.mp a.start).2, (abs_lt.mp b.start).1]

lemma Rise.target_lt (a : F.Rise i k) (b : F.Rise j l) (h : F.x k + 1 < F.x l) :
    F.mid i k < F.mid j l := by
  linarith [(abs_lt.mp a.stop).2, (abs_lt.mp b.stop).1]

/-- Every upward contact of the first vertex precedes every upward
contact of the second, with ties permitted between different rows. -/
def Before (F : Frame V) (i j : V) : Prop :=
  i ≠ j ∧ ∀ k l, F.Rise i k → F.Rise j l → F.mid i k ≤ F.mid j l

lemma before_of_gap (h : F.x i + 1 < F.x j) : F.Before i j := by
  refine ⟨?_, fun _ _ a b => (a.source_lt b h).le⟩
  rintro rfl
  linarith

lemma Before.increasing (h : F.Before i j) (a : F.Rise i k) (b : F.Rise j k) : F.x i < F.x j := by
  have e := h.2 k k a b
  unfold mid at e
  exact lt_of_le_of_ne (by linarith) (a.lower_x b h.1)

end Frame

private lemma half_bound {x y d : ℝ} (e : len x y = 4) (a : -y/2 ≤ d) (b : d ≤ y/2) :
    len (x/2) d ≤ 1 := by
  have s : d^2 ≤ (y/2)^2 := sq_le_sq' (by linarith) b
  unfold len at e ⊢
  linarith

namespace Tracks
variable (T : Tracks F)

lemma midpoint_left (e : F.Rise i j) : (T.plot i).Here (F.mid i j) :=
  (T.near i e.start.le).1

lemma midpoint_right (e : F.Rise i j) : (T.plot j).Here (F.mid i j) :=
  (T.near j e.stop.le).1

lemma above (e : F.Rise i j) : T.Below i j := by
  obtain ⟨hl,a⟩ := T.near i e.start.le
  obtain ⟨hr,b⟩ := T.near j e.stop.le
  exact ⟨_,hl,hr,by linarith [(abs_le.mp a).2,(abs_le.mp b).1,e.2]⟩

lemma no_middle (e : F.Rise i j) (h : (T.plot k).Here (F.mid i j))
    (a : T.Below i k) (b : T.Below k j) : False := by
  obtain ⟨hi,ui⟩ := T.near i e.start.le
  obtain ⟨hj,uj⟩ := T.near j e.stop.le
  have l := a.lt hi h
  have r := b.lt h hj
  let z := (T.plot k).y (F.mid i j)
  rcases le_total z ((F.y i + F.y j)/2) with ha | ha
  · have x := T.clear a.ne h
    rw [show F.x i - F.mid i j = (F.x i - F.x j)/2 by unfold Frame.mid; ring] at x
    exact x.not_ge (by
      have u : len (F.x i - F.x j) (F.y j - F.y i) = 4 := by
        unfold len
        have v := e.1
        unfold Frame.Touch len at v
        linarith
      dsimp [z] at ha
      apply half_bound u <;> linarith [e.2,(abs_le.mp ui).1])
  · have x := T.clear (Ne.symm b.ne) h
    rw [show F.x j - F.mid i j = (F.x j - F.x i)/2 by unfold Frame.mid; ring] at x
    dsimp [z] at ha
    exact x.not_ge (by
      apply half_bound e.1 <;> linarith [e.2,(abs_le.mp uj).2])

end Tracks

end
end Penny.Rows
