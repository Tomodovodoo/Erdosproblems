module

public import Penny.Lower.Clearance

/-!
# Ordering the rows

On the intersection of two horizontal projections the curves have a fixed
vertical order. A nonempty finite set of rows has a bottom row. Remove a
row with smallest right endpoint and consider a bottom row of what is
left. If the removed row lies below it, the removed row itself is bottom,
since all its neighbours meet at its right endpoint.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {F : Frame V} {i j k : V} {s t : ℝ} {c : Curve}

lemma Curve.Here.between (hs : c.Here s) (ht : c.Here t) {u : ℝ} (h : u ∈ Set.Icc s t) :
    c.Here u := ⟨hs.1.trans h.1, h.2.trans ht.2⟩

namespace Tracks

variable (T : Tracks F)

lemma apart (e : T.row i ≠ T.row j) (hi : (T.plot i).Here t) (hj : (T.plot j).Here t) :
    (T.plot i).y t ≠ (T.plot j).y t := by
  intro eq
  have a := (T.spec i).trace _ hi
  rw [eq] at a
  exact a.apart ((T.spec j).trace _ hj) fun _ hx _ hy h =>
    e ((T.same hx).symm.trans ((congrArg T.row h).trans (T.same hy)))

lemma clear (e : T.row i ≠ T.row j) (hj : (T.plot j).Here t) :
    1 < len (F.x i - t) (F.y i - (T.plot j).y t) :=
  ((T.spec j).trace _ hj).clear (fun h => e (T.same h))

def Below (i j : V) : Prop :=
  ∃ t, (T.plot i).Here t ∧ (T.plot j).Here t ∧ (T.plot i).y t < (T.plot j).y t

lemma below_congr {a b : V} (ha : T.row i = T.row a) (hb : T.row j = T.row b) :
    T.Below i j ↔ T.Below a b := by
  unfold Below
  rw [T.plot_eq ha, T.plot_eq hb]

variable {T}

lemma Below.ne (e : T.Below i j) : T.row i ≠ T.row j := by
  obtain ⟨t, _, _, h⟩ := e
  intro eq
  rw [T.plot_eq eq] at h
  exact lt_irrefl _ h

lemma Below.lt (e : T.Below i j) (hi : (T.plot i).Here t) (hj : (T.plot j).Here t) :
    (T.plot i).y t < (T.plot j).y t := by
  have ne := e.ne
  obtain ⟨s, ai, aj, hs⟩ := e
  by_contra! h
  let f := fun u => (T.plot i).y u - (T.plot j).y u
  have cf : Continuous f := (T.spec i).lip.cont.sub (T.spec j).lip.cont
  have z : (0 : ℝ) ∈ Set.Icc (f s) (f t) :=
    ⟨sub_nonpos.mpr hs.le, sub_nonneg.mpr h⟩
  rcases le_total s t with le | le
  · obtain ⟨u, hu, eq⟩ := intermediate_value_Icc le cf.continuousOn z
    exact T.apart ne (ai.between hi hu) (aj.between hj hu) (sub_eq_zero.mp eq)
  · obtain ⟨u, hu, eq⟩ := intermediate_value_Icc' le cf.continuousOn z
    exact T.apart ne (hi.between ai hu) (hj.between aj hu) (sub_eq_zero.mp eq)

lemma Below.asymm (e : T.Below i j) : ¬ T.Below j i := by
  rintro ⟨_, hj, hi, h⟩
  exact h.not_ge (e.lt hi hj).le

lemma Below.left (e : T.Below i j) : (T.plot i).lo ≤ (T.plot j).hi := by
  obtain ⟨_, hi, hj, _⟩ := e
  exact hi.1.trans hj.2

lemma Below.right (e : T.Below i j) : (T.plot j).lo ≤ (T.plot i).hi := by
  obtain ⟨_, hi, hj, _⟩ := e
  exact hj.1.trans hi.2

lemma Below.chain (e : T.Below i j) (d : T.Below j k)
    (a : (T.plot j).hi ≤ (T.plot i).hi) (b : (T.plot j).hi ≤ (T.plot k).hi) :
    T.Below i k := by
  have ai : (T.plot i).Here (T.plot j).hi := ⟨e.left, a⟩
  have ak : (T.plot k).Here (T.plot j).hi := ⟨d.right, b⟩
  have aj : (T.plot j).Here (T.plot j).hi := ⟨by linarith [T.width j], le_rfl⟩
  exact ⟨_, ai, ak, (e.lt ai aj).trans (d.lt aj ak)⟩

variable (T)

def Bottom (U : Finset V) (b : V) : Prop := ∀ i ∈ U, ¬ T.Below i b

theorem bottom (U : Finset V) (h : U.Nonempty) : ∃ b ∈ U, T.Bottom U b := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    obtain ⟨a, ha, min⟩ := Finset.exists_min_image U (fun i => (T.plot i).hi) h
    by_cases bot : T.Bottom U a
    · exact ⟨a,ha,bot⟩
    unfold Bottom at bot
    push Not at bot
    obtain ⟨i,hi,e⟩ := bot
    have ne : i ≠ a := fun h => e.ne (congrArg _ h)
    obtain ⟨b,hb,hb'⟩ := ih _ (Finset.erase_ssubset ha)
      ⟨i, Finset.mem_erase.mpr ⟨ne,hi⟩⟩
    have bu := (Finset.mem_erase.mp hb).2
    refine ⟨b,bu,?_⟩
    intro k hk p
    by_cases eq : k = a
    · subst k
      exact hb' _ (Finset.mem_erase.mpr ⟨ne,hi⟩) (e.chain p (min _ hi) (min _ bu))
    · exact hb' k (Finset.mem_erase.mpr ⟨eq,hk⟩) p

end Tracks

end
end Penny.Rows
