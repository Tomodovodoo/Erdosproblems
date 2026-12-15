module

public import Penny.Lower.Incoming
public import Penny.Lower.Transition

/-!
# The sweep invariant

The unprocessed set is a union of rows, none of them below a processed
row. The active list consists of processed sites with at least one pending
contact, in midpoint order. For a bottom row of the unprocessed set, a
pending contact midpoint is in its projection exactly when the contact
ends in that row.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {F : Frame V} {U W : Finset V} {A : List V} {i j k b : V}

def Pending (F : Frame V) (U : Finset V) (i : V) := i ∉ U ∧ seen F.Touch U i

def Active (F : Frame V) (U : Finset V) (A : List V) :=
  A.Pairwise F.Before ∧ ∀ i ∈ A, Pending F U i

namespace Tracks

variable (T : Tracks F)

structure Remaining (U : Finset V) : Prop where
  whole : ∀ {i}, i ∈ U → ∀ {j}, j ∈ T.row i → j ∈ U
  early : ∀ {i}, i ∈ U → ∀ {j}, j ∉ U → ¬ T.Below i j

def Enters (b i : V) := ∃ j ∈ T.row b, F.Rise i j
def Left (b i : V) := ∀ j, F.Rise i j → F.mid i j < (T.plot b).lo
def Right (b i : V) := ∀ j, F.Rise i j → (T.plot b).hi < F.mid i j

variable {T}

lemma Remaining.distinct (r : T.Remaining U) (hi : i ∉ U) (hj : j ∈ U) :
    T.row i ≠ T.row j := fun h => hi (r.whole hj (T.mem_iff.mpr h))

lemma Remaining.rise (r : T.Remaining U) (hi : i ∉ U) (hj : j ∈ U)
    (e : F.Touch i j) : F.Rise i j := by
  rcases e.cases with h | h | h | h
  · exact (r.distinct hi hj (T.joined h)).elim
  · exact (r.distinct hi hj (T.joined h).symm).elim
  · exact h
  · exact (r.early hj hi (T.above h)).elim

lemma Remaining.pending (r : T.Remaining U) (hi : Pending F U i) :
    ∃ j ∈ U, F.Rise i j := by
  obtain ⟨j,hj,e⟩ := hi.2
  exact ⟨_,hj,r.rise hi.1 hj e⟩

lemma Remaining.target (r : T.Remaining U) (hi : Pending F U i) (e : F.Rise i j) :
    j ∈ U := by
  obtain ⟨k,hk,p⟩ := r.pending hi
  exact r.whole hk (T.mem_iff.mpr (T.upper e p))

lemma Remaining.location (r : T.Remaining U) (hb : b ∈ U) (bot : T.Bottom U b)
    (hi : Pending F U i) (e : F.Rise i j) :
    (T.plot b).Here (F.mid i j) ↔ j ∈ T.row b := by
  constructor
  · intro h
    by_contra hn
    have hj := r.target hi e
    have a := T.midpoint_left e
    have c := T.midpoint_right e
    have below : T.Below i b := by
      rcases lt_or_gt_of_ne (T.apart (r.distinct hi.1 hb) a h) with l | l
      · exact ⟨_,a,h,l⟩
      · exact (r.early hb hi.1 ⟨_,h,a,l⟩).elim
    have above : T.Below b j := by
      have ne : T.row j ≠ T.row b := fun he => hn (T.mem_iff.mpr he)
      rcases lt_or_gt_of_ne (T.apart ne c h) with l | l
      · exact (bot j hj ⟨_,c,h,l⟩).elim
      · exact ⟨_,h,c,l⟩
    exact T.no_middle e h below above
  · intro h
    rw [← T.plot_eq (T.same h)]
    exact T.midpoint_right e

lemma Enters.target (a : T.Enters b i) (e : F.Rise i j) : j ∈ T.row b := by
  obtain ⟨k,hk,p⟩ := a
  exact T.mem_iff.mpr ((T.upper e p).trans (T.same hk))

lemma Enters.here (a : T.Enters b i) (e : F.Rise i j) :
    (T.plot b).Here (F.mid i j) := by
  rw [← T.plot_eq (T.same (a.target e))]
  exact T.midpoint_right e

lemma Left.out (a : T.Left b i) : ¬ T.Enters b i := by
  intro h
  obtain ⟨j,hj,e⟩ := h
  have p : T.Enters b i := ⟨j,hj,e⟩
  exact (a _ e).not_ge (p.here e).1

lemma Right.out (a : T.Right b i) : ¬ T.Enters b i := by
  intro h
  obtain ⟨j,hj,e⟩ := h
  have p : T.Enters b i := ⟨j,hj,e⟩
  exact (a _ e).not_ge (p.here e).2

lemma Remaining.position (r : T.Remaining U) (hb : b ∈ U) (bot : T.Bottom U b)
    (hi : Pending F U i) (hn : ¬ T.Enters b i) : T.Left b i ∨ T.Right b i := by
  have off (j : V) (e : F.Rise i j) :
      F.mid i j < (T.plot b).lo ∨ (T.plot b).hi < F.mid i j := by
    by_contra! h
    exact hn ⟨j,(r.location hb bot hi e).mp h,e⟩
  obtain ⟨k,_,p⟩ := r.pending hi
  rcases off k p with a | a
  · left
    intro j e
    exact (off j e).resolve_right (by
      linarith [(abs_lt.mp p.start).1,(abs_lt.mp e.start).2,T.width b])
  · right
    intro j e
    exact (off j e).resolve_left (by
      linarith [(abs_lt.mp p.start).2,(abs_lt.mp e.start).1,T.width b])

variable [DecidableEq V]

lemma Remaining.remove (r : T.Remaining U) (bot : T.Bottom U b) :
    T.Remaining (U \ (T.row b).toFinset) := by
  constructor
  · intro i hi j hj
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_sdiff.mpr ⟨r.whole hu hj, ?_⟩
    intro h
    exact hn (List.mem_toFinset.mpr (T.mem_iff.mpr
      ((T.same hj).symm.trans (T.same (List.mem_toFinset.mp h)))))
  · intro i hi j hj h
    have hu := (Finset.mem_sdiff.mp hi).1
    by_cases ju : j ∈ U
    · have hrow : j ∈ T.row b := by
        by_contra ne
        exact hj (Finset.mem_sdiff.mpr ⟨ju, fun e => ne (List.mem_toFinset.mp e)⟩)
      exact bot i hu ((T.below_congr rfl (T.same hrow)).mp h)
    · exact r.early hu ju h

lemma Remaining.keep (r : T.Remaining U) (hi : Pending F U i) (hn : ¬ T.Enters b i) :
    Pending F (U \ (T.row b).toFinset) i := by
  obtain ⟨j,hj,p⟩ := r.pending hi
  exact ⟨fun h => hi.1 (Finset.mem_sdiff.mp h).1, j,
    Finset.mem_sdiff.mpr ⟨hj,fun e => hn ⟨_,List.mem_toFinset.mp e,p⟩⟩,p.1⟩

end Tracks

end
end Penny.Rows
