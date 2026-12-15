module

public import Penny.Lower.Cut

/-!
# The independence bound in a frame

The inductive quantity is the worst admissible average of the largest
compatible independent set in the remaining rows. Each row contributes
at least its length times the golden constant.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {F : Frame V} {U : Finset V} {A L M H : List V} {i j b : V}

namespace Tracks

variable {T : Tracks F} [DecidableEq V]

lemma Division.transfer (d : T.Division U b L M H) (r : T.Remaining U) (hb : b ∈ U) :
    Update F.Touch F.Share (T.row b) L M H (U \ (T.row b).toFinset) := by
  have sp := T.spaced b
  have avoid (i : V) (p : Pending F U i) (h : ¬ T.Enters b i)
      (j : V) (hj : j ∈ T.row b) (e : F.Touch i j) : False :=
    h ⟨j,hj,r.rise p.1 (r.whole hb hj) e⟩
  have same (i j : V) (a : T.Enters b i) (e : F.Share i j) : T.Enters b j := by
    obtain ⟨k,u,v⟩ := e
    exact ⟨k,a.target u,v⟩
  have ord := (List.pairwise_append.mp (List.pairwise_append.mp d.old.1).2.1).1
  refine ⟨F.no_loop, fun _ hj h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hj),
    sp.touch,sp.share, incoming_interface sp ord d.middle ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact r.rise (d.pm hi).1 (r.whole hb hj)
  · exact fun i hi => avoid i (d.pl hi) (d.left _ hi).out
  · exact fun i hi => avoid i (d.ph hi) (d.right _ hi).out
  · intro i hi j hj e
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hj
    exact hn (List.mem_toFinset.mpr ((d.middle i hi).target (r.rise (d.pm hi).1 hu e)))
  · rintro i hi j hj ⟨k,u,v⟩
    exact (d.left i hi).out (same j i (d.middle j hj) ⟨k,v,u⟩)
  · exact fun i hi j hj e => (d.right j hj).out (same i j (d.middle i hi) e)
  · exact fun i hi j hj => Division.separate (d.left i hi) (d.right j hj)
  · exact fun i hi j hj e =>
      r.distinct (d.pl hi).1 (r.whole hb (mem_outgoing.mp hj).1) (T.share e)
  · exact fun i hi j hj e =>
      r.distinct (d.ph hj).1 (r.whole hb (mem_outgoing.mp hi).1) (T.share e).symm

theorem estimate (r : T.Remaining U) (a : Active F U A) :
    p * U.card ≤ worst F.Share A (best F.Touch U) := by
  induction U using Finset.strongInductionOn generalizing A with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · have nil : A = [] := by
        by_contra hn
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
        obtain ⟨j,hj,_⟩ := (a.2 _ hi).2
        exact Finset.notMem_empty j hj
      rw [nil, worst_nil, Finset.card_empty, Nat.cast_zero, mul_zero]
      unfold best
      exact Nat.cast_nonneg _
    obtain ⟨b,hb,bot⟩ := T.bottom U hu
    obtain ⟨L,M,H,rfl,d⟩ := r.split hb bot a
    have sub : (T.row b).toFinset ⊆ U := fun _ h => r.whole hb (List.mem_toFinset.mp h)
    have ne : (T.row b).toFinset.Nonempty := ⟨_,List.mem_toFinset.mpr (T.mem b)⟩
    have tail := ih _ (Finset.sdiff_ssubset sub ne) (r.remove bot) (d.next r hb)
    have step := (d.transfer r hb).pay
    rw [Finset.union_sdiff_of_subset sub] at step
    have card := Finset.card_sdiff_add_card_eq_card sub
    rw [List.toFinset_card_of_nodup (T.spaced b).nodup] at card
    have size := congrArg (fun n : ℕ => p * (n : ℝ)) card
    simp only [Nat.cast_add,mul_add] at size
    linarith

end Tracks

/-- An independent set of the claimed size, with no restriction on the
number of sites, rows, contacts or breaks. -/
theorem Frame.independent [Fintype V] (F : Frame V) :
    ∃ s : Finset V, p * Fintype.card V ≤ (s.card : ℝ) ∧ Avoid F.Touch s s := by
  classical
  obtain ⟨T⟩ := tracks_exist F
  have r : T.Remaining Finset.univ := ⟨fun {_} _ {_} _ => Finset.mem_univ _, by simp⟩
  have a : Active F Finset.univ [] := ⟨List.Pairwise.nil,by simp⟩
  have h := Tracks.estimate r a
  rw [worst_nil,Finset.card_univ] at h
  obtain ⟨s,_,safe,_,e⟩ := best_le_witness F.Touch Finset.univ ∅
  exact ⟨s,h.trans_eq e,safe⟩

end
end Penny.Rows
