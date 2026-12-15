module

public import Penny.Lower.Sweep

/-!
# Cutting and splicing the active list
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {F : Frame V} {U : Finset V} {A L M H : List V} {i j b : V}

private lemma initial (P : V → Prop) {S : V → V → Prop} (order : A.Pairwise S)
    (down : ∀ i ∈ A, ∀ j ∈ A, S i j → P j → P i) :
    ∃ L H, A = L ++ H ∧ (∀ i ∈ L, P i) ∧ ∀ i ∈ H, ¬ P i := by
  induction A with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons a A ih =>
    obtain ⟨rel,p⟩ := List.pairwise_cons.mp order
    by_cases h : P a
    · obtain ⟨L,H,rfl,l,r⟩ := ih p (fun i hi j hj =>
        down i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))
      exact ⟨a :: L,H,rfl,by simpa using And.intro h l,r⟩
    · refine ⟨[],a :: A,rfl,by simp,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact h
      · exact fun pi => h (down _ (List.mem_cons_self ..) _
          (List.mem_cons_of_mem _ hi) (rel _ hi) pi)

namespace Tracks
variable {T : Tracks F}

structure Division (T : Tracks F) (U : Finset V) (b : V) (L M H : List V) : Prop where
  old : Active F U (L ++ (M ++ H))
  left : ∀ i ∈ L, T.Left b i
  middle : ∀ i ∈ M, T.Enters b i
  right : ∀ i ∈ H, T.Right b i

lemma Remaining.split (r : T.Remaining U) (hb : b ∈ U) (bot : T.Bottom U b)
    (a : Active F U A) :
    ∃ L M H, A = L ++ (M ++ H) ∧ T.Division U b L M H := by
  have down (i : V) (_ : i ∈ A) (j : V) (hj : j ∈ A)
      (e : F.Before i j) (p : T.Left b j) : T.Left b i := by
    obtain ⟨l,_,u⟩ := r.pending (a.2 _ hj)
    exact fun k v => (e.2 k l v u).trans_lt (p l u)
  obtain ⟨L,R,rfl,left,rest⟩ := initial _ a.1 down
  have sub := List.subset_append_right L R
  have up (i : V) (hi : i ∈ R) (j : V) (_ : j ∈ R)
      (e : F.Before i j) (p : ¬ T.Right b j) : ¬ T.Right b i := by
    obtain ⟨k,_,v⟩ := r.pending (a.2 _ (sub hi))
    exact fun h => p fun l u => (h k v).trans_le (e.2 k l v u)
  obtain ⟨M,H,rfl,mid,high⟩ := initial _ (List.pairwise_append.mp a.1).2.1 up
  refine ⟨L,M,H,rfl,a,left,?_,fun i hi => not_not.mp (high _ hi)⟩
  intro i hi
  have m := List.mem_append_left H hi
  by_contra hn
  exact ((r.position hb bot (a.2 _ (sub m)) hn).resolve_left (rest _ m) |> mid _ hi)

namespace Division

variable (d : T.Division U b L M H)
include d

lemma pl (hi : i ∈ L) : Pending F U i :=
  d.old.2 _ (List.mem_append_left _ hi)

lemma pm (hi : i ∈ M) : Pending F U i :=
  d.old.2 _ (List.mem_append_right _ (List.mem_append_left _ hi))

lemma ph (hi : i ∈ H) : Pending F U i :=
  d.old.2 _ (List.mem_append_right _ (List.mem_append_right _ hi))

omit d in
lemma separate (l : T.Left b i) (h : T.Right b j) : ¬ F.Share i j := by
  rintro ⟨k,a,c⟩
  linarith [l _ a,h _ c,(abs_lt.mp a.stop).1,(abs_lt.mp c.stop).2,T.width b]

lemma new_order (r : T.Remaining U) (hb : b ∈ U) (W : Finset V) :
    (L ++ (outgoing F.Touch W (T.row b) ++ H)).Pairwise F.Before := by
  obtain ⟨ol, rest, cross⟩ := List.pairwise_append.mp d.old.1
  have oh := (List.pairwise_append.mp rest).2.1
  have od : (T.row b).Pairwise F.Before :=
    List.Pairwise.imp (fun e => Frame.before_of_gap e) (T.spaced b)
  have here {k l} (hk : k ∈ outgoing F.Touch W (T.row b)) (e : F.Rise k l) :
      (T.plot b).Here (F.mid k l) := by
    rw [← T.plot_eq (T.same (mem_outgoing.mp hk).1)]
    exact T.midpoint_left e
  refine List.pairwise_append.mpr ⟨ol,List.pairwise_append.mpr ⟨od.filter _,oh,?_⟩,?_⟩
  · intro i hi j hj
    have hu := r.whole hb (mem_outgoing.mp hi).1
    refine ⟨fun h => (d.ph hj).1 (h ▸ hu),?_⟩
    exact fun _ _ e f => ((here hi e).2.trans_lt (d.right _ hj _ f)).le
  · intro i hi j hj
    rcases List.mem_append.mp hj with hj | hj
    · have hu := r.whole hb (mem_outgoing.mp hj).1
      refine ⟨fun h => (d.pl hi).1 (h.symm ▸ hu),?_⟩
      exact fun _ _ e f => ((d.left _ hi _ e).trans_le (here hj f).1).le
    · exact cross _ hi _ (List.mem_append_right _ hj)

variable [DecidableEq V]

lemma next (r : T.Remaining U) (hb : b ∈ U) :
    let W := U \ (T.row b).toFinset
    Active F W (L ++ (outgoing F.Touch W (T.row b) ++ H)) := by
  refine ⟨d.new_order r hb _,?_⟩
  intro i hi
  simp only [List.mem_append] at hi
  rcases hi with hi | hi | hi
  · exact r.keep (d.pl hi) (d.left _ hi).out
  · obtain ⟨m,e⟩ := mem_outgoing.mp hi
    exact ⟨fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr m),e⟩
  · exact r.keep (d.ph hi) (d.right _ hi).out

end Division
end Tracks

end
end Penny.Rows
