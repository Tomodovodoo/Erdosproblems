module

public import Penny.Lower.Middle

/-!
# The interface of an incoming row

The active order compares all upward contacts of one site to all upward
contacts of the next. Equal midpoint projections are allowed. A whole
upper row has gaps strictly greater than one, so two different targets
are always met in the row order. This also precludes an intervening
site between two incoming sites with the same target.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {F : Frame V} {D M : List V} {i j k l : V}

private lemma fans_of_triples {C R S : V → V → Prop} (order : M.Pairwise S)
    (link : ∀ i ∈ M, ∀ j ∈ M, ∀ k ∈ D, C i k → C j k → R i j)
    (gap : ∀ i ∈ M, ∀ j ∈ M, ∀ l ∈ M, S i j → S j l →
      ∀ k ∈ D, C i k → C l k → False) : Fans C R M D := by
  intro i t hi k hk a j hj b
  have p := order.sublist hi.sublist
  have mi := hi.subset (List.mem_cons_self ..)
  have s (l : V) (hl : l ∈ t) : l ∈ M := hi.subset (List.mem_cons_of_mem _ hl)
  have r := link i mi j (s _ hj) k hk a b
  cases t with
  | nil => simp at hj
  | cons l t =>
    have step := List.rel_of_pairwise_cons p (List.mem_cons_self ..)
    have ml := s _ (List.mem_cons_self ..)
    have imposs (w : V) (hw : w ∈ t) : ¬ C w k :=
      gap _ mi _ ml _ (s _ (List.mem_cons_of_mem _ hw)) step
        (List.rel_of_pairwise_cons (List.pairwise_cons.mp p).2 hw) _ hk a
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_,rfl,r,imposs⟩
    · exact (imposs _ hj b).elim

lemma incoming_interface (sp : Spaced F D) (order : M.Pairwise F.Before)
    (into : ∀ i ∈ M, ∃ j ∈ D, F.Rise i j)
    (up : ∀ i ∈ M, ∀ j ∈ D, F.Touch i j → F.Rise i j) :
    Interface F.Touch F.Share solid M D := by
  refine ⟨F.touch_symm, order.imp fun h => h.1, sp.nodup, ?_, ?_, ?_⟩
  · apply fans_of_triples order
    · intro i hi j hj k hk a b
      exact ⟨k,up _ hi _ hk a,up _ hj _ hk b⟩
    intro i hi j hj l hl ij jl k hk a b
    have e := up _ hi _ hk a
    have f := up _ hl _ hk b
    obtain ⟨w, hw, d⟩ := into j hj
    have eq : k = w := by
      by_contra ne
      rcases sp.gap hk hw ne with h | h
      · exact (f.target_lt d h).not_ge (jl.2 _ _ d f)
      · exact (d.target_lt e h).not_ge (ij.2 _ _ e d)
    subst w
    have x := ij.increasing e d
    have y := jl.increasing d f
    exact jl.1 ((e.lower d x).right (e.lower f (x.trans y)))
  · apply fans_of_triples (S := fun i j => F.x i + 1 < F.x j) sp
    · exact fun _ _ _ _ _ _ _ _ => trivial
    intro i hi j _ l hl ij jl k hk a b
    have e := up _ hk _ hi a.symm
    have f := up _ hk _ hl b.symm
    linarith [(abs_lt.mp e.narrow).1,(abs_lt.mp f.narrow).2]
  · intro i t hi j u hj l hl w hw a b
    have il := List.rel_of_pairwise_cons (order.sublist hi.sublist) hl
    have jw := List.rel_of_pairwise_cons (List.Pairwise.sublist hj.sublist sp) hw
    have e := up _ (hi.subset (List.mem_cons_self ..)) _
      (hj.subset (List.mem_cons_of_mem _ hw)) a
    have f := up _ (hi.subset (List.mem_cons_of_mem _ hl)) _
      (hj.subset (List.mem_cons_self ..)) b
    exact (f.target_lt e jw).not_ge (il.2 _ _ e f)

end
end Penny.Rows
