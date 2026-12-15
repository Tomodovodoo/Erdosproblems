module

public import Penny.Lower.Boundary
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Passing a row

The payoff of a boundary selection is the largest possible size of a
compatible independent set among the remaining sites. We eliminate one row
at a time. In the proof the left boundary selection is fixed first. The
right part is averaged *after* the inserted row has been chosen.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section
open Classical

variable {V : Type} [DecidableEq V]
variable {C R : V → V → Prop} {D L M H : List V} {U W : Finset V}

lemma Draw.independent {q : Bool} {s : Finset V}
    (sym : ∀ i j, C i j → C j i) (irr : ∀ i, ¬ C i i)
    (hn : D.Nodup) (hs : Short C D) (h : Draw solid D q s) : Avoid C s s := by
  induction h with
  | nil => simp [Avoid]
  | @cons x xs q b t s start step tail ih =>
    have ht := ih hn.of_cons hs.cons
    have ne (hb : b = true) (j : V) (hj : j ∈ s) : ¬ C x j := by
      intro hxj
      obtain ⟨l, rfl⟩ := hs x xs (List.suffix_refl _) j (tail.mem hj) hxj
      have et : t = true := (step (link_cons.mpr trivial)).trans hb
      subst t
      exact tail.forced hn.of_cons.notMem hj
    intro i hi j hj
    rcases mem_put.mp hi with ⟨rfl, e⟩ | his <;>
      rcases mem_put.mp hj with ⟨rfl, e'⟩ | hjs
    · exact irr _
    · exact ne e _ hjs
    · exact fun h => ne e' _ his (sym _ _ h)
    · exact ht _ his _ hjs

def seen (C : V → V → Prop) (W : Finset V) (i : V) := ∃ j ∈ W, C i j

def outgoing (C : V → V → Prop) (W : Finset V) (D : List V) : List V :=
  D.filter fun i => decide (seen C W i)

omit [DecidableEq V] in
@[simp] lemma mem_outgoing {i : V} : i ∈ outgoing C W D ↔ i ∈ D ∧ seen C W i := by
  simp [outgoing]

/-- Every realization counted by the optimum has to avoid the entire
chosen boundary `b`. Internal independence of `b` is immaterial here. -/
def choices (C : V → V → Prop) (U b : Finset V) : Finset (Finset V) :=
  U.powerset.filter fun s => Avoid C s s ∧ Avoid C b s

def best (C : V → V → Prop) (U b : Finset V) : ℝ :=
  ((choices C U b).sup Finset.card : ℕ)

omit [DecidableEq V] in
lemma best_le_witness (C : V → V → Prop) (U b : Finset V) :
    ∃ s ⊆ U, Avoid C s s ∧ Avoid C b s ∧ best C U b = s.card := by
  have ne : (choices C U b).Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Avoid]⟩⟩
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup _ ne Finset.card
  obtain ⟨hu, ha, hb⟩ := Finset.mem_filter.mp hs
  exact ⟨s, Finset.mem_powerset.mp hu, ha, hb, congrArg Nat.cast he⟩

omit [DecidableEq V] in
lemma le_best {b s : Finset V} (hu : s ⊆ U) (ha : Avoid C s s) (hb : Avoid C b s) :
    (s.card : ℝ) ≤ best C U b := by
  have hs : s ∈ choices C U b := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hu, ha, hb⟩
  unfold best
  exact_mod_cast (Finset.le_sup (f := Finset.card) hs)

/-- Geometric facts used at one step. The new row is `D` and the sites
after it are `W`. The middle of the old list is precisely `M`. -/
structure Update (C R : V → V → Prop) (D L M H : List V) (W : Finset V) : Prop where
  irr : ∀ i, ¬ C i i
  fresh : ∀ i ∈ D, i ∉ W
  inside : Short C D
  links : Short R D
  incoming : Interface C R solid M D
  leftClear : Apart C L D
  rightClear : Apart C H D
  finished : ∀ i ∈ M, ∀ j ∈ W, ¬ C i j
  lm : Apart R L M
  mh : Apart R M H
  lh : Apart R L H
  ld : Apart R L (outgoing C W D)
  dh : Apart R (outgoing C W D) H

namespace Update

lemma combine (u : Update C R D L M H W) {l m h d : Finset V}
    (hl : ∀ i ∈ l, i ∈ L) (hm : ∀ i ∈ m, i ∈ M) (hh : ∀ i ∈ h, i ∈ H)
    (hd : Draw solid D false d) (safe : Avoid C m d) :
    (d.card : ℝ) + best C W (l ∪ (d.filter (seen C W) ∪ h)) ≤
      best C (D.toFinset ∪ W) (l ∪ (m ∪ h)) := by
  have hd' := hd.independent u.incoming.sym u.irr u.incoming.nodupR u.inside
  obtain ⟨s, hs, hs', hb, e⟩ := best_le_witness C W (l ∪ (d.filter (seen C W) ∪ h))
  have ds : Disjoint d s := Finset.disjoint_left.mpr fun _ hi hj =>
    u.fresh _ (hd.mem hi) (hs hj)
  have sep : Avoid C d s := by
    intro i hi j hj hij
    have keep : seen C W i := ⟨j, hs hj, hij⟩
    exact hb i (by simp [hi, keep]) j hj hij
  rw [e, ← Nat.cast_add, ← Finset.card_union_of_disjoint ds]
  apply le_best
  · exact Finset.union_subset_union (fun _ hi => List.mem_toFinset.mpr (hd.mem hi)) hs
  · intro i hi j hj
    rcases Finset.mem_union.mp hi with hi | hi <;> rcases Finset.mem_union.mp hj with hj | hj
    · exact hd' i hi j hj
    · exact sep i hi j hj
    · exact fun he => sep _ hj _ hi (u.incoming.sym _ _ he)
    · exact hs' i hi j hj
  · intro i hi j hj
    simp only [Finset.mem_union] at hi hj
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj
    · exact u.leftClear i (hl _ hi) j (hd.mem hj)
    · exact hb i (by simp [hi]) j hj
    · exact safe i hi j hj
    · exact u.finished i (hm _ hi) j (hs hj)
    · exact u.rightClear i (hh _ hi) j (hd.mem hj)
    · exact hb i (by simp [hi]) j hj

lemma middle (u : Update C R D L M H W) {l : Finset V} (hl : ∀ i ∈ l, i ∈ L) :
    p * D.length + worst R (outgoing C W D)
      (fun d => worst R H (fun h => best C W (l ∪ (d ∪ h)))) ≤
    worst R M (fun m => worst R H (fun h => best C (D.toFinset ∪ W) (l ∪ (m ∪ h)))) := by
  let f (m : Finset V) := worst R H (fun h => best C (D.toFinset ∪ W) (l ∪ (m ∪ h)))
  let g (d : Finset V) := worst R H (fun h => best C W (l ∪ (d ∪ h)))
  obtain ⟨q, hq⟩ := worst_eq R M f
  have test : Test C R solid M D q false f
      (fun d => -((d.card : ℝ) + g (d.filter (seen C W)))) := by
    intro m d hm hd safe
    rw [← sub_eq_add_neg, sub_nonneg]
    unfold f g
    rw [← worst_add]
    apply worst_mono
    exact fun _ hh => u.combine hl (fun _ => hm.mem) hh hd safe
  have he := u.incoming.paired _ _ _ _ test
  rw [row_neg, row_sum, ← sub_eq_add_neg, sub_nonneg, ← hq] at he
  exact (add_le_add (row_card u.incoming.nodupR).1
    (row_filter (seen C W) u.links false g)).trans he

/-- The expected optimum on the old frontier pays for the row and the
expected optimum on the new frontier. -/
theorem pay (u : Update C R D L M H W) :
    p * D.length + worst R (L ++ (outgoing C W D ++ H)) (best C W) ≤
    worst R (L ++ (M ++ H)) (best C (D.toFinset ∪ W)) := by
  rw [worst_cat (u.ld.append u.lh), worst_cat (u.lm.append u.lh), ← worst_add]
  apply worst_mono
  intro l hl
  rw [worst_cat u.dh, worst_cat u.mh]
  exact u.middle hl

end Update

end
end Penny.Rows
