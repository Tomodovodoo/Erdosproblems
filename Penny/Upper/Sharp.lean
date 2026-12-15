module

public import Penny.Upper.Trimming

@[expose] public section

/-!
# Sharpness for this family

The bits carried by the point coordinates specify a periodic selection.
The separation certificate rules out contacts between selected sites. All
marked ordinary sites survive on the boundary of every finite patch.
-/
namespace Penny
open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

def Atom.witness : Atom → ℕ
  | .single _ p => p.mark.toNat
  | .shared .. => 0

def Sharp (n k : ℕ) : Prop :=
  ∃ x : Fin n → Plane, Separated x ∧
    (∀ f, Free f → score x f ≤ k) ∧ (∃ f, Free f ∧ score x f = k)

theorem Sharp.bound {n k : ℕ} (h : Sharp n k) : Bound n k := by
  obtain ⟨x, a, b, _⟩ := h
  exact ⟨x, a, b⟩

lemma present_sharp {A : Type} [Fintype A] {n k : ℕ} (hn : Fintype.card A = n)
    (x : A → Plane) (hx : Separated x) (hi : ∀ f, Free f → score x f ≤ k)
    (lo : ∃ f, Free f ∧ k ≤ score x f) : Sharp n k := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  have E (f : Plane → Bool) : score (x ∘ e) f = score x f :=
    Fintype.sum_equiv e _ (fun i => (f (x i)).toNat) (fun _ => rfl)
  refine ⟨x ∘ e, fun i j h => hx _ _ (e.injective.ne h), ?_, ?_⟩
  · intro f hf
    rw [E]
    exact hi f hf
  obtain ⟨f, hf, H⟩ := lo
  exact ⟨f, hf, (E f).trans (le_antisymm (hi f hf) H)⟩

lemma selected_bound {A : Type} [Fintype A] (x : A → Plane) (marks : A → Bool)
    (h : ∀ i j, i ≠ j → marks i = true → marks j = true → d2 (x i) (x j) ≠ 1) :
    ∃ f, Free f ∧ (∑ i, (marks i).toNat) ≤ score x f := by
  classical
  let f := fun p : Plane => decide (∃ i, marks i = true ∧ x i = p)
  refine ⟨f, ?_, ?_⟩
  · intro p q hp hq
    simp only [f, decide_eq_true_eq] at hp hq
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := hq
    by_cases e : i = j
    · subst j
      simp [d2]
    exact h i j e hi hj
  apply Finset.sum_le_sum
  intro i _
  cases E : marks i with
  | false => exact Nat.zero_le _
  | true =>
    have H : f (x i) = true := decide_eq_true (show ∃ j, marks j = true ∧ x j = x i
      from ⟨i,E,rfl⟩)
    rw [H]

theorem Valid.retained {t : Tree} {u v : P} {xs : List Atom}
    (h : Valid u v t) (hx : t.pts = xs.map Atom.site)
    (m : ℕ) (a b : Retained m xs) (ne : a ≠ b) :
    Safe (pos xs m a) (pos xs m b) (d2 (trimmed u v xs m a) (trimmed u v xs m b)) := by
  have lift (z : List P) (e : z = xs.map Atom.site) :
      ∃ g : Fin xs.length → Fin z.length, Function.Injective g ∧
       ∀ i, z.get (g i) = (xs.get i).site := by
    subst z
    refine ⟨Fin.cast (by simp), ?_, ?_⟩
    · intro i j ij
      have hval := congrArg Fin.val ij
      exact Fin.ext hval
    · intro i
      simp [List.get_eq_getElem]
  obtain ⟨g, hg, eh⟩ := lift t.pts hx
  let mapIdx : Retained m xs → PatchIndex m t :=
    fun r => (r.val.1, r.val.2.1, g r.val.2.2)
  have different : mapIdx a ≠ mapIdx b := by
    intro e
    simp only [mapIdx, Prod.mk.injEq] at e
    exact ne (Subtype.ext (Prod.ext e.1 (Prod.ext e.2.1 (hg e.2.2))))
  simpa only [mapIdx, patch, trimmed, pos, eh] using h.safe m (mapIdx a) (mapIdx b) different

lemma witness_count (m : ℕ) (xs : List Atom) :
    total Atom.witness xs*m*m ≤ ∑ a : Retained m xs, (pos xs m a).mark.toNat := by
  rw [retained_sum m xs (fun _ _ x => x.site.mark.toNat)]
  induction xs with
  | nil => simp
  | cons x r ih =>
    rw [total_cons, total_cons, Nat.add_mul, Nat.add_mul]
    refine Nat.add_le_add ?_ ih
    cases x with
    | shared => simp [Atom.witness]
    | single i p =>
      simp [Atom.witness, perSite, Atom.dir, Dir.keep, Atom.site]
      exact le_of_eq (by ring)

theorem Certificate.sharp {t : Tree} {u v : P} {xs : List Atom} {ps : List Piece}
    {n k d : ℕ} (h : Certificate t u v xs ps n k) (loss : total Atom.loss xs = d)
    (witness : total Atom.witness xs = k) (m : ℕ) :
    Sharp (n*m*m - d*m) (k*m*m) := by
  have safe := h.valid.retained h.points m
  refine present_sharp (A := Retained m xs) ?_ (trimmed u v xs m)
    (fun i j ne => (safe i j ne).1) (fun _ hf => h.upper_retained m hf) ?_
  · have L := h.count
    rw [h.points, List.length_map] at L
    rw [retained_card, L, loss]
  obtain ⟨f,hf,z⟩ := selected_bound (trimmed u v xs m) (fun a => (pos xs m a).mark)
    (fun i j ne => (safe i j ne).2)
  exact ⟨f, hf, by rw [← witness]; exact (witness_count m xs).trans z⟩

end Penny
