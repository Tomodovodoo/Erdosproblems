module

public import Penny.Lower.Steps
public import Penny.Lower.Boundary

/-!
# Decomposing the sites into rows

Each step has a unique successor and predecessor when either exists.
Starting at a leftmost remaining site and following successors therefore
gives a whole component. The partition is indexed by sites, so no choice
of labels for components is needed.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {F : Frame V} {D : List V} {i j : V}

def Spaced (F : Frame V) (D : List V) := D.Pairwise fun i j => F.x i + 1 < F.x j

lemma spaced_chain (h : D.IsChain F.Step) : Spaced F D := by
  induction D with
  | nil => exact List.Pairwise.nil
  | cons i D ih =>
    cases D with
    | nil => exact List.pairwise_singleton _ _
    | cons j D =>
      obtain ⟨e, he⟩ := List.isChain_cons_cons.mp h
      have t := ih he
      refine List.pairwise_cons.mpr ⟨?_, t⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact e.gap
      · have := List.rel_of_pairwise_cons t hk
        linarith [e.gap]

lemma Spaced.nodup (h : Spaced F D) : D.Nodup := by
  apply List.Pairwise.imp _ h
  intro i j e a
  subst j
  linarith

lemma Spaced.gap (h : Spaced F D) (hi : i ∈ D) (hj : j ∈ D) (ne : i ≠ j) :
    F.x i + 1 < F.x j ∨ F.x j + 1 < F.x i := by
  induction D with
  | nil => simp at hi
  | cons k D ih =>
    obtain ⟨hk, hD⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hi with rfl | hx <;> rcases List.mem_cons.mp hj with rfl | hy
    · exact (ne rfl).elim
    · exact .inl (hk _ hy)
    · exact .inr (hk _ hx)
    · exact ih hD hx hy

lemma Spaced.short (h : Spaced F D) {R : V → V → Prop}
    (e : ∀ i j, R i j → F.x j < F.x i + 2) : Short R D := by
  intro i l hi j hj hij
  have t := List.Pairwise.sublist hi.sublist h
  cases l with
  | nil => simp at hj
  | cons k l =>
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_, rfl⟩
    · have h₁ := List.rel_of_pairwise_cons t (List.mem_cons_self ..)
      have h₂ := List.rel_of_pairwise_cons (List.pairwise_cons.mp t).2 hj
      linarith [e _ _ hij]

lemma Spaced.touch (h : Spaced F D) : Short F.Touch D := by
  apply h.short
  intro i j e
  unfold Frame.Touch len at e
  nlinarith [sq_nonneg (F.y j - F.y i)]

lemma Spaced.share (h : Spaced F D) : Short F.Share D := by
  apply h.short
  rintro i j ⟨k, a, b⟩
  obtain ⟨_, au⟩ := abs_lt.mp a.narrow
  obtain ⟨bl, _⟩ := abs_lt.mp b.narrow
  linarith

private lemma walk (F : Frame V) (U : Finset V) (a : V) (ha : a ∈ U) :
    ∃ t : List V, (a :: t).IsChain F.Step ∧ (∀ i ∈ a :: t, i ∈ U) ∧
      ∀ i ∈ a :: t, ∀ j ∈ U, F.Step i j → j ∈ a :: t := by
  classical
  induction U using Finset.strongInductionOn generalizing a with
  | _ U ih =>
    by_cases next : ∃ b ∈ U, F.Step a b
    · obtain ⟨b, hb, e⟩ := next
      have ne : b ≠ a := fun h => e.lt.ne (congrArg F.x h.symm)
      obtain ⟨t, ht, sub, closed⟩ :=
        ih _ (Finset.erase_ssubset ha) b (Finset.mem_erase.mpr ⟨ne, hb⟩)
      refine ⟨b :: t, List.isChain_cons_cons.mpr ⟨e, ht⟩, ?_, ?_⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ha
        · exact (Finset.mem_erase.mp (sub _ hi)).2
      · intro i hi j hj p
        rcases List.mem_cons.mp hi with rfl | hi
        · exact List.mem_cons_of_mem _ (by simp [e.right p])
        · by_cases eq : j = a
          · simp [eq]
          · exact List.mem_cons_of_mem _ (closed _ hi _ (Finset.mem_erase.mpr ⟨eq,hj⟩) p)
    · refine ⟨[], List.isChain_singleton _, by simpa, ?_⟩
      intro i hi j hj p
      obtain rfl := List.mem_singleton.mp hi
      exact (next ⟨j,hj,p⟩).elim

private lemma preceding {a : V} {t : List V} (h : (a :: t).IsChain F.Step)
    (hi : i ∈ t) : ∃ j ∈ a :: t, F.Step j i := by
  induction t generalizing a with
  | nil => simp at hi
  | cons b t ih =>
    obtain ⟨e, h⟩ := List.isChain_cons_cons.mp h
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨_, List.mem_cons_self .., e⟩
    obtain ⟨j,hj,p⟩ := ih h hi
    exact ⟨j,List.mem_cons_of_mem _ hj,p⟩

private lemma component (F : Frame V) (U : Finset V) (hu : U.Nonempty) :
    ∃ D : List V, D ≠ [] ∧ D.IsChain F.Step ∧ (∀ i ∈ D, i ∈ U) ∧
      ∀ i ∈ D, ∀ j ∈ U, F.Step i j ∨ F.Step j i → j ∈ D := by
  obtain ⟨a, ha, min⟩ := Finset.exists_min_image U F.x hu
  obtain ⟨t, ht, sub, closed⟩ := walk F U a ha
  refine ⟨a :: t, by simp, ht, sub, ?_⟩
  intro i hi j hj e
  rcases e with e | e
  · exact closed _ hi _ hj e
  rcases List.mem_cons.mp hi with rfl | hi
  · exact ((min j hj).not_gt e.lt).elim
  obtain ⟨k,hk,p⟩ := preceding ht hi
  rwa [e.left p]

structure Tracks (F : Frame V) where
  row : V → List V
  mem : ∀ i, i ∈ row i
  chain : ∀ i, (row i).IsChain F.Step
  same : ∀ {i j}, j ∈ row i → row j = row i
  joined : ∀ {i j}, F.Step i j → row i = row j

private lemma cover (F : Frame V) (U : Finset V) :
    ∃ r : V → List V, ∀ i ∈ U, i ∈ r i ∧ (r i).IsChain F.Step ∧
      (∀ j ∈ r i, j ∈ U ∧ r j = r i) ∧
      ∀ j ∈ U, F.Step i j ∨ F.Step j i → j ∈ r i := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hu
    · exact ⟨fun _ => [], by simp⟩
    obtain ⟨D, ne, ch, sub, closed⟩ := component F U hu
    have nd : D.toFinset.Nonempty := by
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil D ne
      exact ⟨_,List.mem_toFinset.mpr hi⟩
    have sd : D.toFinset ⊆ U := fun _ h => sub _ (List.mem_toFinset.mp h)
    obtain ⟨r, hr⟩ := ih _ (Finset.sdiff_ssubset sd nd)
    refine ⟨fun i => if i ∈ D then D else r i, ?_⟩
    intro i hi
    by_cases e : i ∈ D
    · simp only [e, ↓reduceIte]
      exact ⟨trivial, ch, fun j hj => ⟨sub j hj, by simp [hj]⟩, closed _ e⟩
    · simp only [e, ↓reduceIte]
      obtain ⟨mem, chain, same, step⟩ :=
        hr i (Finset.mem_sdiff.mpr ⟨hi, by simpa using e⟩)
      refine ⟨mem, chain, ?_, ?_⟩
      · intro j hj
        obtain ⟨hs, he⟩ := same j hj
        obtain ⟨hu, hn⟩ := Finset.mem_sdiff.mp hs
        have neg : j ∉ D := fun h => hn (List.mem_toFinset.mpr h)
        exact ⟨hu, by simp [neg, he]⟩
      · intro j hj p
        have hn : j ∉ D := fun h => e (closed _ h _ hi p.symm)
        exact step _ (Finset.mem_sdiff.mpr ⟨hj, by simpa using hn⟩) p

theorem tracks_exist [Fintype V] (F : Frame V) : Nonempty (Tracks F) := by
  obtain ⟨r,h⟩ := cover F Finset.univ
  have e i := h i (Finset.mem_univ _)
  exact ⟨⟨r, fun i => (e i).1, fun i => (e i).2.1, fun {i j} hj => ((e i).2.2.1 j hj).2,
    fun {i j} p => ((e i).2.2.1 j ((e i).2.2.2 j (Finset.mem_univ _) (.inl p))).2.symm⟩⟩

namespace Tracks
variable (T : Tracks F) {k : V}

lemma spaced (i : V) : Spaced F (T.row i) := spaced_chain (T.chain i)

lemma mem_iff : j ∈ T.row i ↔ T.row j = T.row i :=
  ⟨T.same, fun h => by rw [← h]; exact T.mem _⟩

lemma rise (e : F.Rise i j) : T.row i ≠ T.row j := by
  intro h
  have gap := (T.spaced j).gap (T.mem_iff.mpr h) (T.mem j) e.1.ne
  obtain ⟨a,b⟩ := abs_lt.mp e.narrow
  rcases gap with h | h <;> linarith

lemma upper (a : F.Rise i j) (b : F.Rise i k) : T.row j = T.row k := by
  by_cases h : j = k
  · exact congrArg _ h
  rcases lt_or_gt_of_ne (a.upper_x b h) with e | e
  · exact T.joined (a.upper b e)
  · exact (T.joined (b.upper a e)).symm

lemma lower (a : F.Rise j i) (b : F.Rise k i) : T.row j = T.row k := by
  by_cases h : j = k
  · exact congrArg _ h
  rcases lt_or_gt_of_ne (a.lower_x b h) with e | e
  · exact T.joined (a.lower b e)
  · exact (T.joined (b.lower a e)).symm

lemma share (e : F.Share i j) : T.row i = T.row j := by
  obtain ⟨_,a,b⟩ := e
  exact T.lower a b

end Tracks

end
end Penny.Rows
