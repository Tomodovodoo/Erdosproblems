module

public import Penny.Lower.Interface

/-!
# Cutting and projecting the active boundary

At a genuine break the lower average of a concatenation is the nested
lower average. On a row, projecting to the sites with pending contacts
can only improve the comparison with the lower average, provided all
compulsory links in the projection were already consecutive on the row.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {R : V → V → Prop} {x : V} {xs ys : List V}

def Apart (R : V → V → Prop) (xs ys : List V) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ ys, ¬ R x y

lemma Apart.cons (h : Apart R (x :: xs) ys) : Apart R xs ys :=
  fun i hi => h i (List.mem_cons_of_mem _ hi)

lemma Apart.append {zs : List V} (h : Apart R xs ys) (k : Apart R xs zs) :
    Apart R xs (ys ++ zs) := by
  intro i hi j hj
  rcases List.mem_append.mp hj with hj | hj
  · exact h i hi j hj
  · exact k i hi j hj

/-- All relevant pairs in this list are consecutive. -/
def Short (R : V → V → Prop) (xs : List V) : Prop :=
  ∀ i l, (i :: l) <:+ xs → ∀ j ∈ l, R i j → ∃ t, l = j :: t

lemma Short.cons (h : Short R (x :: xs)) : Short R xs :=
  fun i l hi => h i l (hi.trans (List.suffix_cons _ _))

/-- The transition after every position is prescribed. -/
def solid (_ _ : V) : Prop := True

variable [DecidableEq V]

@[simp] lemma worst_nil (R : V → V → Prop) (f : Finset V → ℝ) :
    worst R [] f = f ∅ := by simp [worst]

lemma worst_mono {f g : Finset V → ℝ}
    (h : ∀ s, (∀ i ∈ s, i ∈ xs) → f s ≤ g s) :
    worst R xs f ≤ worst R xs g := by
  obtain ⟨q, hq⟩ := worst_eq R xs g
  rw [hq]
  exact (worst_le _ _ _ q).trans (value_mono fun s hs => h s fun _ => hs.mem)

lemma worst_add (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) (k : ℝ) :
    worst R xs (fun s => k + f s) = k + worst R xs f := by
  simp only [worst, value_add, min_add_add_left]

lemma put_union (x : V) (b : Bool) (s t : Finset V) :
    put x b s ∪ t = put x b (s ∪ t) := by cases b <;> simp

lemma value_cat (h : Apart R (x :: xs) ys) (q : Bool) (f : Finset V → ℝ) :
    value R ((x :: xs) ++ ys) q f =
      value R (x :: xs) q (fun s => worst R ys (fun t => f (s ∪ t))) := by
  induction xs generalizing x q f with
  | nil =>
    have no : ¬ Link R x ys := by
      rintro ⟨y, t, rfl, he⟩
      exact h x (by simp) y (by simp) he
    simp only [List.cons_append, List.nil_append, value, branch, no, link_nil, ↓reduceIte,
      worst, min_self, put_union, Finset.empty_union]
  | cons z zs ih =>
    rw [List.cons_append, value, value]
    congr 1
    funext b
    have hl : Link R x ((z :: zs) ++ ys) ↔ Link R x (z :: zs) := by simp
    simp only [hl]
    congr 1
    funext t
    rw [ih h.cons]
    simp only [put_union]

theorem worst_cat (h : Apart R xs ys) (f : Finset V → ℝ) :
    worst R (xs ++ ys) f = worst R xs (fun s => worst R ys (fun t => f (s ∪ t))) := by
  cases xs with
  | nil => simp
  | cons x xs =>
    unfold worst
    rw [value_cat h, value_cat h (q := true)]
    rfl

lemma row_step (x : V) (xs : List V) (q : Bool) (f : Finset V → ℝ) :
    value solid (x :: xs) q f =
      trial q (fun b => value solid xs b (fun s => f (put x b s))) := by
  cases xs
  · simp [value, branch]
  · exact value_link (link_cons.mpr trivial) q f

lemma row_neg (xs : List V) (q : Bool) (f : Finset V → ℝ) :
    value solid xs q (fun s => -f s) = -value solid xs q f := by
  induction xs generalizing q f with
  | nil => rfl
  | cons x xs ih =>
    rw [row_step, row_step, ← trial_neg]
    congr 1
    funext b
    exact ih _ _

lemma row_sum (xs : List V) (q : Bool) (f g : Finset V → ℝ) :
    value solid xs q (fun s => f s + g s) =
      value solid xs q f + value solid xs q g := by
  induction xs generalizing q f g with
  | nil => rfl
  | cons x xs ih =>
    rw [row_step, row_step x xs q f, row_step x xs q g]
    cases q <;> simp only [trial_zero, trial_free, ih, mix]
    ring

/-- The surplus for starting with a free trial pays for the forced zeros.
The second inequality also covers an empty row. -/
lemma row_card (hn : xs.Nodup) :
    p * xs.length ≤ value solid xs false (fun s => s.card) ∧
    p * xs.length - p ≤ value solid xs true (fun s => s.card) := by
  induction xs with
  | nil => simp [p_pos.le]
  | cons x xs ih =>
    obtain ⟨hf, ht⟩ := ih hn.of_cons
    have h1 : value solid xs true (fun s => (s.card : ℝ) + 1) ≤
        value solid xs true (fun s => (↑(insert x s : Finset V).card : ℝ)) := by
      apply value_mono
      intro s hs
      have hx : x ∉ s := fun ha => hn.notMem (hs.mem ha)
      simp [Finset.card_insert_of_notMem hx]
    simp_rw [add_comm _ (1 : ℝ)] at h1
    rw [value_add] at h1
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, row_step, trial_free, trial_zero,
      put0, put1]
    constructor
    · refine le_trans ?_ (mix_mono hf ((add_le_add_right ht 1).trans h1))
      unfold mix
      nlinarith [congrArg (fun z => z * (p * xs.length)) a_add_r, p_stationary]
    · linarith

lemma put_filter (P : V → Prop) [DecidablePred P] (x : V) (b : Bool) (s : Finset V) :
    (put x b s).filter P = if P x then put x b (s.filter P) else s.filter P := by
  by_cases hx : P x <;> cases b <;> simp [hx, Finset.filter_insert]

/-- Selection on an entire path dominates the lower average of the retained
subsequence, for every payoff. Only the consecutive links have to survive. -/
theorem row_filter (P : V → Prop) [DecidablePred P] (h : Short R xs)
    (q : Bool) (f : Finset V → ℝ) :
    worst R (xs.filter (fun x => decide (P x))) f ≤
      value solid xs q (fun s => f (s.filter P)) := by
  let keep := fun x => decide (P x)
  suffices ∀ K : Prop, (K → ∃ x l, xs = x :: l ∧ P x) →
      branch K q (fun t => value R (xs.filter keep) t f) ≤
        value solid xs q (fun s => f (s.filter P)) by
    simpa only [branch, ↓reduceIte, worst, keep] using this False (by simp)
  induction xs generalizing q f with
  | nil => intro K _; simp [branch]
  | cons x xs ih =>
    intro K hk
    rw [row_step]
    by_cases hx : P x
    · have he : (x :: xs).filter keep = x :: xs.filter keep := by simp [keep, hx]
      refine (branch_le _ (t := q) (by simp)).trans ?_
      rw [he, value]
      apply trial_mono
      intro c _
      simp only [put_filter, hx, ↓reduceIte]
      apply ih h.cons c (fun s => f (put x c s))
      rintro ⟨z, l, ez, hxz⟩
      have hz : z ∈ xs.filter keep := by rw [ez]; simp
      obtain ⟨hz', hp⟩ := List.mem_filter.mp hz
      obtain ⟨t, ht⟩ := h x xs (List.suffix_refl _) z hz' hxz
      exact ⟨z, t, ht, of_decide_eq_true hp⟩
    · have he : (x :: xs).filter keep = xs.filter keep := by simp [keep, hx]
      have hK : ¬K := by
        intro hK
        obtain ⟨y, l, ey, hy⟩ := hk hK
        exact hx ((List.cons.inj ey).1.symm ▸ hy)
      rw [he]
      have hsub (c : Bool) :
          worst R (xs.filter keep) f ≤
            value solid xs c (fun s => f ((put x c s).filter P)) := by
        simp only [put_filter, hx, ↓reduceIte]
        simpa only [branch, ↓reduceIte, worst] using ih h.cons c f False (by simp)
      simp only [branch, hK, ↓reduceIte]
      cases q
      · rw [trial_free]
        exact (mix_same _).ge.trans (mix_mono (hsub false) (hsub true))
      · exact hsub false

end
end Penny.Rows
