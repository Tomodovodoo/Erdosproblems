module

public import Penny.Lower.Average

/-!
# An interleaving inequality

We work in the dual formulation of coupling. Suppose a pair of payoffs has
nonnegative sum on every compatible pair of realizations. We show that
the sum of the two lower averages is nonnegative. This avoids any need to
condition on null histories or to prescribe the last bit of a path.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} [DecidableEq V]
variable {C R S : V → V → Prop} {x y z : V} {xs ys : List V}

def Avoid (C : V → V → Prop) (s t : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ t, ¬ C x y

def Test (C R S : V → V → Prop) (xs ys : List V) (q w : Bool) (f g : Finset V → ℝ) :=
  ∀ s t, Draw R xs q s → Draw S ys w t → Avoid C s t → 0 ≤ f s + g t

def Paired (C R S : V → V → Prop) (xs ys : List V) : Prop :=
  ∀ q w f g, Test C R S xs ys q w f g → 0 ≤ value R xs q f + value S ys w g

lemma Test.swap (sym : ∀ i j, C i j → C j i)
    {q w : Bool} {f g : Finset V → ℝ} (h : Test C R S xs ys q w f g) :
    Test C S R ys xs w q g f := by
  intro t s ht hs hav
  rw [add_comm]
  exact h s t hs ht fun i hi j hj hij => hav j hj i hi (sym _ _ hij)

lemma Paired.swap (sym : ∀ i j, C i j → C j i) (h : Paired C R S xs ys) :
    Paired C S R ys xs := by
  intro w q g f test
  rw [add_comm]
  exact h q w f g (test.swap sym)

lemma paired_nil (C R S : V → V → Prop) (ys : List V) : Paired C R S [] ys := by
  intro q w f g h
  have hh : value S ys w (fun _ => -f ∅) ≤ value S ys w g := by
    refine value_mono fun t ht => ?_
    linarith [h ∅ t (.nil _) ht (by simp [Avoid])]
  rw [value_const] at hh
  rw [value_nil]
  linarith

lemma paired_drop {q w : Bool} {f g : Finset V → ℝ}
    (tail : Paired C R S xs ys)
    (skip : q = true ∨ ∀ j ∈ ys, ¬ C x j)
    (h : Test C R S (x :: xs) ys q w f g) :
    0 ≤ value R (x :: xs) q f + value S ys w g := by
  obtain ⟨t, ht, e⟩ := value_step R x xs q f
  rw [e]
  have sub (b : Bool) (hb : q = true → b = false) :
      0 ≤ value R xs (t b) (fun s => f (put x b s)) + value S ys w g := by
    refine tail _ _ _ _ fun u v hu hv huv => h _ v (.cons hb (ht b) hu) hv ?_
    intro i hi j hj
    rcases mem_put.mp hi with ⟨rfl, e'⟩ | hi
    · rcases skip with hq | none
      · simp [hb hq] at e'
      · exact none j (hv.mem hj)
    · exact huv i hi j hj
  cases q
  · rw [trial_free, ← mix_same (value S ys w g)]
    exact both_nonneg (sub false (by simp)) (sub true (by simp))
  · exact sub false (by simp)

lemma paired_single {f g : Finset V → ℝ}
    (tail : Paired C R S xs ys)
    (hx : ∀ j ∈ ys, ¬ C x j) (hy : ∀ i ∈ xs, ¬ C i y)
    (h : Test C R S (x :: xs) (y :: ys) false false f g) :
    0 ≤ value R (x :: xs) false f + value S (y :: ys) false g := by
  obtain ⟨t, ht, e⟩ := value_step R x xs false f
  obtain ⟨u, hu, d⟩ := value_step S y ys false g
  have sub (b c : Bool) (safe : b = true → c ≠ true) :
      0 ≤ value R xs (t b) (fun s => f (put x b s)) +
          value S ys (u c) (fun s => g (put y c s)) := by
    refine tail _ _ _ _ fun l m hl hm hlm =>
      h _ _ (.cons (by simp) (ht b) hl) (.cons (by simp) (hu c) hm) ?_
    intro i hi j hj
    rcases mem_put.mp hi with ⟨rfl, e₁⟩ | hi <;>
      rcases mem_put.mp hj with ⟨rfl, e₂⟩ | hj
    · exact (safe e₁ e₂).elim
    · exact hx _ (hm.mem hj)
    · exact hy _ (hl.mem hi)
    · exact hlm _ hi _ hj
  rw [e, d, trial_free, trial_free]
  exact disjoint_nonneg (sub false false (by simp)) (sub true false (by simp))
    (sub false true (by simp))

/-- When the centre is absent, encode its left neighbour by the complement
of its right neighbour. -/
def recode (x z : V) (s : Finset V) : Finset V := if z ∈ s then s else insert x s

lemma value_recode (hz : z ∉ xs) (hr : R x z) (f : Finset V → ℝ) :
    value R (x :: z :: xs) false f =
      mix (value R (z :: xs) false (fun s => f (recode x z s)))
          (value R (z :: xs) true f) := by
  rw [value_link (link_cons.mpr hr), trial_free]
  simp only [put0, put1, value, trial_zero, trial_free]
  have e (q : Bool) :
      value R xs q (fun s => f (recode x z s)) =
      value R xs q (fun s => f (insert x s)) := by
    have hh (s) (hs : Draw R xs q s) : f (recode x z s) = f (insert x s) :=
      by simp [recode, show z ∉ s from fun h => hz (hs.mem h)]
    exact le_antisymm (value_mono fun s hs => (hh s hs).le)
      (value_mono fun s hs => (hh s hs).ge)
  simp only [e, show ∀ s, recode x z (insert z s) = insert z s from by simp [recode]]
  exact golden_mix _ _ _

lemma Draw.relax {q : Bool} {s : Finset V} (hs : Draw R xs q s) : Draw R xs false s := by
  cases hs with
  | nil => exact .nil _
  | cons _ step tail => exact .cons (by simp) step tail

lemma paired_triple {f g : Finset V → ℝ}
    (tail : Paired C R S (z :: xs) ys) (hz : z ∉ xs) (hr : R x z)
    (hx : ∀ j ∈ ys, ¬ C x j) (hy : ∀ i ∈ xs, ¬ C i y)
    (h : Test C R S (x :: z :: xs) (y :: ys) false false f g) :
    0 ≤ value R (x :: z :: xs) false f + value S (y :: ys) false g := by
  obtain ⟨u, hu, d⟩ := value_step S y ys false g
  rw [value_recode hz hr, d, trial_free]
  apply both_nonneg
  · apply tail
    intro l m hl hm hlm
    have dl : Draw R (x :: z :: xs) false (recode x z l) := by
      unfold recode
      split
      · exact .cons (b := false) (by simp) (by simp) hl
      · rename_i hnot
        exact .cons (b := true) (by simp) (by simp) (hl.force_of_absent hnot)
    refine h _ _ dl (.cons (by simp) (hu false) hm) ?_
    simp only [put0]
    intro i hi j hj
    unfold recode at hi
    split at hi
    · exact hlm i hi j hj
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hx _ (hm.mem hj)
      · exact hlm _ hi _ hj
  · apply tail
    intro l m hl hm hlm
    refine h _ _ (.cons (b := false) (by simp) (by simp) hl.relax)
      (.cons (by simp) (hu true) hm) ?_
    simp only [put1]
    intro i hi j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hy i ((List.mem_cons.mp (hl.mem hi)).resolve_left
        (fun e => hl.forced hz (e ▸ hi)))
    · exact hlm _ hi _ hj

end
end Penny.Rows
