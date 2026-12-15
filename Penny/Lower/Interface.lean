module

public import Penny.Lower.Interleave

/-!
# Ordered contacts between two paths

The inputs are two lists with a noncrossing contact relation. Two neighbours
of one vertex on the other list must be consecutive and joined by a path link.
There may be arbitrarily many breaks. No bound on a block length is used.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

variable {V : Type} {C R S : V → V → Prop} {x y : V} {xs ys : List V}

/-- All later neighbours of `y`, once `x` is a neighbour, consist of at most
the immediate successor of `x`, with a compulsory path transition. -/
def Fans (C R : V → V → Prop) (xs ys : List V) : Prop :=
  ∀ x l, (x :: l) <:+ xs → ∀ y ∈ ys, C x y →
    ∀ z ∈ l, C z y → ∃ t, l = z :: t ∧ R x z ∧ ∀ i ∈ t, ¬ C i y

structure Interface (C R S : V → V → Prop) (xs ys : List V) : Prop where
  sym : ∀ i j, C i j → C j i
  nodupL : xs.Nodup
  nodupR : ys.Nodup
  left : Fans C R xs ys
  right : Fans C S ys xs
  order : ∀ x l, (x :: l) <:+ xs → ∀ y m, (y :: m) <:+ ys →
    ∀ z ∈ l, ∀ w ∈ m, C x w → C z y → False

lemma Interface.swap (h : Interface C R S xs ys) : Interface C S R ys xs := by
  refine ⟨h.sym, h.nodupR, h.nodupL, h.right, h.left, ?_⟩
  intro y m hy x l hx w hw z hz hyz hwx
  exact h.order x l hx y m hy z hz w hw (h.sym _ _ hwx) (h.sym _ _ hyz)

lemma Interface.drop (h : Interface C R S (x :: xs) ys) : Interface C R S xs ys := by
  have s := List.suffix_cons x xs
  refine ⟨h.sym, h.nodupL.of_cons, h.nodupR, ?_, ?_, ?_⟩
  · exact fun i l hi => h.left i l (hi.trans s)
  · exact fun i l hi j hj => h.right i l hi j (s.subset hj)
  · exact fun i l hi => h.order i l (hi.trans s)

lemma Interface.tail (h : Interface C R S xs (y :: ys)) : Interface C R S xs ys :=
  h.swap.drop.swap

variable [DecidableEq V]

lemma Interface.lead (h : Interface C R S (x :: xs) (y :: ys))
    (p₁ : Paired C R S (x :: xs) ys) (p₂ : Paired C R S xs (y :: ys))
    (p₃ : Paired C R S xs ys) (hx : ∀ j ∈ ys, ¬ C x j)
    (q w : Bool) (f g : Finset V → ℝ) (t : Test C R S (x :: xs) (y :: ys) q w f g) :
    0 ≤ value R (x :: xs) q f + value S (y :: ys) w g := by
  by_cases hq : q = true
  · exact paired_drop p₂ (.inl hq) t
  by_cases hw : w = true
  · rw [add_comm]
    exact paired_drop (p₁.swap h.sym) (.inl hw) (t.swap h.sym)
  by_cases e : C x y
  · have eq : q = false := by cases q <;> simp_all
    have ew : w = false := by cases w <;> simp_all
    subst q w
    by_cases hy : ∀ i ∈ xs, ¬ C i y
    · exact paired_single p₃ hx hy t
    push Not at hy
    obtain ⟨z, hz, he⟩ := hy
    obtain ⟨l, rfl, hr, hl⟩ := h.left x xs (List.suffix_refl _) y (by simp) e z hz he
    exact paired_triple p₃ h.nodupL.of_cons.notMem hr hx hl t
  · exact paired_drop p₂ (.inr (by simpa using And.intro e hx)) t

/-- Dual coupling for any two ordered paths, in either starting orientation. -/
theorem Interface.paired (h : Interface C R S xs ys) : Paired C R S xs ys := by
  suffices ∀ n : ℕ, ∀ l m : List V, l.length + m.length ≤ n →
      Interface C R S l m → Paired C R S l m from
    this _ _ _ le_rfl h
  intro n
  induction n with
  | zero =>
    intro l m hn _
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hl]
    exact paired_nil _ _ _ _
  | succ n ih =>
    rintro (_|⟨x,l⟩) (_|⟨y,m⟩) hn H
    · exact paired_nil _ _ _ _
    · exact paired_nil _ _ _ _
    · exact (paired_nil C S R _).swap H.sym
    simp only [List.length_cons] at hn
    have p₁ := ih (x :: l) m (by simp only [List.length_cons]; omega) H.tail
    have p₂ := ih l (y :: m) (by simp only [List.length_cons]; omega) H.drop
    have p₃ := ih l m (by omega) H.drop.tail
    intro q w f g t
    by_cases hx : ∀ j ∈ m, ¬ C x j
    · exact H.lead p₁ p₂ p₃ hx _ _ _ _ t
    push Not at hx
    obtain ⟨j, hj, e⟩ := hx
    have hy : ∀ i ∈ l, ¬ C y i := fun i hi e' =>
      H.order x l (List.suffix_refl _) y m (List.suffix_refl _) i hi j hj e (H.sym _ _ e')
    rw [add_comm]
    exact H.swap.lead (p₂.swap H.sym) (p₁.swap H.sym) (p₃.swap H.sym) hy _ _ _ _ (t.swap H.sym)

end
end Penny.Rows
