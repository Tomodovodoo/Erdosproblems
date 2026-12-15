module

public import Penny.Basic

/-!
# Finite path averages

A free position is chosen with probability `r`. After a chosen position the
next one is forced to be zero. At a break in the path we take the smaller of
the two possible continuation averages. This allows a different choice at
each history. We use only real inequalities on these finite averages.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

def r : ℝ := (3 - Real.sqrt 5) / 2
def a : ℝ := 1 - r
def p : ℝ := (5 - Real.sqrt 5) / 10

lemma root_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
lemma root_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor <;> nlinarith [root_sq, Real.sqrt_nonneg 5]

lemma r_pos : 0 < r := by unfold r; linarith [root_bounds.2]
lemma a_pos : 0 < a := by unfold a r; linarith [root_bounds.1]
lemma a_add_r : a + r = 1 := by unfold a; ring
lemma a_sq : a * a = r := by unfold a r; nlinarith [root_sq]
lemma a_ge_r : r ≤ a := by unfold a r; linarith [root_bounds.1]
lemma p_pos : 0 < p := by unfold p; linarith [root_bounds.2]
lemma p_stationary : r * (1 - p) = p := by
  unfold p r
  nlinarith [root_sq]

/-- Expected reward of a binary trial, with the reward for zero given first. -/
def mix (x y : ℝ) : ℝ := a * x + r * y

lemma mix_mono {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    mix x y ≤ mix x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left hx a_pos.le) (mul_le_mul_of_nonneg_left hy r_pos.le)

@[simp] lemma mix_same (x : ℝ) : mix x x = x := by rw [mix, ← add_mul, a_add_r, one_mul]

lemma mix_add (x y k : ℝ) : mix (k + x) (k + y) = k + mix x y := by
  unfold mix a
  ring

lemma both_nonneg {x y u v : ℝ} (h : 0 ≤ x + u) (k : 0 ≤ y + v) :
    0 ≤ mix x y + mix u v := by
  unfold mix
  linarith [mul_nonneg a_pos.le h, mul_nonneg r_pos.le k]

lemma disjoint_nonneg {x y u v : ℝ} (h : 0 ≤ x + u) (k : 0 ≤ y + u)
    (l : 0 ≤ x + v) : 0 ≤ mix x y + mix u v := by
  unfold mix
  linarith [mul_nonneg (sub_nonneg.mpr a_ge_r) h,
    mul_nonneg r_pos.le k, mul_nonneg r_pos.le l]

/-- In a triple with middle bit one, both outer bits are zero.
Otherwise the outer bits are complementary. The equality `a² = r`
makes these two decompositions identical. -/
lemma golden_mix (x y z : ℝ) : mix (mix x y) z = mix (mix z y) x := by
  unfold mix
  linear_combination (x - z) * a_sq

variable {V : Type} [DecidableEq V]

def put (x : V) (b : Bool) (s : Finset V) : Finset V := if b then insert x s else s

@[simp] lemma put0 (x : V) (s : Finset V) : put x false s = s := rfl
@[simp] lemma put1 (x : V) (s : Finset V) : put x true s = insert x s := rfl

lemma mem_put {x y : V} {s : Finset V} {b : Bool} :
    y ∈ put x b s ↔ (y = x ∧ b = true) ∨ y ∈ s := by cases b <;> simp

/-- Only links to the very next position constrain a path. -/
def Link (R : V → V → Prop) (x : V) (xs : List V) : Prop :=
  ∃ y ys, xs = y :: ys ∧ R x y

omit [DecidableEq V] in
@[simp] lemma link_cons {R : V → V → Prop} {x y : V} {ys : List V} :
    Link R x (y :: ys) ↔ R x y := by simp [Link]

omit [DecidableEq V] in
@[simp] lemma link_nil {R : V → V → Prop} {x : V} : ¬ Link R x [] := by simp [Link]

/-- `q = true` means that the first site is forced to be absent. At a link
the next parameter must be the current bit. At a break either is allowed. -/
inductive Draw (R : V → V → Prop) : List V → Bool → Finset V → Prop
  | nil (q) : Draw R [] q ∅
  | cons {x xs q b t s} (start : q = true → b = false)
      (step : Link R x xs → t = b) (tail : Draw R xs t s) :
      Draw R (x :: xs) q (put x b s)

variable {R : V → V → Prop} {xs : List V} {x : V} {q : Bool} {s : Finset V}

lemma Draw.mem (hs : Draw R xs q s) {v : V} (hv : v ∈ s) : v ∈ xs := by
  induction hs with
  | nil => simp at hv
  | cons _ _ _ ih =>
    rw [mem_put] at hv
    exact List.mem_cons.mpr (hv.imp And.left ih)

lemma Draw.forced (hs : Draw R (x :: xs) true s) (hx : x ∉ xs) : x ∉ s := by
  cases hs with
  | cons start _ tl =>
    simp only [start rfl, put0]
    exact fun h => hx (tl.mem h)

lemma Draw.force_of_absent (hs : Draw R (x :: xs) q s) (hx : x ∉ s) :
    Draw R (x :: xs) true s := by
  cases hs with
  | @cons _ _ _ b _ _ _ step tl =>
    exact .cons (fun _ => by cases b <;> simp_all) step tl

open Classical in
def branch (forced : Prop) (b : Bool) (f : Bool → ℝ) : ℝ :=
  if forced then f b else min (f false) (f true)

lemma branch_eq (P : Prop) (b : Bool) (f : Bool → ℝ) :
    ∃ t, (P → t = b) ∧ branch P b f = f t := by
  unfold branch
  split
  · exact ⟨b, fun _ => rfl, rfl⟩
  · rcases le_total (f false) (f true) with h | h
    · exact ⟨false, by tauto, min_eq_left h⟩
    · exact ⟨true, by tauto, min_eq_right h⟩

lemma branch_le {P : Prop} {b t : Bool} (f : Bool → ℝ) (h : P → t = b) :
    branch P b f ≤ f t := by
  unfold branch
  split
  · rename_i hp
    rw [h hp]
  · cases t
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- A trial with an optional forced zero. -/
def trial (q : Bool) (f : Bool → ℝ) : ℝ := if q then f false else mix (f false) (f true)

@[simp] lemma trial_zero (f : Bool → ℝ) : trial true f = f false := rfl
@[simp] lemma trial_free (f : Bool → ℝ) : trial false f = mix (f false) (f true) := rfl

lemma trial_mono {q : Bool} {f g : Bool → ℝ}
    (h : ∀ b, (q = true → b = false) → f b ≤ g b) : trial q f ≤ trial q g := by
  cases q
  · exact mix_mono (h false (by simp)) (h true (by simp))
  · exact h false (by simp)

lemma trial_add (k : ℝ) (q : Bool) (f : Bool → ℝ) :
    trial q (fun b => k + f b) = k + trial q f := by
  cases q
  · exact mix_add _ _ _
  · rfl

lemma trial_neg (q : Bool) (f : Bool → ℝ) :
    trial q (fun b => -f b) = -trial q f := by
  cases q <;> simp [mix]
  ring

def value (R : V → V → Prop) : List V → Bool → (Finset V → ℝ) → ℝ
  | [], _, f => f ∅
  | x :: xs, q, f =>
    trial q fun b =>
      branch (Link R x xs) b fun t => value R xs t (fun s => f (put x b s))

@[simp] lemma value_nil (q : Bool) (f : Finset V → ℝ) : value R [] q f = f ∅ := rfl

lemma value_step (R : V → V → Prop) (x : V) (xs : List V) (q : Bool) (f : Finset V → ℝ) :
    ∃ t : Bool → Bool, (∀ b, Link R x xs → t b = b) ∧
      value R (x :: xs) q f =
        trial q (fun b => value R xs (t b) (fun s => f (put x b s))) := by
  choose t ht he using fun b => branch_eq (Link R x xs) b
    (fun z => value R xs z (fun s => f (put x b s)))
  exact ⟨t, ht, by simp only [value, he]⟩

lemma value_link (h : Link R x xs) (q : Bool) (f : Finset V → ℝ) :
    value R (x :: xs) q f =
      trial q (fun b => value R xs b (fun s => f (put x b s))) := by
  simp only [value, branch, h, ↓reduceIte]

lemma value_mono {f g : Finset V → ℝ} (h : ∀ s, Draw R xs q s → f s ≤ g s) :
    value R xs q f ≤ value R xs q g := by
  induction xs generalizing f g q with
  | nil => exact h ∅ (.nil q)
  | cons x xs ih =>
    obtain ⟨t, ht, hg⟩ := value_step R x xs q g
    rw [hg, value]
    apply trial_mono
    intro b hb
    refine (branch_le _ (ht b)).trans (ih ?_)
    exact fun s hs => h _ (.cons hb (ht b) hs)

lemma value_const (R : V → V → Prop) (xs : List V) (q : Bool) (k : ℝ) :
    value R xs q (fun _ => k) = k := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨t, _, e⟩ := value_step R x xs q (fun _ => k)
    rw [e]
    cases q <;> simp [ih]

lemma value_add (R : V → V → Prop) (xs : List V) (q : Bool) (f : Finset V → ℝ) (k : ℝ) :
    value R xs q (fun s => k + f s) = k + value R xs q f := by
  induction xs generalizing q f with
  | nil => rfl
  | cons x xs ih =>
    rw [value, value, ← trial_add]
    congr 1
    funext b
    simp only [ih, branch]
    split <;> simp [min_add_add_left]

/-- An empty prefix is permitted to choose either initial state. -/
def worst (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) : ℝ :=
  min (value R xs false f) (value R xs true f)

lemma worst_le (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) (q : Bool) :
    worst R xs f ≤ value R xs q f := by
  cases q
  · exact min_le_left _ _
  · exact min_le_right _ _

lemma worst_eq (R : V → V → Prop) (xs : List V) (f : Finset V → ℝ) :
    ∃ q, worst R xs f = value R xs q f := by
  rcases le_total (value R xs false f) (value R xs true f) with h | h
  · exact ⟨false, min_eq_left h⟩
  · exact ⟨true, min_eq_right h⟩

end
end Penny.Rows
