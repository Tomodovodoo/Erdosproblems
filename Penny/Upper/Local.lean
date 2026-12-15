module

public import Penny.Upper.Arithmetic

@[expose] public section

/-!
# A verifier for bounds on the independence numbers of augmented pieces

A seat is counted when its site is selected and its optional cap is absent.
A certificate may separate the alternatives of taking or omitting a pivot.
At a leaf it partitions the remaining sites into cliques and singletons.
The numbers in a clique certificate are positions in the current list.
-/
namespace Penny
set_option autoImplicit false
set_option maxHeartbeats 600000

def total {α : Type} (w : α → ℕ) (s : List α) := (s.map w).sum

@[simp] lemma total_nil {α : Type} (w : α → ℕ) : total w [] = 0 := rfl
@[simp] lemma total_cons {α : Type} (w : α → ℕ) (a : α) (s : List α) :
    total w (a::s) = w a + total w s := by simp [total]

@[simp] lemma total_append {α : Type} (w : α → ℕ) (a b : List α) :
    total w (a++b) = total w a + total w b := by simp [total]

lemma total_perm {α : Type} (w : α → ℕ) {a b : List α} (e : a.Perm b) :
    total w a = total w b := (e.map w).sum_eq

lemma total_flat {α β : Type} (w : α → ℕ) (g : β → List α) (s : List β) :
    total w (s.flatMap g) = total (fun a => total w (g a)) s := by
  induction s with
  | nil => rfl
  | cons a r ih => simp only [List.flatMap_cons, total_append, total_cons, ih]

lemma total_le {α : Type} (f g : α → ℕ) (s : List α) (h : ∀ a ∈ s, f a ≤ g a) :
    total f s ≤ total g s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [total_cons, total_cons]
    exact Nat.add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

structure Seat where
  tag : ℕ
  p : P
  cap : Option P
  deriving DecidableEq

namespace Seat

def conflict (a b : Seat) : Bool :=
  decide (a.cap = some b.p) || decide (b.cap = some a.p) || a.p.contact b.p

noncomputable def hit (f : Plane → Bool) (t : Plane) (a : Seat) : Bool :=
  f (physical (a.p.val + t)) &&
    match a.cap with
    | none => true
    | some q => !f (physical (q.val + t))

theorem incompatible {f : Plane → Bool} (hf : Free f) (t : Plane)
    {a b : Seat} (e : conflict a b) (ha : hit f t a) (hb : hit f t b) : False := by
  simp only [conflict, Bool.or_eq_true, decide_eq_true_eq] at e
  simp only [hit, Bool.and_eq_true] at ha hb
  rcases e with (e | e) | e
  · rw [e] at ha
    simpa [hb.1] using ha.2
  · rw [e] at hb
    simpa [ha.1] using hb.2
  · apply hf _ _ ha.1 hb.1
    rw [physical_d2, metricSq_shift]
    exact P.contact_sound _ _ e
end Seat

namespace Local

/-- Move a specified seat to the front, then repeat on the remaining list. -/
def takeOut : List ℕ → List Seat → List Seat × List Seat
  | [], s => ([],s)
  | j::js, s =>
    match s.rotate j with
    | [] => ([],[])
    | p::r =>
      let v := takeOut js r
      (p::v.1,v.2)

lemma takeOut_perm (js : List ℕ) (s : List Seat) :
    ((takeOut js s).1 ++ (takeOut js s).2).Perm s := by
  induction js generalizing s with
  | nil => simp [takeOut]
  | cons j js ih =>
    apply List.Perm.trans _ (s.rotate_perm j)
    simp only [takeOut]
    cases s.rotate j with
    | nil => simp
    | cons p r => exact List.Perm.cons p (ih r)

def clique : List Seat → Bool
  | [] => true
  | p::r => r.all (Seat.conflict p) && clique r

def cover : List (List ℕ) → ℕ → List Seat → Bool
  | [], k, s => decide (s.length ≤ k)
  | _::_, 0, _ => false
  | js::r, k+1, s =>
    let v := takeOut js s
    clique v.1 && cover r k v.2

inductive Cut where
  | done
  | cover : List (List ℕ) → Cut
  | fork : ℕ → Cut → Cut → Cut

def available (p : Seat) (s : List Seat) := s.filter (fun q => !p.conflict q)

def check : Cut → ℕ → List Seat → Bool
  | .done, k, s => decide (s.length ≤ k)
  | .cover c, k, s => cover c k s
  | .fork _ _ _, 0, _ => false
  | .fork i a b, k+1, s =>
    match s.rotate i with
    | [] => true
    | p::r => check a (k+1) r && check b k (available p r)

section
variable (f : Seat → Bool)
  (hf : ∀ {p q : Seat}, p.conflict q → f p → f q → False)

abbrev weight (f : Seat → Bool) (p : Seat) : ℕ := (f p).toNat

lemma trivial_bound (s : List Seat) : total (weight f) s ≤ s.length := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [total_cons, List.length_cons]
    have h : weight f p ≤ 1 := by unfold weight; cases f p <;> decide
    omega

include hf in
lemma avoid (p : Seat) (hp : f p) (s : List Seat) :
    total (weight f) (available p s) = total (weight f) s := by
  induction s with
  | nil => rfl
  | cons q r ih =>
    by_cases e : p.conflict q
    · have hq : f q = false := Bool.eq_false_iff.mpr (hf e hp)
      simpa only [available, List.filter_cons, e, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, total_cons, weight, hq, Bool.toNat_false, zero_add] using ih
    · have hq := Bool.eq_false_iff.mpr e
      simp only [available] at *
      simp [hq, ih]

include hf in
lemma clique_sound {s : List Seat} (h : clique s) : total (weight f) s ≤ 1 := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [clique, Bool.and_eq_true] at h
    rw [total_cons]
    cases hp : f p with
    | false => simpa [weight, hp] using ih h.2
    | true =>
      have e : available p s = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro q hq
        have a := List.mem_filter.mp hq
        have t := List.all_eq_true.mp h.1 q a.1
        simp [t] at a
      rw [← avoid f hf p hp s, e]
      simp [weight, hp]

include hf in
lemma cover_sound {c : List (List ℕ)} {s : List Seat} {k : ℕ} (h : cover c k s) :
    total (weight f) s ≤ k := by
  induction c generalizing k s with
  | nil => exact (trivial_bound f s).trans (of_decide_eq_true h)
  | cons js c ih =>
    cases k with
    | zero => simp [cover] at h
    | succ k =>
      simp only [cover, Bool.and_eq_true] at h
      rw [← total_perm _ (takeOut_perm js s), total_append]
      have a := clique_sound f hf h.1
      have b := ih h.2
      omega

include hf in
theorem sound {c : Cut} {k : ℕ} {s : List Seat} (h : check c k s) :
    total (weight f) s ≤ k := by
  induction c generalizing k s with
  | done => exact (trivial_bound f s).trans (of_decide_eq_true h)
  | cover c => exact cover_sound f hf h
  | fork i a b ha hb =>
    cases k with
    | zero => simp [check] at h
    | succ k =>
      rw [← total_perm _ (s.rotate_perm i)]
      rw [check.eq_def] at h
      cases e : s.rotate i with
      | nil => simp
      | cons p r =>
        -- Record the rotation in the hypothesis as well.
        simp only [e, Bool.and_eq_true] at h
        rw [total_cons]
        cases hp : f p with
        | false => simpa [weight, hp] using ha h.1
        | true =>
          rw [← avoid f hf p hp r]
          have w := hb h.2
          have : weight f p = 1 := by simp [weight, hp]
          omega
end
end Local
end Penny
