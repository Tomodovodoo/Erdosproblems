module

public import Penny.Upper.Local
public import Penny.Upper.Lattice

@[expose] public section

/-!
# Charging independent sets to the pieces

A joint is charged to a piece only when the corresponding cap is absent.
The two caps touch, so at least one piece counts a selected joint. When a
joint crosses a cell boundary, the second charge lies in a neighboring cell.
-/
namespace Penny
open Finset
set_option autoImplicit false
set_option maxHeartbeats 600000

structure Piece where
  seats : List Seat
  upper : ℕ
  plan : Local.Cut

def Piece.check (p : Piece) := Local.check p.plan p.upper p.seats

noncomputable def credit (f : Plane → Bool) (t : Plane) : Seat → ℕ :=
  Local.weight (Seat.hit f t)

lemma sum_pieces {ps : List Piece} (h : ps.all Piece.check) {f : Plane → Bool}
    (hf : Free f) (t : Plane) :
    total (credit f t) (ps.flatMap Piece.seats) ≤ total Piece.upper ps := by
  rw [total_flat]
  apply total_le
  intro p hp
  exact Local.sound (Seat.hit f t) (fun {_ _} => Seat.incompatible hf t)
    (c := p.plan) (List.all_eq_true.mp h p hp)

inductive Dir where
  | here
  | east
  | north

def step (u v : P) : Dir → P
  | .here => P.origin
  | .east => u
  | .north => v

inductive Atom where
  | single (i : ℕ) (p : P)
  | shared (i : ℕ) (p a b : P) (d : Dir)

namespace Atom

def site : Atom → P
  | .single _ p | .shared _ p _ _ _ => p

def seats (u v : P) : Atom → List Seat
  | .single i p => [⟨2*i,p,none⟩]
  | .shared i p a b d =>
    [⟨2*i,p,some a⟩, ⟨2*i+1,p.sub (step u v d),some b⟩]

def check (u v : P) : Atom → Bool
  | .single .. => true
  | .shared _ _ a b d => a.contact (b.add (step u v d))

end Atom

/-- Stable binary partitions. Only the permutation property is needed. -/
def radix : ℕ → List Seat → List Seat
  | 0, s => s
  | n+1, s =>
    let t := radix n s
    let test := fun a : Seat => a.tag.testBit n
    t.filter test ++ t.filter (fun a => !test a)

lemma radix_perm (n : ℕ) (s : List Seat) : (radix n s).Perm s := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    exact (List.filter_append_perm (fun a : Seat => a.tag.testBit n) (radix n s)).trans ih

def ordered (s : List Seat) := radix 10 s

lemma total_ordered (w : Seat → ℕ) {s r : List Seat} (h : ordered s = ordered r) :
    total w s = total w r := by
  have a : (ordered s).Perm s := radix_perm _ _
  have b : (ordered r).Perm r := radix_perm _ _
  rw [← total_perm w a, ← total_perm w b, h]

noncomputable def squareSum (u v : P) (m : ℕ) (w : Plane → ℕ) :=
  ∑ i ∈ range m, ∑ j ∈ range m, w (offset u v i j)

section
variable (u v : P) (m : ℕ)

lemma sum_add (a b : Plane → ℕ) :
    squareSum u v m (fun t => a t + b t) = squareSum u v m a + squareSum u v m b := by
  simp [squareSum, Finset.sum_add_distrib]

lemma sum_mono (a b : Plane → ℕ) (h : ∀ t, a t ≤ b t) :
    squareSum u v m a ≤ squareSum u v m b :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _

noncomputable def selected (f : Plane → Bool) (t : Plane) (p : P) : ℕ :=
  (f (physical (p.val + t))).toNat

lemma one_joint {p a b r : P} (e : a.contact (b.add r))
    {f : Plane → Bool} (hf : Free f) (t : Plane) (i : ℕ) :
    selected f t p ≤ credit f t ⟨2*i,p,some a⟩ +
      credit f (t + r.val) ⟨2*i+1,p.sub r,some b⟩ := by
  have h : ¬(f (physical (a.val+t)) = true ∧ f (physical (b.val+(t+r.val))) = true) := by
    rintro ⟨ha,hb⟩
    apply hf _ _ ha hb
    rw [physical_d2, show b.val + (t+r.val) = (b.add r).val + t by
      rw [P.val_add]; abel, metricSq_shift]
    exact P.contact_sound _ _ e
  have ep : (p.sub r).val + (t+r.val) = p.val + t := by rw [P.val_sub]; abel
  simp only [credit, Local.weight, Seat.hit, selected, ep]
  cases x : f (physical (p.val+t)) <;>
    cases y : f (physical (a.val+t)) <;>
    cases z : f (physical (b.val+(t+r.val))) <;> simp_all

end

structure Certificate (t : Tree) (u v : P) (xs : List Atom) (ps : List Piece)
    (n k : ℕ) : Prop where
  valid : Valid u v t
  count : t.pts.length = n
  points : t.pts = xs.map Atom.site
  contacts : xs.all (Atom.check u v)
  matching : ordered (xs.flatMap (Atom.seats u v)) = ordered (ps.flatMap Piece.seats)
  locals : ps.all Piece.check
  budget : total Piece.upper ps = k

end Penny
