module

public import Penny.Basic

@[expose] public section

/-!
# Exact arithmetic for the packing

Each coordinate is a sum on the ordered basis 1, √33, √321, √33 √321,
with common denominator 2808. The second coordinate is measured in units
of √3. Positive separation is certified by enclosures, and unit distances
by reduction of squares.
-/
namespace Penny
set_option autoImplicit false
set_option maxHeartbeats 800000

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace Quad
noncomputable def val (z : Quad) : ℝ :=
  z.a + z.b * Real.sqrt 33 + z.c * Real.sqrt 321 +
    z.d * (Real.sqrt 33 * Real.sqrt 321)

def sub (p q : Quad) : Quad :=
  ⟨p.a-q.a, p.b-q.b, p.c-q.c, p.d-q.d⟩

def add (p q : Quad) : Quad :=
  ⟨p.a+q.a, p.b+q.b, p.c+q.c, p.d+q.d⟩

def square (z : Quad) : Quad :=
  ⟨z.a*z.a + 33*z.b*z.b + 321*z.c*z.c + 10593*z.d*z.d,
   2*(z.a*z.b + 321*z.c*z.d), 2*(z.a*z.c + 33*z.b*z.d), 2*(z.a*z.d + z.b*z.c)⟩

@[simp] theorem val_sub (p q : Quad) : (p.sub q).val = p.val - q.val := by
  simp [val, sub]
  ring

@[simp] theorem val_add (p q : Quad) : (p.add q).val = p.val + q.val := by
  simp [val, add]
  ring

theorem val_square (z : Quad) : z.square.val = z.val ^ 2 := by
  simp [val, square]
  ring_nf
  simp only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 321)]
  ring

def middle (z : Quad) : ℤ := z.a*1000000 + z.b*5744562 + z.c*17916472 + z.d*102922300
def error (z : Quad) : ℤ := |z.b| + |z.c| + |z.d|

private theorem err_term (b : ℤ) (x v : ℝ) (h : v ≤ x) (h' : x ≤ v+1) :
    |(b : ℝ)*x - b*v| ≤ |(b : ℝ)| := by
  rw [← mul_sub, abs_mul]
  have z : |x - v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [mul_one] using mul_le_mul_of_nonneg_left z (abs_nonneg (b : ℝ))

theorem estimate (z : Quad) :
    |z.val * 1000000 - z.middle| ≤ (z.error : ℝ) := by
  have b := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  have c := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 321)
  have d : (Real.sqrt 33 * Real.sqrt 321)^2 = 10593 := by
    rw [mul_pow, b, c]
    norm_num
  have eb := err_term z.b (Real.sqrt 33*1000000) 5744562
    (by nlinarith [Real.sqrt_nonneg 33]) (by nlinarith [Real.sqrt_nonneg 33])
  have ec := err_term z.c (Real.sqrt 321*1000000) 17916472
    (by nlinarith [Real.sqrt_nonneg 321]) (by nlinarith [Real.sqrt_nonneg 321])
  have hn : 0 ≤ Real.sqrt 33 * Real.sqrt 321 := by positivity
  have ed := err_term z.d (Real.sqrt 33*Real.sqrt 321*1000000) 102922300
    (by nlinarith only [hn, d]) (by nlinarith only [hn, d])
  rw [abs_le] at eb ec ed ⊢
  simp only [val, error, middle]
  push_cast
  constructor <;> linarith

end Quad

/-- A coordinate pair. The mark records membership in the independent set
that witnesses sharpness for this family. It has no effect on the geometry. -/
structure P where
  x : Quad
  y : Quad
  mark : Bool
  deriving DecidableEq

noncomputable def physical (p : Plane) : Plane := (p.1, Real.sqrt 3 * p.2)

noncomputable def metricSq (p q : Plane) : ℝ :=
  (p.1-q.1)^2 + 3*(p.2-q.2)^2

lemma physical_d2 (p q : Plane) : d2 (physical p) (physical q) = metricSq p q := by
  simp only [physical, d2, metricSq]
  rw [← mul_sub, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

lemma metricSq_self (p : Plane) : metricSq p p = 0 := by simp [metricSq]
lemma metricSq_comm (p q : Plane) : metricSq p q = metricSq q p := by
  unfold metricSq
  ring
lemma metricSq_shift (p q t : Plane) : metricSq (p+t) (q+t) = metricSq p q := by
  simp [metricSq]

namespace P
noncomputable def val (p : P) : Plane := (p.x.val/2808, p.y.val/2808)
def sub (p q : P) : P := ⟨p.x.sub q.x, p.y.sub q.y, p.mark⟩
def add (p q : P) : P := ⟨p.x.add q.x, p.y.add q.y, p.mark⟩
def origin : P := ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,false⟩

@[simp] theorem val_sub (p q : P) : (p.sub q).val = p.val - q.val := by
  ext <;> simp [val, sub, sub_div]
@[simp] theorem val_add (p q : P) : (p.add q).val = p.val + q.val := by
  ext <;> simp [val, add, add_div]
@[simp] theorem val_origin : origin.val = 0 := by simp [origin, val, Quad.val]

def norm (p : P) : Quad :=
  let u := p.x.square
  let v := p.y.square
  ⟨u.a + 3*v.a, u.b + 3*v.b, u.c + 3*v.c, u.d + 3*v.d⟩

theorem val_norm (p : P) : p.norm.val = p.x.val^2 + 3*p.y.val^2 := by
  rw [← Quad.val_square, ← Quad.val_square]
  simp [Quad.val, norm]
  ring

def contact (p q : P) : Bool := decide ((p.sub q).norm = ⟨7884864,0,0,0⟩)

theorem contact_sound (p q : P) (h : p.contact q) : metricSq p.val q.val = 1 := by
  have e := (p.sub q).val_norm
  rw [show (p.sub q).norm = ⟨7884864,0,0,0⟩ from of_decide_eq_true h] at e
  simp only [sub, Quad.val_sub] at e
  norm_num [Quad.val] at e
  simp only [metricSq, val]
  rw [← sub_div, ← sub_div, div_pow, div_pow, ← mul_div_assoc, ← add_div]
  norm_num [Quad.val]
  linarith

end P

/-- All distinct sites are separated, and two marked sites are farther apart. -/
def Safe (p q : P) (d : ℝ) : Prop :=
  1 ≤ d ∧ (p.mark = true → q.mark = true → d ≠ 1)

lemma Safe.far {p q : P} {d : ℝ} (h : 1 < d) : Safe p q d :=
  ⟨h.le, fun _ _ => h.ne'⟩

lemma Safe.swap {p q : P} {d : ℝ} (h : Safe p q d) : Safe q p d :=
  ⟨h.1, fun a b => h.2 b a⟩

end Penny
