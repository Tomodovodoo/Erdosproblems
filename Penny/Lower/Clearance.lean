module

public import Penny.Lower.Plot

/-!
# Clearance and disjointness of row graphs

Every site outside a row is farther than half a physical unit from its
graph. For two segments with overlapping horizontal projections, use
clearance at the two ends of the overlap. If the segments met, their
combined vertical variation would have to exceed two scaled units.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

lemma len_nonneg (u v : ℝ) : 0 ≤ len u v := by unfold len; positivity

lemma len_box {x y : ℝ} (a : |x| ≤ 1/2) (b : |y| ≤ 1/2) : len x y ≤ 1 := by
  have hx := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr a
  have hy := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr b
  rw [sq_abs] at hx hy
  unfold len
  linarith

private lemma ends {a b d : ℝ} (h : 4 ≤ len (a-b) d) (e : |b| ≤ 1/2) :
    1 < len a d := by
  have hb := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1/2)).mpr e
  rw [sq_abs] at hb
  unfold len at h ⊢
  nlinarith [sq_nonneg (a+b), sq_nonneg d]

private lemma interpolated {a b u v w z q : ℝ}
    (h₀ : 4 ≤ len (a-u) (b-v)) (h₁ : 4 ≤ len (a-w) (b-z))
    (h : len (w-u) (z-v) < 12) (l : 0 ≤ q) (r : q ≤ 1) :
    1 < len (a-(u+q*(w-u))) (b-(v+q*(z-v))) := by
  have eq : len (a-(u+q*(w-u))) (b-(v+q*(z-v))) =
      (1-q)*len (a-u) (b-v) + q*len (a-w) (b-z) - q*(1-q)*len (w-u) (z-v) := by
    unfold len
    ring
  rw [eq]
  have e : q*(1-q) ≤ 1/4 := by nlinarith [sq_nonneg (q-1/2)]
  have he := mul_le_mul_of_nonneg_right e (len_nonneg (w-u) (z-v))
  linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr r), mul_le_mul_of_nonneg_left h₁ l]

variable {V : Type} {F : Frame V} {D E : List V} {i j k l : V} {t z : ℝ}

lemma Frame.Step.clear (h : F.Step i j) (ki : k ≠ i) (kj : k ≠ j)
    (a : F.x i ≤ t) (b : t ≤ F.x j) :
    1 < len (F.x k - t) (F.y k - F.line i j t) := by
  let q := (t-F.x i)/(F.x j-F.x i)
  have e := sub_pos.mpr h.lt
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr a) e.le
  have hq' : q ≤ 1 := (div_le_one e).mpr (by linarith)
  have ht : F.x i+q*(F.x j-F.x i) = t := by unfold q; field_simp; ring
  have hy : F.y i+q*(F.y j-F.y i) = F.line i j t := by
    unfold Frame.line q
    ring
  have a := interpolated (F.sep i k ki.symm) (F.sep j k kj.symm) h.bound hq hq'
  rwa [ht,hy] at a

lemma OnTrace.clear (h : OnTrace F D t z) (hk : k ∉ D) :
    1 < len (F.x k - t) (F.y k - z) := by
  rcases h with ⟨i,hi,ht,rfl⟩ | ⟨i,hi,j,hj,e,a,b,rfl⟩
  · have s := F.sep i k (fun h => hk (h ▸ hi))
    apply ends (b := F.x i - t)
    · rwa [sub_sub_sub_cancel_right]
    · rwa [abs_sub_comm]
  · exact e.clear (fun h => hk (h.symm ▸ hi)) (fun h => hk (h.symm ▸ hj)) a b

private lemma vertical {d : ℝ} (h : 1 < len 0 d) : 1 < |d| := by
  apply (sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (abs_nonneg _)).mp
  rw [sq_abs]
  norm_num [len] at h ⊢
  exact h

private lemma variation (h : F.Step i j) {s u : ℝ} (hs : F.x i ≤ s)
    (a : s ≤ t) (b : t ≤ u) (hu : u ≤ F.x j) :
    |F.line i j t - F.line i j s| + |F.line i j t - F.line i j u| < 1 := by
  have e : |F.line i j (F.x j) - F.line i j (F.x i)| < 1 := by
    rw [h.finish, Frame.line_start]
    exact h.flat
  rw [Frame.line_diff, abs_of_pos (sub_pos.mpr h.lt)] at e
  rw [Frame.line_diff, Frame.line_diff, abs_of_nonneg (sub_nonneg.mpr a),
      abs_of_nonpos (sub_nonpos.mpr b), ← add_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) e

private lemma segment_gap (h : F.Step i j) (h' : F.Step k l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    {s : ℝ} (p : F.x i ≤ s) (q : s ≤ F.x j) (p' : F.x k ≤ s) (q' : s ≤ F.x l)
    (atEnd : s = F.x i ∨ s = F.x j ∨ s = F.x k ∨ s = F.x l) :
    1 < |F.line i j s - F.line k l s| := by
  rcases atEnd with rfl | rfl | rfl | rfl
  · have e := h'.clear ik il p' q'
    rw [sub_self] at e
    rw [Frame.line_start]
    exact vertical e
  · have e := h'.clear jk jl p' q'
    rw [sub_self] at e
    rw [h.finish]
    exact vertical e
  · have e := h.clear ik.symm jk.symm p q
    rw [sub_self] at e
    rw [Frame.line_start, abs_sub_comm]
    exact vertical e
  · have e := h.clear il.symm jl.symm p q
    rw [sub_self] at e
    rw [h'.finish, abs_sub_comm]
    exact vertical e

lemma segments_apart (h : F.Step i j) (h' : F.Step k l)
    (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l)
    (p : F.x i ≤ t) (q : t ≤ F.x j) (p' : F.x k ≤ t) (q' : t ≤ F.x l) :
    F.line i j t ≠ F.line k l t := by
  intro eq
  let s := max (F.x i) (F.x k)
  let u := min (F.x j) (F.x l)
  have st : s ≤ t := max_le p p'
  have tu : t ≤ u := le_min q q'
  have ps : F.x i ≤ s := le_max_left ..
  have ps' : F.x k ≤ s := le_max_right ..
  have uq : u ≤ F.x j := min_le_left ..
  have uq' : u ≤ F.x l := min_le_right ..
  have se := segment_gap h h' ik il jk jl ps (st.trans q) ps' (st.trans q') (by
    rcases max_choice (F.x i) (F.x k) with e | e
    · exact .inl e
    · exact .inr (.inr (.inl e)))
  have ue := segment_gap h h' ik il jk jl (p.trans tu) uq (p'.trans tu) uq' (by
    rcases min_choice (F.x j) (F.x l) with e | e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inr e)))
  have sep (w : ℝ) (hw : 1 < |F.line i j w - F.line k l w|) :
      1 < |F.line i j t - F.line i j w| + |F.line k l t - F.line k l w| := by
    rw [← eq, abs_sub_comm (F.line i j t) (F.line i j w)]
    exact hw.trans_le (abs_sub_le ..)
  linarith [variation h ps st tu uq, variation h' ps' st tu uq', sep s se, sep u ue]

lemma OnTrace.apart (h : OnTrace F D t z) (h' : OnTrace F E t z)
    (ne : ∀ i ∈ D, ∀ j ∈ E, i ≠ j) : False := by
  have he (i : V) (hi : i ∈ D) : i ∉ E := fun hj => ne i hi i hj rfl
  rcases h with ⟨i,hi,e,rfl⟩ | ⟨i,hi,j,hj,a,p,q,eq⟩
  · have ex := h'.clear (he _ hi)
    exact ex.not_ge (len_box (by rwa [abs_sub_comm]) (by simp))
  rcases h' with ⟨k,hk,e,rfl⟩ | ⟨k,hk,l,hl,b,p',q',eq'⟩
  · have ex := a.clear (ne _ hi _ hk).symm (ne _ hj _ hk).symm p q
    rw [← eq] at ex
    exact ex.not_ge (len_box (by rwa [abs_sub_comm]) (by simp))
  exact segments_apart a b (ne _ hi _ hk) (ne _ hi _ hl) (ne _ hj _ hk) (ne _ hj _ hl)
    p q p' q' (eq.symm.trans eq')

end
end Penny.Rows
