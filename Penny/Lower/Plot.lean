module

public import Penny.Lower.Tracks

/-!
# Drawing a row

Interpolate consecutive sites linearly and extend horizontally by half a
unit at each end. In the chosen coordinates the resulting function is
1-Lipschitz. We keep the function on the whole line and specify the two
ends of the portion actually used.
-/

@[expose] public section

namespace Penny.Rows
noncomputable section

def Gentle (f : ℝ → ℝ) : Prop := ∀ s t, |f t - f s| ≤ |t - s|

lemma Gentle.cont {f : ℝ → ℝ} (h : Gentle f) : Continuous f := by
  refine Metric.continuous_iff.mpr fun b ε he => ⟨ε, he, ?_⟩
  intro a ha
  rw [Real.dist_eq] at ha ⊢
  exact (h b a).trans_lt ha

lemma Gentle.paste {f g : ℝ → ℝ} (hf : Gentle f) (hg : Gentle g) (u : ℝ)
    (hu : f u = g u) : Gentle (fun t => if t ≤ u then f t else g t) := by
  have bridge (s t : ℝ) (hs : s ≤ u) (ht : u ≤ t) : |g t - f s| ≤ |t - s| := by
    refine (abs_sub_le (g t) (g u) (f s)).trans ?_
    have a := hg u t
    have b := hf s u
    rw [hu] at b
    rw [abs_of_nonneg (sub_nonneg.mpr ht)] at a
    rw [abs_of_nonneg (sub_nonneg.mpr hs)] at b
    rw [abs_of_nonneg (sub_nonneg.mpr (hs.trans ht))]
    linarith
  intro s t
  dsimp only
  split_ifs with ht hs hs
  · exact hf s t
  · rw [abs_sub_comm, abs_sub_comm t]
    exact bridge t s ht (le_of_not_ge hs)
  · exact bridge s t hs (le_of_not_ge ht)
  · exact hg s t

structure Curve where
  lo : ℝ
  hi : ℝ
  y : ℝ → ℝ

def Curve.Here (c : Curve) (t : ℝ) : Prop := c.lo ≤ t ∧ t ≤ c.hi

variable {V : Type} {F : Frame V} {i j : V} {D : List V} {c : Curve}

namespace Frame

def line (F : Frame V) (i j : V) (t : ℝ) : ℝ :=
  F.y i + (t - F.x i) * ((F.y j - F.y i) / (F.x j - F.x i))

@[simp] lemma line_start (F : Frame V) (i j : V) : F.line i j (F.x i) = F.y i := by
  simp [line]

lemma Step.finish (h : F.Step i j) : F.line i j (F.x j) = F.y j := by
  have e := (sub_pos.mpr h.lt).ne'
  unfold line
  field_simp
  ring

lemma line_diff (F : Frame V) (i j : V) (s t : ℝ) :
    |F.line i j t - F.line i j s| = |t - s| * |(F.y j - F.y i) / (F.x j - F.x i)| := by
  rw [← abs_mul]
  congr 1
  unfold line
  ring

lemma Step.gentle (h : F.Step i j) : Gentle (F.line i j) := by
  have e := sub_pos.mpr h.lt
  intro s t
  rw [line_diff, abs_div, abs_of_pos e]
  apply mul_le_of_le_one_right (abs_nonneg _)
  exact (div_le_one e).mpr (by linarith [h.flat, h.gap])

end Frame

/-- A point on a step or on one of the two short extensions. -/
def OnTrace (F : Frame V) (D : List V) (t z : ℝ) :=
  (∃ i ∈ D, |t - F.x i| ≤ 1/2 ∧ z = F.y i) ∨
  (∃ i ∈ D, ∃ j ∈ D, F.Step i j ∧ F.x i ≤ t ∧ t ≤ F.x j ∧ z = F.line i j t)

lemma OnTrace.mono {t z : ℝ} {D' : List V} (h : OnTrace F D t z) (s : D ⊆ D') :
    OnTrace F D' t z := by
  rcases h with ⟨i,hi,e⟩ | ⟨i,hi,j,hj,e⟩
  · exact .inl ⟨i,s hi,e⟩
  · exact .inr ⟨i,s hi,j,s hj,e⟩

structure Plots (F : Frame V) (D : List V) (c : Curve) : Prop where
  lip : Gentle c.y
  span : ∀ i ∈ D, c.lo ≤ F.x i - 1/2 ∧ F.x i + 1/2 ≤ c.hi
  site : ∀ i ∈ D, c.y (F.x i) = F.y i
  trace : ∀ t, c.Here t → OnTrace F D t (c.y t)

private lemma draw_from (F : Frame V) (i : V) (D : List V) (h : (i :: D).IsChain F.Step) :
    ∃ c : Curve, c.lo = F.x i - 1/2 ∧ Plots F (i :: D) c := by
  induction D generalizing i with
  | nil =>
    refine ⟨⟨F.x i - 1/2,F.x i + 1/2,fun _ => F.y i⟩, rfl,
      ⟨fun s t => by simp, by simp, by simp, ?_⟩⟩
    rintro t ⟨hl,hr⟩
    dsimp at hl hr
    exact .inl ⟨i, by simp, abs_le.mpr (by constructor <;> linarith), rfl⟩
  | cons j D ih =>
    obtain ⟨e, h⟩ := List.isChain_cons_cons.mp h
    obtain ⟨c, lo, p⟩ := ih j h
    let f := fun t => F.line i j (max t (F.x i))
    have hf : Gentle f := fun s t =>
      (e.gentle _ _).trans (abs_max_sub_max_le_abs _ _ _)
    have meet : f (F.x j) = c.y (F.x j) := by
      simp [f, max_eq_left e.lt.le, e.finish, p.site j (List.mem_cons_self ..)]
    let g := fun t => if t ≤ F.x j then f t else c.y t
    have le (k : V) (hk : k ∈ j :: D) : F.x j ≤ F.x k := by
      have := (p.span k hk).1
      linarith
    have sj := (p.span j (List.mem_cons_self ..)).2
    refine ⟨⟨F.x i - 1/2,c.hi,g⟩, rfl,
      ⟨hf.paste p.lip _ meet, ?_, ?_, ?_⟩⟩
    · intro k hk
      dsimp
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨le_rfl, by linarith [e.lt]⟩
      · exact ⟨by linarith [le _ hk, e.lt], (p.span _ hk).2⟩
    · intro k hk
      change g _ = _
      rcases List.mem_cons.mp hk with rfl | hk
      · simp [g, f, e.lt.le]
      · have hk' := p.site _ hk
        rcases (le _ hk).eq_or_lt with he | he
        · rw [← he] at hk' ⊢
          simpa [g,meet] using hk'
        · simp [g, he.not_ge, hk']
    · rintro t ⟨hl,hr⟩
      change F.x i - 1/2 ≤ t at hl
      change OnTrace _ _ _ (if t ≤ F.x j then f t else c.y t)
      split_ifs with ht
      · rcases le_total t (F.x i) with hti | hti
        · exact .inl ⟨i, by simp, abs_le.mpr (by constructor <;> linarith),
            by simp [f,max_eq_right hti]⟩
        · exact .inr ⟨i, by simp, j, by simp, e, hti, ht, by simp [f,max_eq_left hti]⟩
      · exact (p.trace t ⟨by linarith, hr⟩).mono (List.subset_cons_of_subset _ (List.Subset.refl _))

lemma draw (F : Frame V) (D : List V) :
    ∃ c : Curve, D ≠ [] → D.IsChain F.Step → Plots F D c := by
  by_cases good : D ≠ [] ∧ D.IsChain F.Step
  · cases D with
    | nil => exact (good.1 rfl).elim
    | cons i D =>
      obtain ⟨c, _, p⟩ := draw_from _ _ _ good.2
      exact ⟨c,fun _ _ => p⟩
  · exact ⟨⟨0,0,fun _ => 0⟩,fun hn hc => (good ⟨hn,hc⟩).elim⟩

def graph (F : Frame V) (D : List V) : Curve := Classical.choose (draw F D)

namespace Tracks
variable (T : Tracks F)

def plot (i : V) : Curve := graph F (T.row i)

lemma spec (i : V) : Plots F (T.row i) (T.plot i) := by
  apply Classical.choose_spec (draw F (T.row i)) _ (T.chain i)
  intro h
  have := T.mem i
  simp [h] at this

lemma plot_eq (e : T.row i = T.row j) : T.plot i = T.plot j :=
  congrArg (graph F) e

lemma near (i : V) {t : ℝ} (h : |t - F.x i| ≤ 1/2) :
    (T.plot i).Here t ∧ |(T.plot i).y t - F.y i| ≤ 1/2 := by
  have p := T.spec i
  have a := p.lip (F.x i) t
  rw [p.site i (T.mem i)] at a
  obtain ⟨l,r⟩ := p.span i (T.mem i)
  obtain ⟨b,d⟩ := abs_le.mp h
  exact ⟨⟨by linarith,by linarith⟩,a.trans h⟩

lemma width (i : V) : (T.plot i).lo + 1 ≤ (T.plot i).hi := by
  obtain ⟨l,r⟩ := (T.spec i).span i (T.mem i)
  linarith

end Tracks

end
end Penny.Rows
