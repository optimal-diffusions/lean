import SqrtDiffusion.Predictor.NovemberSelectedPredictorConstants

/-! Exact logarithmic cost of the selected square mesh. -/

noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins

/-- A positive dyadic index with an explicit ceiling budget. -/
theorem exists_dyadic_index {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (hlog : -Real.log x ≤ q*Real.log 2) :
    ∃ n : ℕ, 0 < n ∧ (1/2:ℝ)^n ≤ x ∧ (n:ℝ) ≤ q+2 := by
  let n := Nat.ceil q + 1
  have hn : q ≤ (n:ℝ) := by
    have h := Nat.le_ceil q
    dsimp [n]; push_cast
    linarith
  refine ⟨n,by dsimp [n]; omega,?_,?_⟩
  · have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
    apply (Real.log_le_log_iff (by positivity) hx).1
    rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub]
    nlinarith only [hlog,mul_le_mul_of_nonneg_right hn h₂.le]
  · have h := Nat.ceil_lt_add_one hq
    dsimp [n]; push_cast
    linarith

/-- The dyadic interpolation order and the startup resolution are two
independent logarithmic budgets, with the manuscript's stronger η^(3/2)
scale used for the latter. -/
theorem exists_selected_dyadic_orders {η cj cr : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hcj : 0 < cj) (hcr : 0 < cr) :
    let t := 1-Real.log η
    let B := (max |Real.log cj| |Real.log cr| + 2)/Real.log 2 + 2
    ∃ J r : ℕ, 0 < J ∧ 0 < r ∧ (1/2:ℝ)^J ≤ cj*η*Real.sqrt η ∧
      (1/2:ℝ)^r ≤ cr*Real.sqrt η ∧ (J:ℝ) ≤ B*t ∧ (r:ℝ) ≤ B*t := by
  dsimp only
  let t := 1-Real.log η
  let A := (max |Real.log cj| |Real.log cr| + 2)/Real.log 2
  have hηlog : Real.log η ≤ 0 := Real.log_nonpos hη.le hη₁
  have ht : 1 ≤ t := by dsimp [t]; linarith
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA0 : 0 ≤ A := by
    apply div_nonneg _ h₂.le
    linarith only [(abs_nonneg (Real.log cj)).trans (le_max_left |Real.log cj| |Real.log cr|)]
  have hAx : A*Real.log 2 = max |Real.log cj| |Real.log cr| + 2 := by
    dsimp [A]; field_simp
  have hJlog : -Real.log (cj*η*Real.sqrt η) ≤ (A*t)*Real.log 2 := by
    rw [Real.log_mul (mul_ne_zero hcj.ne' hη.ne') (Real.sqrt_pos.2 hη).ne',
      Real.log_mul hcj.ne' hη.ne',Real.log_sqrt hη.le]
    rw [show A*t*Real.log 2=(A*Real.log 2)*t by ring,hAx]
    dsimp [t]
    have hm : 0 ≤ max |Real.log cj| |Real.log cr| :=
      (abs_nonneg _).trans (le_max_left _ _)
    nlinarith only [(neg_le_abs (Real.log cj)).trans (le_max_left |Real.log cj| |Real.log cr|),hηlog,
      mul_nonneg hm (neg_nonneg.mpr hηlog)]
  have hrlog : -Real.log (cr*Real.sqrt η) ≤ (A*t)*Real.log 2 := by
    rw [Real.log_mul hcr.ne' (Real.sqrt_pos.2 hη).ne',Real.log_sqrt hη.le]
    rw [show A*t*Real.log 2=(A*Real.log 2)*t by ring,hAx]
    dsimp [t]
    have hm : 0 ≤ max |Real.log cj| |Real.log cr| :=
      (abs_nonneg _).trans (le_max_right _ _)
    nlinarith only [(neg_le_abs (Real.log cr)).trans (le_max_right |Real.log cj| |Real.log cr|),hηlog,
      mul_nonneg hm (neg_nonneg.mpr hηlog)]
  have hq : 0 ≤ A*t := mul_nonneg hA0 (by linarith)
  obtain ⟨J,hJ,hJcut,hJcost⟩ := exists_dyadic_index (by positivity) hq hJlog
  obtain ⟨r,hr,hrcut,hrcost⟩ := exists_dyadic_index (by positivity) hq hrlog
  have hbudget : A*t+2 ≤ (A+2)*t := by nlinarith only [ht]
  exact ⟨J,r,hJ,hr,hJcut,hrcut,hJcost.trans hbudget,hrcost.trans hbudget⟩

/-- One integer mesh choice supplies the causal stencil margin, the
quadratic per-block complexity, and the cubic total bound. -/
theorem exists_selected_square_mesh {η γ cj cr : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hγ : 0 < γ) (hcj : 0 < cj) (hcr : 0 < cr) :
    let t := 1-Real.log η
    let B := (max |Real.log cj| |Real.log cr| + 2)/Real.log 2 + 2
    let M := max 2 (8/γ)*B^2+1
    ∃ J r m : ℕ, 0 < J ∧ 0 < r ∧ 0 < m ∧ 2*r^2 ≤ m ∧
      8*(r:ℝ)^2 ≤ γ*(m:ℝ) ∧ (1/2:ℝ)^J ≤ cj*η*Real.sqrt η ∧
      (1/2:ℝ)^r ≤ cr*Real.sqrt η ∧ (m:ℝ) ≤ M*t^2 ∧
      (((J+1)*m:ℕ):ℝ) ≤ (B+1)*M*t^3 := by
  dsimp only
  let t := 1-Real.log η
  let B := (max |Real.log cj| |Real.log cr| + 2)/Real.log 2 + 2
  let C := max 2 (8/γ)
  let M := C*B^2+1
  have ht : 1 ≤ t := by dsimp [t]; linarith [Real.log_nonpos hη.le hη₁]
  obtain ⟨J,r,hJ,hr,hJcut,hrcut,hJcost,hrcost⟩ :=
    exists_selected_dyadic_orders hη hη₁ hcj hcr
  change (J:ℝ) ≤ B*t at hJcost
  change (r:ℝ) ≤ B*t at hrcost
  have hC : 2 ≤ C := le_max_left _ _
  have hC₀ : 0 ≤ C := by linarith
  let m := Nat.ceil (C*(r:ℝ)^2)
  have hm : C*(r:ℝ)^2 ≤ (m:ℝ) := Nat.le_ceil _
  have hm₀ : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    have hp : 0 < (r:ℝ) := by exact_mod_cast hr
    have hP : 0 < C*(r:ℝ)^2 := mul_pos (by linarith) (by positivity)
    rw [hz,Nat.cast_zero] at hm
    linarith)
  have hmin : 2*(r:ℝ)^2 ≤ (m:ℝ) :=
    (mul_le_mul_of_nonneg_right hC (sq_nonneg _)).trans hm
  have hSt : 8*(r:ℝ)^2 ≤ γ*(m:ℝ) := by
    have hc := (div_le_iff₀ hγ).1 (le_max_right 2 (8/γ))
    have H := mul_le_mul_of_nonneg_right hc (sq_nonneg (r:ℝ))
    nlinarith only [H,mul_le_mul_of_nonneg_left hm hγ.le]
  have hmcost : (m:ℝ) ≤ M*t^2 := by
    have hce : (m:ℝ) ≤ C*(r:ℝ)^2+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hR := pow_le_pow_left₀ (Nat.cast_nonneg _) hrcost 2
    have h1 : 1 ≤ t^2 := by nlinarith only [ht,sq_nonneg (t-1)]
    dsimp [M]
    nlinarith only [hce,mul_le_mul_of_nonneg_left hR hC₀,h1]
  have hTotal : (((J+1)*m:ℕ):ℝ) ≤ (B+1)*M*t^3 := by
    push_cast
    have hJ' : (J:ℝ)+1 ≤ (B+1)*t := by nlinarith only [hJcost,ht]
    calc
      _ ≤ ((B+1)*t)*(M*t^2) := mul_le_mul hJ' hmcost (Nat.cast_nonneg _)
        ((by positivity : 0 ≤ (J:ℝ)+1).trans hJ')
      _ = _ := by ring
  exact ⟨J,r,m,hJ,hr,hm₀,by exact_mod_cast hmin,hSt,hJcut,hrcut,hmcost,hTotal⟩

/-- Fix the two dyadic constants before selecting η. The first also
guarantees the sharper true startup velocity bound used on good tapes. -/
theorem exists_startup_fit_fractions {a C γ : ℝ}
    (ha : 0 ≤ a) (hC : 1 ≤ C) (hγ : 0 < γ) :
    ∃ cj cr : ℝ, 0 < cj ∧ 0 < cr ∧
      cj*(a+1/256) ≤ 1/256 ∧ a*cr ≤ 1/256 ∧ a*C*cj/γ ≤ 1/256 := by
  have hC₀ : 0 < C := by linarith
  let cj := min (1/(256*(a+1))) (γ/(256*(a*C+1)))
  let cr := 1/(256*(a+1))
  have hcj : 0 < cj := lt_min (by positivity) (by positivity)
  have hcr : 0 < cr := by positivity
  have h1 : cj ≤ cr := min_le_left _ _
  have h2 : cj ≤ γ/(256*(a*C+1)) := min_le_right _ _
  refine ⟨cj,cr,hcj,hcr,?_,?_,?_⟩
  · have H := (le_div_iff₀ (show 0 < 256*(a+1) by positivity)).1 h1
    have hn : 0 ≤ cj := hcj.le
    nlinarith only [H,hn]
  · have H : cr*(256*(a+1)) ≤ 1 := (le_div_iff₀ (show 0 < 256*(a+1) by positivity)).1 le_rfl
    nlinarith only [H,hcr.le]
  · apply (div_le_iff₀ hγ).2
    have H := (le_div_iff₀ (show 0 < 256*(a*C+1) by positivity)).1 h2
    nlinarith only [H,hcj.le]

/-- Fix one tilt for the complete range of η after fixing the mesh
precision, before any physical step or dimension is chosen. -/
theorem exists_uniform_predictor_tilt {γ cj cr : ℝ}
    (hγ : 0 < γ) (hcj : 0 < cj) (hcr : 0 < cr) :
    let B := (max |Real.log cj| |Real.log cr| + 2)/Real.log 2 + 2
    let M := max 2 (8/γ)*B^2+1
    ∃ c : ℝ, 0 < c ∧ ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      ∃ J r m : ℕ, 0 < J ∧ 0 < r ∧ 0 < m ∧ 2*r^2 ≤ m ∧
      8*(r:ℝ)^2 ≤ γ*(m:ℝ) ∧ (1/2:ℝ)^J ≤ cj*η*Real.sqrt η ∧
      (1/2:ℝ)^r ≤ cr*Real.sqrt η ∧
      (m:ℝ) ≤ M*(1-Real.log η)^2 ∧
      (((J+1)*m:ℕ):ℝ) ≤ (B+1)*M*(1-Real.log η)^3 ∧ c*η*(m:ℝ) ≤ 1 := by
  dsimp only
  let B := (max |Real.log cj| |Real.log cr| + 2)/Real.log 2 + 2
  let M := max 2 (8/γ)*B^2+1
  have hM : 0 < M := by
    dsimp [M]
    have hC : 0 ≤ max 2 (8/γ) := (by norm_num : (0:ℝ) ≤ 2).trans (le_max_left _ _)
    positivity
  let c := 1/(6*M)
  have hc : 0 < c := by positivity
  have hFit : 6*c*M ≤ 1 := by
    dsimp [c]
    apply le_of_eq
    field_simp
  refine ⟨c,hc,?_⟩
  intro η hη hη₁
  obtain ⟨J,r,m,hJ,hr,hm,hmin,hSt,hJcut,hrcut,hmcost,hNcost⟩ :=
    exists_selected_square_mesh hη hη₁ hγ hcj hcr
  exact ⟨J,r,m,hJ,hr,hm,hmin,hSt,hJcut,hrcut,hmcost,hNcost,
    fullHorizon_uniform_tilt_margin hη hη₁ hc.le hM.le hmcost hFit⟩

end SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
