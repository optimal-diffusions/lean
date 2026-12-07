import SqrtDiffusion.Predictor.NovemberSelectedPredictorTape
import SqrtDiffusion.Predictor.NovemberCausalPaidAccuracy
import SqrtDiffusion.Predictor.NovemberCausalHorizonTiming

/-! Scalar identities for the chosen predictor step in the November
manuscript. Write `L₁*h*L = ch` and `ε² = η*L`; the two Gaussian
likelihood costs and the interpolation startup use these same scales. -/

open MeasureTheory SqrtDiffusion.Posterior
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins

/-- The joint small-step bounds control a tube of radius `h*√(η L)`
against a `√D` moment cutoff, even when `D` is much larger than `L`. -/
theorem tube_mul_sqrt_dim {h η L L₁ D ch : ℝ}
    (_hh : 0 ≤ h) (hη : 0 ≤ η) (hL : 0 ≤ L) (h₁ : 0 < L₁)
    (hD : 0 ≤ D) (hch : 0 ≤ ch)
    (hStep : L₁*h*L = ch) (hDim : L₁*η*h*D ≤ ch) :
    (h*Real.sqrt (η*L))*Real.sqrt D ≤ ch/L₁ := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    ((h*Real.sqrt (η*L))*Real.sqrt D)^2 =
        (L₁*h*L)*(L₁*η*h*D)/(L₁^2) := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hD,Real.sq_sqrt (mul_nonneg hη hL)]
      field_simp [h₁.ne']
    _ ≤ (ch/L₁)^2 := by
      rw [hStep, div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hDim hch

/-- Exact value of the position part of the Gaussian comparison. The
assumed smallness of `ch/c_a` is dimension-free and independent of η. -/
theorem position_query_shift_eq {h η L L₁ c ch : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hc : 0 < c) (h₁ : 0 < L₁) (hL : 0 ≤ L)
    (hStep : L₁*h*L = ch) :
    L₁*((h*Real.sqrt (η*L))^2/(c*η*h)) = ch/c := by
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hη.le hL), ← hStep]
  field_simp [hh.ne',hη.ne',hc.ne']

/-- The second, anchor-dependent part of the same Gaussian shift retains
the factor η and is bounded at the selected physical clock. -/
theorem anchor_query_shift_le {h η L L₁ c ch C a : ℝ}
    (hh : 0 ≤ h) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (h₁ : 0 ≤ L₁) (hL : 0 ≤ L) (hc : 0 ≤ c) (hch : 0 ≤ ch)
    (ha : 0 ≤ a) (hA : a ≤ C*Real.sqrt L)
    (hStep : L₁*h*L = ch) :
    L₁*(c*η*h)*a^2 ≤ c*C^2*ch := by
  calc
    _ ≤ L₁*(c*η*h)*(C*Real.sqrt L)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hA 2) (by positivity)
    _ = (c*C^2)*(η*(L₁*h*L)) := by rw [mul_pow,Real.sq_sqrt hL]; ring
    _ ≤ _ := by
      rw [hStep]
      exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hη₁ hch)
        (by positivity)

/-- The prefactor times the local Frobenius scale is proportional to
`√(c_a ch) ε`, rather than the radial cutoff scale. -/
theorem localization_scale_eq {h η L L₁ c ch : ℝ}
    (hh : 0 ≤ h) (hη : 0 ≤ η) (hL : 0 ≤ L) (h₁ : 0 ≤ L₁) (hc : 0 ≤ c)
    (hStep : L₁*h*L = ch) :
    Real.sqrt (c*η*h*L₁)*L = Real.sqrt (c*ch)*Real.sqrt (η*L) := by
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity)
  all_goals
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ c*η*h*L₁),
      Real.sq_sqrt (show 0 ≤ c*ch by rw [←hStep]; positivity),
      Real.sq_sqrt (mul_nonneg hη hL),←hStep]
    ring_nf
    exact le_rfl

/-- The combined shift bound with the same precision and confidence as
the paid predictor, taking the Gaussian comparison constant to be one. -/
theorem query_shift_selected {h η L L₁ c ch C a : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hη₁ : η ≤ 1) (hc : 0 < c)
    (h₁ : 0 < L₁) (hL : 0 ≤ L) (hch : 0 ≤ ch)
    (ha : 0 ≤ a) (hA : a ≤ C*Real.sqrt L) (hStep : L₁*h*L = ch)
    (hMargin : 2*(ch/c)+2*(c*C^2*ch) ≤ 1) :
    2*((h*Real.sqrt (η*L))^2/(c*η*h))+2*(c*η*h)*a^2 ≤ 1/L₁ := by
  apply (le_div_iff₀ h₁).2
  have hp := position_query_shift_eq hh hη hc h₁ hL hStep
  have ha' := anchor_query_shift_le hh.le hη.le hη₁ h₁.le hL hc.le hch ha hA hStep
  linarith only [hp,ha',hMargin,show
    (2*((h*Real.sqrt (η*L))^2/(c*η*h))+2*(c*η*h)*a^2)*L₁ =
      2*(L₁*((h*Real.sqrt (η*L))^2/(c*η*h)))+2*(L₁*(c*η*h)*a^2) by ring]

/-- The dyadic startup length is the first block, not the first paid node. -/
theorem elapsedTime_startup_eq {h : ℝ} {m J : ℕ} (hm : 0 < m) :
    elapsedTime h m J m = h*((1/2:ℝ)^J) := by
  have hn : normalizedTime m m = (m:ℝ) := by
    simpa [gridIndex,gridCoord] using normalizedTime_index_endpoint hm 0
  rw [elapsedTime,hn,timeUnit,div_pow,one_pow]
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  field_simp [hmR]

/-- With the paper's ratio `h/τ ≤ C/η` and dyadic startup tolerance
`2⁻ᴶ ≤ c_J η √η`, the true centered velocity is on the ε scale. -/
theorem startup_selected {h η L τ γ A C cJ a : ℝ} {m J : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hη : 0 < η) (_hL : 0 ≤ L)
    (hτ : 0 < τ) (hγ : 0 < γ) (_hA0 : 0 ≤ A) (ha : 0 ≤ a)
    (hC : 0 ≤ C) (_hcJ : 0 ≤ cJ) (hA : A ≤ a*Real.sqrt L)
    (hRatio : h/τ ≤ C/η) (hDyadic : (1/2:ℝ)^J ≤ cJ*η*Real.sqrt η) :
    (A/(γ*τ))*elapsedTime h m J m ≤ (a*C*cJ/γ)*Real.sqrt (η*L) := by
  rw [elapsedTime_startup_eq hm]
  calc
    _ = (A/γ)*(h/τ)*((1/2:ℝ)^J) := by ring
    _ ≤ ((a*Real.sqrt L)/γ)*(C/η)*(cJ*η*Real.sqrt η) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul hη.le]
      field_simp [hη.ne',hγ.ne']

/-- Choosing the numerical step after the tilt and node tolerance makes
the localization threshold at most one reserved fraction of the
velocity error budget on every candidate level. -/
theorem localization_selected {h η L L₁ c ch u F f R κ δ : ℝ}
    (hh : 0 ≤ h) (hη : 0 ≤ η) (hL : 1 ≤ L) (h₁ : 0 ≤ L₁) (hc : 0 ≤ c)
    (hu : 0 < u) (hκ : 0 ≤ κ) (_hf : 0 ≤ f) (hF : F ≤ f*L)
    (hStep : L₁*h*L = ch)
    (hScale : κ*(32*(1+1/u)*(3*f+1)*Real.sqrt (c*ch)) ≤ δ) :
    κ*(32*(1+1/u)*Real.sqrt (c*η*h*L₁)*(3*F+Real.exp (-u*R^2/8))) ≤
      δ*Real.sqrt (η*L) := by
  have hL0 : 0 ≤ L := by linarith
  have hExp : Real.exp (-u*R^2/8) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.le) (sq_nonneg R)) (by norm_num))
  have hSum : 3*F+Real.exp (-u*R^2/8) ≤ (3*f+1)*L := by
    linarith only [hExp,hL,hF, show (3*f+1)*L=3*(f*L)+L by ring]
  have hPref : 0 ≤ κ*(32*(1+1/u)*Real.sqrt (c*η*h*L₁)) := by positivity
  calc
    _ ≤ (κ*(32*(1+1/u)*Real.sqrt (c*η*h*L₁)))*((3*f+1)*L) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hSum hPref
    _ = (κ*(32*(1+1/u)*(3*f+1)*Real.sqrt (c*ch)))*Real.sqrt (η*L) := by
      calc
        _ = (κ*(32*(1+1/u)*(3*f+1)))*(Real.sqrt (c*η*h*L₁)*L) := by ring
        _ = _ := by rw [localization_scale_eq hh hη hL0 h₁ hc hStep]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale (Real.sqrt_nonneg _)

/-- The physical mesh startup uses the coarse bound before a new query.
It is enough to reserve a small position error budget for this block. -/
theorem prefix_position_budget_selected {h ε A cacheBudget locCut σ fit : ℝ} {m J : ℕ}
    (hm : 0 < m) (hh : 0 ≤ h) (hε : 0 ≤ ε)
    (hStart : (1/2:ℝ)^J*(A+cacheBudget) ≤ ε/256)
    (hCache : cacheBudget ≤ ε/256) (hLoc : locCut ≤ ε/256)
    (hσ : σ ≤ ε/256) (hFit : fit ≤ ε/256) :
    42*(elapsedTime h m J m*(A+cacheBudget)+
      h*(locCut+σ+cacheBudget+fit+cacheBudget)) ≤ h*ε := by
  rw [elapsedTime_startup_eq hm,mul_assoc]
  have hSum : locCut+σ+cacheBudget+fit+cacheBudget ≤ 5*ε/256 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_left hStart hh,mul_le_mul_of_nonneg_left hSum hh,
    mul_nonneg hh hε]

/-- The paper's deterministic steps furnish the entire radial tube
and the high-probability likelihood cutoff with two fixed radii. -/
theorem tube_and_radial_selected {h η L L₁ D ch a k kt r₀ r c p₀ u : ℝ}
    (hh : 0 < h) (hη : 0 < η) (_hη₁ : η ≤ 1)
    (hL : 1 ≤ L) (hLev : L ≤ 2*D) (h₁ : 1 ≤ L₁) (hD : 1 ≤ D)
    (_ha : 0 ≤ a) (hk : 0 ≤ k) (hr₀ : 0 ≤ r₀) (_hr : 0 ≤ r)
    (hc : 0 ≤ c) (hp₀ : 0 ≤ p₀) (hu : 0 < u)
    (hStep : L₁*h*L = ch) (hDim : L₁*η*h*D ≤ ch) (hOne : ch ≤ 1)
    (hTubeConst : forwardMomentsConst u*(k+2*a^2) ≤ kt)
    (hR₀Const : kt ≤ r₀^2)
    (hTimeConst : ch ≤ forwardMomentsTauStar u)
    (hSpatialConst : r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp u)))
    (hQuadConst : ch^2 ≤ forwardMomentsExp u)
    (hTiltConst : c*p₀*r^2*ch ≤ 1/4)
    (hGaussConst : c*kt*ch ≤ forwardMomentsExp u) :
    let ε := Real.sqrt (η*L)
    let A := a*Real.sqrt L
    let Ktube := kt*D
    h ≤ forwardMomentsTauStar u ∧
      forwardMomentsConst u*(k*D+(h*A)^2) ≤ Ktube ∧
      Ktube ≤ (r₀*Real.sqrt D)^2 ∧
      (h*ε)*(r₀*Real.sqrt D) ≤ min (Real.log 2) (eulerTiltCommonRadius (forwardMomentsExp u)) ∧
      (h*ε)^2/(forwardMomentsExp u) ≤ 1 ∧
      c*η*h*(p₀*L₁)*(r*Real.sqrt D)^2 ≤ 1/4 ∧
      c*η*h*(Ktube/(forwardMomentsExp u)) ≤ 1 := by
  dsimp only
  have hL0 : 0 ≤ L := by linarith
  have h₁' : 0 < L₁ := by linarith
  have hD' : 0 ≤ D := by linarith
  have hCh0 : 0 ≤ ch := by rw [←hStep]; positivity
  have hhl : h*L ≤ ch := by
    calc
      _ ≤ L₁*(h*L) := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (mul_nonneg hh.le hL0)]
      _ = ch := by linarith only [hStep,show L₁*(h*L)=L₁*h*L by ring]
  have hhc : h ≤ ch := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hh.le]
  have hh₁ : h ≤ 1 := hhc.trans hOne
  have hTube : (h*(a*Real.sqrt L))^2 ≤ 2*a^2*D := by
    rw [mul_pow,mul_pow, Real.sq_sqrt hL0]
    calc
      _ ≤ 1*(a^2*L) := by
        exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh₁)])
          (by positivity)
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left hLev (sq_nonneg a)
        nlinarith only [H]
  have hTube' : forwardMomentsConst u*(k*D+(h*(a*Real.sqrt L))^2) ≤ kt*D := by
    calc
      _ ≤ forwardMomentsConst u*(k*D+2*a^2*D) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hTube)
          (forwardMomentsConst_pos u).le
      _ = (forwardMomentsConst u*(k+2*a^2))*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTubeConst hD'
  have hDsq : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr hD
  have hRad := tube_mul_sqrt_dim hh.le hη.le hL0 h₁' hD' hCh0 hStep hDim
  have hRad' : (h*Real.sqrt (η*L))*Real.sqrt D ≤ ch :=
    hRad.trans ((div_le_iff₀ h₁').mpr (by nlinarith [mul_nonneg hCh0 (sub_nonneg.mpr h₁)]))
  have hRadius : h*Real.sqrt (η*L) ≤ ch := by
    have H := mul_le_mul_of_nonneg_left hDsq (show 0 ≤ h*Real.sqrt (η*L) by positivity)
    rw [mul_one] at H
    exact H.trans hRad'
  have hPosExp := forwardMomentsExp_pos hu
  have hDim' : η*h*D ≤ ch := by
    have e : η*h*D ≤ L₁*(η*h*D) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ η*h*D by positivity)]
    exact e.trans (by linarith only [hDim,show L₁*(η*h*D)=L₁*η*h*D by ring])
  refine ⟨hhc.trans hTimeConst,hTube',?_,?_,?_,?_,?_⟩
  · rw [mul_pow,Real.sq_sqrt hD']
    exact mul_le_mul_of_nonneg_right hR₀Const hD'
  · calc
      _ = r₀*((h*Real.sqrt (η*L))*Real.sqrt D) := by ring
      _ ≤ r₀*ch := mul_le_mul_of_nonneg_left hRad' hr₀
      _ ≤ _ := hSpatialConst
  · apply (div_le_one hPosExp).2
    exact (pow_le_pow_left₀ (by positivity) hRadius 2).trans hQuadConst
  · rw [mul_pow,Real.sq_sqrt hD']
    calc
      _ = (c*p₀*r^2)*(L₁*η*h*D) := by ring
      _ ≤ (c*p₀*r^2)*ch := mul_le_mul_of_nonneg_left hDim (by positivity)
      _ ≤ _ := hTiltConst
  · have hKt : 0 ≤ kt := (mul_nonneg (forwardMomentsConst_pos u).le (by positivity)).trans hTubeConst
    rw [show c*η*h*(kt*D/forwardMomentsExp u) = (c*kt*(η*h*D))/forwardMomentsExp u by ring]
    exact (div_le_one hPosExp).2
      ((mul_le_mul_of_nonneg_left hDim' (by positivity : 0 ≤ c*kt)).trans hGaussConst)

/-- The paper's analytic time offset implies the startup ratio, without
a separate lower bound on h. -/
theorem startup_ratio_selected {h η L₁ D ch Cp C : ℝ}
    (hh : 0 < h) (hη : 0 < η) (hη₁ : η ≤ 1) (_h₁ : 0 < L₁)
    (_hD : 0 < D) (hCp : 0 < Cp) (hC : 1 ≤ C)
    (hDim : L₁*η*h*D ≤ ch) (hPara : Cp*ch ≤ C) :
    h / min h (1/((Cp*L₁)*D)) ≤ C/η := by
  rw [min_def]
  split_ifs with hm
  · rw [div_self hh.ne']
    exact (le_div_iff₀ hη).2 (by linarith)
  · rw [div_div_eq_mul_div,div_one]
    apply (le_div_iff₀ hη).2
    calc
      _ = Cp*(L₁*η*h*D) := by ring
      _ ≤ Cp*ch := mul_le_mul_of_nonneg_left hDim hCp.le
      _ ≤ C := hPara

/-- The inverse squared cache and shifted-node thresholds both scale
like `L₁*h/(η*ch)` when their real cutoff is a fixed fraction of ε. -/
theorem inverse_score_cut_selected {h η L L₁ ch q : ℝ}
    (hη : 0 < η) (hL : 0 < L) (h₁ : 0 < L₁) (hh : 0 < h)
    (hq : 0 < q) (hStep : L₁*h*L = ch) :
    ((q*Real.sqrt (η*L))^2)⁻¹ = (L₁*h)/(q^2*η*ch) := by
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hη.le hL.le),←hStep]
  field_simp [hη.ne',hL.ne',h₁.ne',hh.ne',hq.ne']

/-- Rescale the two fixed radial cutoffs without replacing the forward
Frobenius factor by a dimension-dependent radial bound. -/
theorem localization_radial_cutoffs {D u kt r₀ r C : ℝ}
    (hD : 1 ≤ D) (_hu : 0 < u) (_hkt : 0 ≤ kt) (_hr₀ : 0 ≤ r₀)
    (_hr : 0 ≤ r) (hC : C ≤ r)
    (hTail : kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2)
    (hCut : 8*((17+u)*kt)/(u/6) ≤ r^2) :
    kt*D+1+Real.log (4/u) ≤ u*(r₀*Real.sqrt D)^2/2 ∧
      8*((17+u)*(kt*D))/(u/6) ≤ (r*Real.sqrt D)^2 ∧ C*Real.sqrt D ≤ r*Real.sqrt D := by
  have hD₀ : 0 ≤ D := by linarith
  rw [mul_pow,mul_pow,Real.sq_sqrt hD₀]
  refine ⟨?_,?_,mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg D)⟩
  · have hx : 1+Real.log (4/u) ≤ max 0 (1+Real.log (4/u))*D :=
      (le_max_right _ _).trans (by
        have H := mul_le_mul_of_nonneg_left hD
          (show 0 ≤ max 0 (1+Real.log (4/u)) from le_max_left _ _)
        rwa [mul_one] at H)
    have H := mul_le_mul_of_nonneg_right hTail hD₀
    linarith only [hx,H,show
      (kt+max 0 (1+Real.log (4/u)))*D=kt*D+max 0 (1+Real.log (4/u))*D by ring,
      show (u*r₀^2/2)*D=u*(r₀^2*D)/2 by ring]
  · calc
      _ = (8*((17+u)*kt)/(u/6))*D := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCut hD₀

/-- Reserve fixed fractions of the velocity tolerance for the fit,
the actual cache, and the entire startup contribution to the position. -/
theorem selected_data_tolerances {h η L a f ch cj cr : ℝ} {m J r : ℕ}
    (hm : 0 < m) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hη : 0 < η) (hη₁ : η ≤ 1) (_hL : 1 ≤ L)
    (ha : 0 ≤ a) (_hf : 0 ≤ f) (_hch : 0 ≤ ch)
    (hcj : 0 ≤ cj) (_hcr : 0 ≤ cr)
    (hLh : h*L ≤ ch) (hShort : 63*f*ch ≤ 1/2)
    (hJ : (1/2:ℝ)^J ≤ cj*η*Real.sqrt η)
    (hr : (1/2:ℝ)^r ≤ cr*Real.sqrt η)
    (hCJ : cj*(a+1/256) ≤ 1/256) (hCR : a*cr ≤ 1/256) :
    let ε := Real.sqrt (η*L)
    let A := a*Real.sqrt L
    let F := f*L
    21*(3*F)*h ≤ 1/2 ∧
      Real.exp h*(ε/1024) ≤ ε/256 ∧
      A*(1/2:ℝ)^r ≤ ε/256 ∧
      42*(elapsedTime h m J m*(A+ε/256)+
        h*(ε/256+ε/256+ε/256+A*(1/2:ℝ)^r+ε/256)) ≤ h*ε := by
  dsimp only
  have hε : Real.sqrt (η*L) = Real.sqrt η*Real.sqrt L := Real.sqrt_mul hη.le L
  have hηs : Real.sqrt η ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hη₁
  have hAs : 0 ≤ a*Real.sqrt L := mul_nonneg ha (Real.sqrt_nonneg L)
  have hepsL : Real.sqrt (η*L) ≤ Real.sqrt L := by
    rw [hε]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hηs (Real.sqrt_nonneg L)
  have he := (Real.exp_le_exp.mpr hh₁).trans Real.exp_one_lt_three.le
  have hf := mul_le_mul_of_nonneg_left hLh (show 0 ≤ 63*f by positivity)
  have hCache : Real.exp h*(Real.sqrt (η*L)/1024) ≤ Real.sqrt (η*L)/256 := by
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ Real.sqrt (η*L)/1024 by positivity),
      Real.sqrt_nonneg (η*L)]
  have hFit : a*Real.sqrt L*(1/2:ℝ)^r ≤ Real.sqrt (η*L)/256 := by
    calc
      _ ≤ (a*Real.sqrt L)*(cr*Real.sqrt η) := mul_le_mul_of_nonneg_left hr hAs
      _ = (a*cr)*Real.sqrt (η*L) := by rw [hε]; ring
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hCR (Real.sqrt_nonneg (η*L))]
  have hs : (1/2:ℝ)^J*(a*Real.sqrt L+Real.sqrt (η*L)/256) ≤ Real.sqrt (η*L)/256 := by
    have hu : a*Real.sqrt L+Real.sqrt (η*L)/256 ≤ (a+1/256)*Real.sqrt L := by
      linarith only [hepsL,show (a+1/256)*Real.sqrt L=a*Real.sqrt L+Real.sqrt L/256 by ring]
    have hcη : cj*η ≤ cj := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hη₁ hcj
    calc
      _ ≤ (cj*η*Real.sqrt η)*((a+1/256)*Real.sqrt L) :=
        mul_le_mul hJ hu (by positivity) (by positivity)
      _ = ((cj*η)*(a+1/256))*Real.sqrt (η*L) := by rw [hε]; ring
      _ ≤ ((cj)*(a+1/256))*Real.sqrt (η*L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcη (by positivity))
          (Real.sqrt_nonneg _)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hCJ (Real.sqrt_nonneg (η*L))]
  refine ⟨?_,hCache,hFit,?_⟩
  · linarith only [hf,hShort,show (21:ℝ)*(3*(f*L))*h=63*f*(h*L) by ring]
  · exact prefix_position_budget_selected (J := J) hm hh.le (Real.sqrt_nonneg _)
      hs le_rfl le_rfl le_rfl hFit

end SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
