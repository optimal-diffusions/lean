import SqrtDiffusion.CurrentUpper.PredictorPhysicalCalibration
import SqrtDiffusion.CurrentUpper.ParameterMargins

/-! The full-ball tube and stability scalar gates follow from literal
admissibility and the previously chosen late physical calibration. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper

/-- All scalar gates for the source near-flow corollary, including the
whole radius h sqrt(eta L_h), follow from admissibility. -/
theorem admissible_tube_margins {amp σ cSigma D η h : ℝ}
    (hamp : 0<amp) (hσ : 0<σ) (hσc : σ≤cSigma)
    (hcal : cSigma≤predictorPhysicalReserve amp) (hD : 1≤D) (hη : 0≤η)
    (hh : 0<h) (hhi : h≤σ/max (Real.sqrt D) (η*D)) :
    let lev := 4*σ/h
    let C1 := regularTubeConstant (sourceRegularityCoefficient amp)
    h≤eulerNeighborhoodTime ∧ h^2*lev≤1 ∧ 1≤lev ∧
      (h*Real.sqrt (η*lev))*Real.sqrt (regularTubeBudget*D)≤regularTubeRadius ∧
      23*C1*h*lev≤1/2 := by
  intro lev C1
  have hCreg := (sourceRegularityCoefficient_bounds hamp).1
  have hC1 : 1≤C1 :=
    (by nlinarith only [hCreg] : 1≤16*sourceRegularityCoefficient amp).trans (le_max_right _ _)
  have hroot : 1≤Real.sqrt D := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD
  have hD0 : 0<D := zero_lt_one.trans_le hD
  have hmax : 0<max (Real.sqrt D) (η*D) :=
    (Real.sqrt_pos.2 hD0).trans_le (le_max_left _ _)
  have hprod := (le_div_iff₀ hmax).1 hhi
  have hhsqrt : h*Real.sqrt D≤σ :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hh.le).trans hprod
  have hhηD : h*(η*D)≤σ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le).trans hprod
  have hhσ : h≤σ := (le_mul_of_one_le_right hh.le hroot).trans hhsqrt
  have htime : σ≤eulerNeighborhoodTime := hσc.trans (hcal.trans (min_le_left _ _))
  have hcoeff : σ≤1/(184*C1) := hσc.trans (hcal.trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hcoeff' : σ*(184*C1)≤1 := (le_div_iff₀ (by positivity : 0<184*C1)).1 hcoeff
  have hhalf : σ≤1/2 := by nlinarith only [hcoeff',mul_le_mul_of_nonneg_left hC1 hσ.le]
  have hlev : 1≤lev := by
    apply (le_div_iff₀ hh).2
    nlinarith only [hhσ,hσ]
  have hhl : h*lev=4*σ := by dsimp only [lev]; field_simp
  have hsize : h^2*lev≤1 := by
    have hs := mul_self_le_mul_self hσ.le hhalf
    have ht := mul_le_mul_of_nonneg_left hhσ hσ.le
    calc
      h^2*lev=h*(h*lev) := by ring
      _=h*(4*σ) := by rw [hhl]
      _≤4*(σ*σ) := by nlinarith only [ht]
      _≤1 := by nlinarith only [hs]
  have hradius : (h*Real.sqrt (η*lev))*Real.sqrt (regularTubeBudget*D)≤regularTubeRadius := by
    have hK : 0≤regularTubeBudget := zero_le_one.trans regularTube_constants_pos.1
    have hlev0 : 0≤lev := zero_le_one.trans hlev
    have hsqr : ((h*Real.sqrt (η*lev))*Real.sqrt (regularTubeBudget*D))^2≤
        (2*σ*Real.sqrt regularTubeBudget)^2 := by
      rw [mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg hη hlev0),
        Real.sq_sqrt (mul_nonneg hK hD0.le),mul_pow,mul_pow,Real.sq_sqrt hK]
      have ht := mul_le_mul_of_nonneg_left hhηD (show 0≤4*σ*regularTubeBudget by positivity)
      have he : h^2*(η*lev)*(regularTubeBudget*D)=
          (h*lev)*regularTubeBudget*(h*(η*D)) := by ring
      rw [he,hhl]
      nlinarith only [ht]
    have hsq : (h*Real.sqrt (η*lev))*Real.sqrt (regularTubeBudget*D)≤
        2*σ*Real.sqrt regularTubeBudget :=
      (sq_le_sq₀ (by positivity) (by positivity)).1 hsqr
    have hsigma : σ≤regularTubeRadius/(2*Real.sqrt regularTubeBudget) := hσc.trans
      (hcal.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hb := (le_div_iff₀ (mul_pos (by norm_num)
      (Real.sqrt_pos.2 (zero_lt_one.trans_le regularTube_constants_pos.1)))).1 hsigma
    exact hsq.trans (by nlinarith only [hb])
  refine ⟨hhσ.trans htime,hsize,hlev,hradius,?_⟩
  rw [show 23*C1*h*lev=23*C1*(h*lev) by ring,hhl]
  nlinarith only [hcoeff']

end SqrtDiffusion.CurrentUpper
