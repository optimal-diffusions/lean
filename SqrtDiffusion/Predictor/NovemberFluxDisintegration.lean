import SqrtDiffusion.Predictor.NovemberFluxRemainder
import SqrtDiffusion.Predictor.NovemberFiniteTransportHolder

/-! Joint Borel functions for the signed transport and disintegration of
the unnormalized, pre-test start law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Posterior
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def fluxJointLaw (s : ℝ) : Measure (E × E) :=
  (prior.prod (stdGaussian E)).map (fun q => (q.1,Real.exp s • q.1+q.2))

omit [DecidableEq ι] in
private theorem fluxJointLaw_eq_swap (s : ℝ) :
    fluxJointLaw prior s = ((Channel.outputLaw prior s).compProd (Channel.posterior prior s)).map Prod.swap := by
  rw [Channel.posterior_disintegration,Channel.jointLaw_eq_map,
    Measure.map_map measurable_swap (by fun_prop)]
  rfl

omit [DecidableEq ι] in
/-- Disintegration on the exact restricted start set (its mass is never
normalized). Function arguments are in (prior latent, observation) order. -/
theorem lintegral_fluxJointLaw_restrict_start (s : ℝ) (R : Set E) (hR : MeasurableSet R)
    (F : E × E → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q in Prod.snd ⁻¹' R, F q ∂fluxJointLaw prior s) =
      ∫⁻ z in R, ∫⁻ x, F (x,z) ∂Channel.posterior prior s z ∂Channel.outputLaw prior s := by
  let B : Set (E × E) := Prod.snd ⁻¹' R
  have hB : MeasurableSet B := measurable_snd hR
  rw [← lintegral_indicator hB,fluxJointLaw_eq_swap,
    lintegral_map (hF.indicator hB) measurable_swap]
  have hF' : Measurable (fun q : E × E => B.indicator F q.swap) :=
    (hF.indicator hB).comp measurable_swap
  rw [Measure.lintegral_compProd (μ := Channel.outputLaw prior s)
    (κ := Channel.posterior prior s) hF']
  rw [← lintegral_indicator hR]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ R
  · have h : ∀ x : E, B.indicator F (z,x).swap = F (x,z) := by
      intro x
      have hmem : (x,z) ∈ B := hz
      exact indicator_of_mem hmem _
    simp only [indicator_of_mem hz,h]
  · have h : ∀ x : E, B.indicator F (z,x).swap = 0 := by
      intro x
      have hmem : (x,z) ∉ B := hz
      exact indicator_of_notMem hmem _
    simp only [indicator_of_notMem hz,h,lintegral_zero]

omit [DecidableEq ι] in
theorem measurable_signedPicardDisplacement (s : ℝ) (t : ℂ) (σ : ℝ) (n : ℕ) :
    Measurable (signedPicardDisplacement prior s t σ n) :=
  (picardSignedPart (ι := ι) σ).continuous.measurable.comp
    ((measurable_const (a := Complex.exp t)).smul
      ((measurable_centeredPicardIterate prior s n).comp
        (measurable_id.prodMk (measurable_const (a := t)))))

private theorem measurable_realJacTrace {X : Type*} [MeasurableSpace X]
    (J : X → E →L[ℝ] E) (hJ : Measurable J) :
    Measurable (fun q => (realStartJacobianMatrix (J q)).trace) := by
  simp only [Matrix.trace,Matrix.diag,realStartJacobianMatrix_apply]
  apply Finset.measurable_sum
  intro i _
  let f := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (ContinuousLinearMap.apply ℝ E (EuclideanSpace.basisFun ι ℝ i))
  exact f.continuous.measurable.comp hJ

theorem measurable_signedPicardDivergence (s : ℝ) (t : ℂ) (σ : ℝ) (n : ℕ) :
    Measurable (signedPicardDivergence prior s t σ n) :=
  measurable_realJacTrace _ (measurable_fderiv ℝ _)

omit [DecidableEq ι] in
private theorem measurable_fluxJacobian (s : ℝ) (t : ℂ) (σ β scale : ℝ) (n : ℕ) :
    Measurable (fluxJacobian prior s t σ β scale n) := measurable_fderiv ℝ _

private theorem measurable_fluxJacobianTrace (s : ℝ) (t : ℂ) (σ β scale : ℝ) (n : ℕ) :
    Measurable (fluxJacobianIncrementTrace prior s t σ β scale n) :=
  measurable_realJacTrace _ ((measurable_fluxJacobian prior s t σ β scale n).sub_const _)

omit [DecidableEq ι] in
private theorem measurable_productFluctuation (s : ℝ) :
    Measurable (fun q : E × E => Channel.posteriorFluctuation prior s q.2 q.1) := by
  have hM := (SqrtDiffusion.Oracle.measurable_posteriorMean prior).comp
    ((measurable_const (a := s)).prodMk (measurable_snd : Measurable (Prod.snd : E × E → E)))
  unfold Channel.posteriorFluctuation
  exact ((measurable_const (a := Real.exp s)).smul measurable_fst).sub hM

theorem measurable_signedPicardFlux_joint (s : ℝ) (t : ℂ) (σ β : ℝ) (n : ℕ) :
    Measurable (fun q : E × E => signedPicardFlux prior s t σ β n q.2 q.1) := by
  have hv := measurable_productFluctuation prior s
  have hc := (measurable_channelCovarianceTrace prior s).comp
    (measurable_snd : Measurable (Prod.snd : E × E → E))
  have hd := (measurable_signedPicardDisplacement prior s t σ n).comp
    (measurable_snd : Measurable (Prod.snd : E × E → E))
  have hD := (measurable_signedPicardDivergence prior s t σ n).comp
    (measurable_snd : Measurable (Prod.snd : E × E → E))
  unfold signedPicardFlux
  dsimp only
  fun_prop

theorem measurable_fluxTransportRemainder_joint (s : ℝ) (t : ℂ) (σ β scale : ℝ) (n : ℕ) :
    Measurable (fun q : E × E => fluxTransportRemainder prior s t σ β scale n q.2 q.1) := by
  have hv := measurable_productFluctuation prior s
  have hc := (measurable_channelCovarianceTrace prior s).comp
    (measurable_snd : Measurable (Prod.snd : E × E → E))
  have hd := (measurable_signedPicardDisplacement prior s t σ n).comp
    (measurable_snd : Measurable (Prod.snd : E × E → E))
  have hJ := (ContinuousLinearMap.continuous_det.measurable.comp
    (measurable_fluxJacobian prior s t σ β scale n)).comp
    (measurable_snd : Measurable (Prod.snd : E × E → E))
  have hTrace := (measurable_fluxJacobianTrace prior s t σ β scale n).comp
    (measurable_snd : Measurable (Prod.snd : E × E → E))
  unfold fluxTransportRemainder fluxCorrection fluxDirection
  fun_prop


/-- The signed flux at half the exact transport exponent is integrable
with a dimension-free budget, under the actual derivative, injectivity
and conditional remainder estimates. -/
theorem lintegral_signedFlux_half_le (s : ℝ) (t : ℂ) (σ β scale : ℝ)
    (n : ℕ) (R : Set E) (hR : MeasurableSet R)
    (hp : MemLp id 2 prior) (hσ : |σ| ≤ 1) (hscale : scale ≠ 0)
    (hInj : ∀ x, InjOn (signedPicardObservationMap prior s t σ
      (scale*fluxLinearCoeff σ t) (-scale*β) n x) R)
    (hD : ∀ z ∈ R, ∃ D : E →L[ℝ] EuclideanSpace ℂ ι,
      HasFDerivAt (fun x => centeredPicardIterate prior s x n t) D z ∧
      |scale*fluxLinearCoeff σ t| * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) +
        |-scale*β| * 2*‖Complex.exp t‖*startFrobenius D ≤ 1/5)
    (C : ℝ≥0∞)
    (hRem : ∀ z ∈ R, (∫⁻ x, ENNReal.ofReal (Real.exp
        (fluxTransportRemainder prior s t σ β scale n z x)) ∂Channel.posterior prior s z) ≤ C) :
    (∫⁻ z in R, ∫⁻ x, ENNReal.ofReal (Real.exp
      ((scale/2)*signedPicardFlux prior s t σ β n z x))
      ∂Channel.posterior prior s z ∂Channel.outputLaw prior s) ≤ C^(1/2:ℝ) := by
  let T := signedPicardObservationMap prior s t σ (scale*fluxLinearCoeff σ t) (-scale*β) n
  let J := fluxJacobian prior s t σ β scale n
  let den (q : E × E) := transportGaussianDensity (q.2-Real.exp s • q.1)
  let A (q : E × E) := ENNReal.ofReal |(J q.2).det| *
    ENNReal.ofReal (transportGaussianDensity (T q.1 q.2)) / ENNReal.ofReal (den q)
  let V (q : E × E) := fluxTransportRemainder prior s t σ β scale n q.2 q.1
  let S (q : E × E) := (scale/2)*signedPicardFlux prior s t σ β n q.2 q.1
  have hT : Measurable (fun q : E × E => T q.1 q.2) :=
    measurable_signedPicardObservationMap prior s t σ (scale*fluxLinearCoeff σ t) (-scale*β) n
  have hGauss : Measurable (transportGaussianDensity : E → ℝ) := by
    unfold transportGaussianDensity
    fun_prop
  have hDen : Measurable den := by unfold den transportGaussianDensity; fun_prop
  have hJ : Measurable (fun q : E × E => (J q.2).det) :=
    (ContinuousLinearMap.continuous_det.measurable.comp
      (measurable_fluxJacobian prior s t σ β scale n)).comp measurable_snd
  have hAbs : Measurable (fun q : E × E => |(J q.2).det|) := by
    have hh := hJ.norm
    simpa only [Real.norm_eq_abs] using hh
  have hA : Measurable A := by
    unfold A
    exact (hAbs.ennreal_ofReal.mul (hGauss.comp hT).ennreal_ofReal).div hDen.ennreal_ofReal
  have hV : Measurable V := measurable_fluxTransportRemainder_joint prior s t σ β scale n
  have hS : Measurable S := (measurable_signedPicardFlux_joint prior s t σ β n).const_mul _
  have hArea : (∫⁻ q in Prod.snd ⁻¹' R, A q ∂fluxJointLaw prior s) ≤ 1 := by
    apply signedPicard_joint_area_le_one prior s t σ (scale*fluxLinearCoeff σ t) (-scale*β) n R hR _ hInj
    intro z hz
    obtain ⟨D,hP,_⟩ := hD z hz
    exact (hasFDerivAt_signedPicardStartMap prior s t σ (scale*fluxLinearCoeff σ t) (-scale*β) n z hp hP).differentiableAt
  have hBudget : (∫⁻ q in Prod.snd ⁻¹' R, ENNReal.ofReal (Real.exp (V q)) ∂fluxJointLaw prior s) ≤ C := by
    rw [lintegral_fluxJointLaw_restrict_start prior s R hR
      (fun q => ENNReal.ofReal (Real.exp (V q)))
      (Real.continuous_exp.measurable.comp hV).ennreal_ofReal]
    calc
      _ ≤ ∫⁻ _ in R, C ∂Channel.outputLaw prior s := setLIntegral_mono measurable_const hRem
      _ ≤ _ := by
        simp only [lintegral_const,Measure.restrict_apply_univ]
        have hm : (Channel.outputLaw prior s) R ≤ 1 :=
          (measure_mono (subset_univ _)).trans_eq (measure_univ)
        calc
          _ ≤ C*1 := by gcongr
          _ = _ := mul_one _
  have hExact (q : E × E) (hq : q ∈ Prod.snd ⁻¹' R) :
      ENNReal.ofReal (Real.exp (2*S q)) = A q*ENNReal.ofReal (Real.exp (V q)) := by
    obtain ⟨D,hP,hDcap⟩ := hD q.2 hq
    have hPos := (abs_logDet_signedPicardJacobian_le prior s t σ (scale*fluxLinearCoeff σ t)
      (-scale*β) n q.2 hp hσ hP hDcap).1
    have he := exp_flux_eq_transport prior s t σ β scale n q.2 q.1 hp hscale hP hPos
    have hscale' : 2*S q = scale*signedPicardFlux prior s t σ β n q.2 q.1 := by unfold S; ring
    rw [hscale',he]
    change ENNReal.ofReal ((transportGaussianDensity (T q.1 q.2)/den q)*|(J q.2).det| * 
      Real.exp (V q)) = _
    rw [ENNReal.ofReal_mul (mul_nonneg (div_nonneg (transportGaussianDensity_pos _).le
      (transportGaussianDensity_pos _).le) (abs_nonneg _)),
      ENNReal.ofReal_mul (div_nonneg (transportGaussianDensity_pos _).le (transportGaussianDensity_pos _).le),
      ENNReal.ofReal_div_of_pos (transportGaussianDensity_pos _)]
    unfold A
    congr 1
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ac_rfl
  calc
    _ = (∫⁻ q in Prod.snd ⁻¹' R, ENNReal.ofReal (Real.exp (S q)) ∂fluxJointLaw prior s) :=
      (lintegral_fluxJointLaw_restrict_start prior s R hR (fun q => ENNReal.ofReal (Real.exp (S q)))
        (Real.continuous_exp.measurable.comp hS).ennreal_ofReal).symm
    _ ≤ _ := lintegral_exp_half_transport_le_on (fluxJointLaw prior s) (Prod.snd ⁻¹' R)
      A S V C (measurable_snd hR) hA hV hExact hArea hBudget

end SqrtDiffusion.Predictor.NovemberCausal
