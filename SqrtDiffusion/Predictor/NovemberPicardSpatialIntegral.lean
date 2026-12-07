import SqrtDiffusion.Predictor.NovemberRealStartFrobenius
import SqrtDiffusion.Predictor.NovemberPicardRecurrence
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiate the real-start Picard segment and integrate the
Hilbert–Schmidt cap without losing a dimension. -/
noncomputable section
open MeasureTheory Filter Set SqrtDiffusion.Posterior
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι
local notation "D" => E →L[ℝ] CF

def startColumnsCLM : D →L[ℝ] PiLp 2 (fun _ : ι => CF) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => CF)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j => ContinuousLinearMap.apply ℝ CF (EuclideanSpace.basisFun ι ℝ j))

theorem startColumnsCLM_apply (J : D) : startColumnsCLM J = startColumns J := rfl

/-- Frobenius, rather than an operator-norm conversion, commutes with the
pointwise derivative integral via the continuous linear column map. -/
theorem startFrobenius_intervalIntegral_le (J : ℝ → D) {B : ℝ}
    (hJ : IntervalIntegrable J volume 0 1)
    (hB : ∀ r ∈ Icc (0:ℝ) 1, startFrobenius (J r) ≤ B) :
    startFrobenius (∫ r in (0:ℝ)..1, J r) ≤ B := by
  unfold startFrobenius
  rw [← startColumnsCLM_apply,← ContinuousLinearMap.intervalIntegral_comp_comm _ hJ]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun r => startColumnsCLM (J r)) (C := B) (fun r hr => by
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
      rw [startColumnsCLM_apply]
      exact hB r ⟨hr.1.le,hr.2⟩)
  simpa using h

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- A local simultaneous differentiability/dominance hypothesis on the
actual vector integrand gives the genuine derivative of a Picard step.
All bounds used in the conclusion are at the original start. -/
theorem hasFDerivAt_centeredPicardStep_realStart (s : ℝ) (t : ℂ) (z : E)
    (P : E → ℂ → CF) (J : E → ℝ → D) (U : Set E) (hU : U ∈ 𝓝 z)
    (hM : ∀ x ∈ U, ContinuousOn (centeredPicardIntegrand prior s x (P x) t) (Icc 0 1))
    (hJ : ContinuousOn (J z) (Icc 0 1))
    {K : ℝ} (hDom : ∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1, ‖J x r‖ ≤ K)
    (hDiff : ∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1,
      HasFDerivAt (fun y => centeredPicardIntegrand prior s y (P y) t r) (J x r) x) :
    HasFDerivAt (fun x => centeredPicardStep prior s x (P x) t)
      (t • ∫ r in (0:ℝ)..1, J z r) z ∧
    ∀ B, (∀ r ∈ Icc (0:ℝ) 1, startFrobenius (J z r) ≤ B) →
      startFrobenius (fderiv ℝ (fun x => centeredPicardStep prior s x (P x) t) z) ≤ ‖t‖*B := by
  let g (x : E) := centeredPicardIntegrand prior s x (P x) t
  let R := volume.restrict (Ioc (0:ℝ) 1)
  have hI (x : E) (hx : x ∈ U) : IntervalIntegrable (g x) volume 0 1 :=
    (hM x hx).mono (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]) |>.intervalIntegrable
  have hJ' : IntervalIntegrable (J z) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hJ
  have hMeas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (g x) R :=
    Filter.mem_of_superset hU fun x hx => (hI x hx).1.aestronglyMeasurable
  have hdom : ∀ᵐ r ∂R, ∀ x ∈ U, ‖J x r‖ ≤ K := by
    rw [show R = volume.restrict (Ioc (0:ℝ) 1) from rfl, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun r hr x hx => hDom x hx r ⟨hr.1.le,hr.2⟩)
  have hdiff : ∀ᵐ r ∂R, ∀ x ∈ U, HasFDerivAt (fun y => g y r) (J x r) x := by
    rw [show R = volume.restrict (Ioc (0:ℝ) 1) from rfl, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun r hr x hx => hDiff x hx r ⟨hr.1.le,hr.2⟩)
  have hK : Integrable (fun _ : ℝ => K) R := integrable_const _
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := g) (F' := J) hU hMeas (hI z (mem_of_mem_nhds hU)).1 hJ'.1.aestronglyMeasurable hdom hK hdiff
  have hEq (x : E) : (∫ r in (0:ℝ)..1, g x r) = ∫ r, g x r ∂R :=
    intervalIntegral.integral_of_le (by norm_num)
  have hEq' : (∫ r in (0:ℝ)..1, J z r) = ∫ r, J z r ∂R :=
    intervalIntegral.integral_of_le (by norm_num)
  have hd' : HasFDerivAt (fun x => centeredPicardStep prior s x (P x) t)
      (t • ∫ r in (0:ℝ)..1, J z r) z := by
    change HasFDerivAt (fun x => t • ∫ r in (0:ℝ)..1, g x r)
      (t • ∫ r in (0:ℝ)..1, J z r) z
    simp only [hEq,hEq']
    exact hd.const_smul t
  refine ⟨hd',fun B hB => ?_⟩
  rw [hd'.fderiv,startFrobenius_smul]
  exact mul_le_mul_of_nonneg_left (startFrobenius_intervalIntegral_le (J z) hJ' hB) (norm_nonneg _)


/-- Data for legitimate differentiation under a finite Picard segment.
The uniform local operator majorant is used only for dominated convergence,
not in the dimension-free quantitative estimate. -/
def PicardSpatialDominated (s : ℝ) (t : ℂ) (z : E) (P : E → ℂ → CF) : Prop :=
  ∃ (J : E → ℝ → D) (U : Set E) (K : ℝ),
    U ∈ 𝓝 z ∧
    (∀ x ∈ U, ContinuousOn (centeredPicardIntegrand prior s x (P x) t) (Icc 0 1)) ∧
    ContinuousOn (J z) (Icc 0 1) ∧
    (∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1, ‖J x r‖ ≤ K) ∧
    (∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1,
      HasFDerivAt (fun y => centeredPicardIntegrand prior s y (P y) t r) (J x r) x)

/-- Joint continuity on the compact integration interval supplies the
uniform local operator majorant needed only to justify differentiation. -/
theorem PicardSpatialDominated_of_continuous_derivative (s : ℝ) (t : ℂ) (z : E)
    (P : E → ℂ → CF) (J : E → ℝ → D) (U : Set E) (hU : U ∈ 𝓝 z)
    (hM : ∀ x ∈ U, ContinuousOn (centeredPicardIntegrand prior s x (P x) t) (Icc 0 1))
    (hJ : ContinuousOn (fun q : E × ℝ => J q.1 q.2) (U ×ˢ Icc 0 1))
    (hD : ∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1,
      HasFDerivAt (fun y => centeredPicardIntegrand prior s y (P y) t r) (J x r) x) :
    PicardSpatialDominated prior s t z P := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  let V := Metric.closedBall z (ε/2)
  have hV : V ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hVn : V ∈ 𝓝 z := Metric.closedBall_mem_nhds z (by positivity)
  have hK : IsCompact (V ×ˢ Icc (0:ℝ) 1) :=
    (isCompact_closedBall z (ε/2)).prod isCompact_Icc
  have hJ' : ContinuousOn (fun q : E × ℝ => ‖J q.1 q.2‖) (V ×ˢ Icc 0 1) :=
    hJ.norm.mono (Set.prod_mono hV le_rfl)
  obtain ⟨K,hK'⟩ := hK.bddAbove_image hJ'
  have hJz : ContinuousOn (J z) (Icc 0 1) := by
    have hJ0 := hJ.comp ((continuous_const.prodMk continuous_id).continuousOn :
      ContinuousOn (fun r : ℝ => (z,r)) (Icc 0 1))
      (fun r hr => ⟨mem_of_mem_nhds hU,hr⟩)
    exact hJ0
  refine ⟨J,V,K,hVn,fun x hx => hM x (hV hx),hJz,?_,fun x hx => hD x (hV hx)⟩
  intro x hx r hr
  exact hK' ⟨(x,r),⟨hx,hr⟩,rfl⟩

/-- Integrating the actual start derivative preserves the weighted
dimension-free scaling through all finite Picard rounds. -/
theorem centeredPicardIterate_spatial_derivative_le (s : ℝ) (z : E)
    (hp : MemLp id 2 prior) {H B F₀ e α : ℝ} (hB : 0 ≤ B)
    (hF₀ : 0 ≤ F₀) (he : 0 ≤ e) (hα : 0 ≤ α)
    (hCov : Real.sqrt (SqrtDiffusion.Posterior.frobeniusSq
      (SqrtDiffusion.Posterior.channelCovarianceMatrix prior s z)) ≤ F₀)
    (T : Set ℂ) (N : ℕ)
    (hRad : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hT : ∀ t ∈ T, ‖t‖ ≤ H ∧ 0 < ((Complex.exp t)^2).re ∧
      ‖Complex.exp t‖ ≤ e ∧ ‖Complex.exp t-1‖ ≤ α)
    (hCaps : ∀ j < N, ∀ t ∈ T, let Δ := centeredPicardIterate prior s z j t
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
      SqrtDiffusion.Posterior.complexFrobeniusNorm
        (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B)
    (hLoc : ∀ j < N, ∀ t ∈ T,
      PicardSpatialDominated prior s t z (fun x => centeredPicardIterate prior s x j))
    (hSmall : B*H ≤ 1/2) :
    let C := B*(1+α*F₀)+e*F₀
    ∀ j ≤ N, ∀ t ∈ T,
      DifferentiableAt ℝ (fun x => centeredPicardIterate prior s x j t) z ∧
      startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x j t) z) ≤ 2*C*‖t‖ := by
  dsimp only
  let C := B*(1+α*F₀)+e*F₀
  have hC : 0 ≤ C := by unfold C; positivity
  intro j
  induction j with
  | zero =>
    intro _ t _
    change DifferentiableAt ℝ (fun _ : E => (0:CF)) z ∧
      startFrobenius (fderiv ℝ (fun _ : E => (0:CF)) z) ≤ 2*C*‖t‖
    refine ⟨differentiableAt_const _,?_⟩
    rw [fderiv_const_apply]
    have hzero : startFrobenius (0:D) = 0 := by
      change ‖startColumns (0:D)‖ = 0
      rw [show startColumns (0:D) = 0 from rfl,norm_zero]
    rw [hzero]
    positivity
  | succ j ih =>
    intro hj t ht
    have hj' : j < N := by omega
    obtain ⟨J,U,K,hU,hM,hJ,hDom,hDiff⟩ := hLoc j hj' t ht
    let P := fun x => centeredPicardIterate prior s x j
    have hh := hasFDerivAt_centeredPicardStep_realStart prior s t z P J U hU hM hJ hDom hDiff
    change DifferentiableAt ℝ (fun x => centeredPicardStep prior s x (P x) t) z ∧
      startFrobenius (fderiv ℝ (fun x => centeredPicardStep prior s x (P x) t) z) ≤ 2*C*‖t‖
    refine ⟨hh.1.differentiableAt,?_⟩
    apply (hh.2 (2*C) ?_).trans_eq
    · ring
    intro r hr
    let v := (r:ℂ)*t
    have hv : v ∈ T := hRad t ht r hr
    obtain ⟨hVH,hVd,hVe,hVα⟩ := hT v hv
    obtain ⟨hP,hPbd⟩ := ih (by omega) v hv
    obtain ⟨hZ,hBv⟩ := hCaps j hj' v hv
    have hDerivative := startFrobenius_fderiv_centeredVelocity_realStart_le prior s v z
      hp hP.hasFDerivAt hVd hZ
    have hD0 := (hDiff z (mem_of_mem_nhds hU) r hr).fderiv
    change fderiv ℝ (fun x => centeredVelocity prior s x (v,P x v)) z = J z r at hD0
    rw [hD0] at hDerivative
    refine hDerivative.trans ?_
    have hSF : 0 ≤ Real.sqrt (SqrtDiffusion.Posterior.frobeniusSq
      (SqrtDiffusion.Posterior.channelCovarianceMatrix prior s z)) := Real.sqrt_nonneg _
    have hX : B*‖v‖ ≤ 1/2 := (mul_le_mul_of_nonneg_left hVH hB).trans hSmall
    calc
      _ ≤ B*(1+2*C*‖v‖+α*F₀)+e*F₀ := by
        apply add_le_add
        · apply mul_le_mul hBv
          · exact add_le_add (add_le_add le_rfl hPbd)
              (mul_le_mul hVα hCov hSF hα)
          · exact add_nonneg (add_nonneg zero_le_one (startFrobenius_nonneg _))
              (mul_nonneg (norm_nonneg _) hSF)
          · exact hB
        · exact mul_le_mul hVe hCov hSF he
      _ ≤ 2*C := by
        have hh' := mul_le_mul_of_nonneg_right hX (show 0 ≤ 2*C by positivity)
        dsimp only [C] at hh' ⊢
        nlinarith only [hh']

end SqrtDiffusion.Predictor.NovemberCausal
