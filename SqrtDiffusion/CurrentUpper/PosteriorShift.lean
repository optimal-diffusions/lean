import SqrtDiffusion.Posterior.GaussianUnboundedAnchoredPrecision
import SqrtDiffusion.Posterior.GaussianLinearMoments
import SqrtDiffusion.Posterior.NovemberGaussianCovarianceReplica

/-! The standalone arbitrary-law Gaussian posterior-shift lemma. Radius,
precision and covariance-radius gates are derived from the source exponential
moment and anchor bounds, with constants depending only on c,C. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory SqrtDiffusion.Posterior
open scoped ENNReal RealInnerProductSpace
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]

def posteriorShiftRadiusCoefficient (c C : ℝ) :=
  1+C^2+16*(max 1 C+1)*(1+1/c)

def posteriorShiftPrecisionConstant (c C : ℝ) :=
  min (c/16) (1/(128*posteriorShiftRadiusCoefficient c C))

def posteriorShiftErrorConstant (c C : ℝ) :=
  33*Real.exp (weightedSecondMomentGrowthConstant c)*Real.sqrt (posteriorShiftRadiusCoefficient c C)

theorem posteriorShiftRadiusCoefficient_pos {c C : ℝ} (hc : 0 < c) :
    0 < posteriorShiftRadiusCoefficient c C := by
  have hM : 0 < max 1 C+1 := by have h := le_max_left (1:ℝ) C; linarith
  unfold posteriorShiftRadiusCoefficient
  positivity

theorem posteriorShiftPrecisionConstant_pos {c C : ℝ} (hc : 0 < c) :
    0 < posteriorShiftPrecisionConstant c C :=
  lt_min (by positivity) (by have h := posteriorShiftRadiusCoefficient_pos (C:=C) hc; positivity)

theorem posteriorShiftErrorConstant_pos {c C : ℝ} (hc : 0 < c) :
    0 < posteriorShiftErrorConstant c C := by
  unfold posteriorShiftErrorConstant
  have h := Real.sqrt_pos.2 (posteriorShiftRadiusCoefficient_pos (C:=C) hc)
  positivity

/-- All auxiliary radius and precision gates follow from the source
hypotheses; no cutoff event is assumed or imposed on the tilted mean. -/
theorem posterior_shift_radius_margins (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {c C D a p : ℝ} (hc : 0 < c) (_hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hbudget : (∫ ω, Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp (C*D))
    (hsmall : a ≤ posteriorShiftPrecisionConstant c C/(p*D))
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ C*Real.sqrt D) :
    let K := max 1 C*D
    let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
    let R := Real.sqrt (posteriorShiftRadiusCoefficient c C*D)
    1 ≤ K ∧ 1 ≤ L ∧ L ≤ R^2 ∧ 1 ≤ R ∧ K+1 ≤ R^2 ∧ 8*K/c ≤ R^2 ∧
      a*p*R^2 ≤ 1/64 ∧ ‖β‖ ≤ R ∧ a*p*D ≤ 1 ∧ 2*a*p ≤ c/2 := by
  let M := max 1 C
  let A := posteriorShiftRadiusCoefficient c C
  let R := Real.sqrt (A*D)
  have hM : 1 ≤ M := le_max_left _ _
  have hCM : C ≤ M := le_max_right _ _
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hp0 : 0 < p := by linarith
  have hA0 : 0 < A := posteriorShiftRadiusCoefficient_pos hc
  have hs : R^2 = A*D := Real.sq_sqrt (by positivity)
  have hA : 1 ≤ A ∧ C^2 ≤ A ∧ 2*M ≤ A ∧ 8*M/c ≤ A := by
    have hterm : 0 ≤ 16*(M+1)*(1+1/c) := by positivity
    have hterm' : 16*M ≤ 16*(M+1)*(1+1/c) := by
      have h₁ : M ≤ M+1 := by linarith
      have h₂ : 1 ≤ 1+1/c := by have hh := one_div_pos.2 hc; linarith
      have hh := mul_le_mul h₁ h₂ (by norm_num : (0:ℝ)≤1) (by linarith : 0≤M+1)
      nlinarith only [hh]
    have hterm'' : 8*M/c ≤ 16*(M+1)*(1+1/c) := by
      have hh : M/c ≤ (M+1)*(1+1/c) := by
        calc
          M/c = M*(1/c) := by ring
          _ ≤ (M+1)*(1/c) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (M+1)*(1+1/c) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have hh0 : 0 ≤ M/c := by positivity
      rw [show 8*M/c = 8*(M/c) by ring]
      nlinarith only [hh,hh0]
    dsimp [A,posteriorShiftRadiusCoefficient,M] at *
    exact ⟨by nlinarith only [hterm,sq_nonneg C],by linarith only [hterm],
      by nlinarith only [hterm',sq_nonneg C,hM],by nlinarith only [hterm'',sq_nonneg C]⟩
  have hbudget' : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp (M*D) :=
    hbudget.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hCM hD0.le))
  have hmoment := frobenius_secondMoment_unbounded_le_exponential_budget U hU hc hexp hbudget'
  have hLR : max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U))) ≤ R^2 := by
    apply max_le
    · rw [hs]; exact one_le_mul_of_one_le_of_one_le hA.1 hD
    · refine (hmoment.1.trans hmoment.2).trans ?_
      rw [hs]
      have hh := mul_le_mul_of_nonneg_right hA.2.2.2 hD0.le
      have hM0 : 0 ≤ M*D/c := by positivity
      have heq : (8*M/c)*D = 8*(M*D/c) := by ring
      rw [heq] at hh
      linarith
  have hR : 1 ≤ R := by
    have hh : (1:ℝ)^2 ≤ R^2 := by rw [hs]; simpa using one_le_mul_of_one_le_of_one_le hA.1 hD
    nlinarith only [hh,Real.sqrt_nonneg (A*D)]
  have hprec : a*p*D ≤ 1/(128*A) := by
    have hh := (le_div_iff₀ (by positivity : 0<p*D)).1 hsmall
    convert hh.trans (min_le_right _ _) using 1
    ring
  have hapR : a*p*R^2 ≤ 1/64 := by
    have hh := mul_le_mul_of_nonneg_right hprec hA0.le
    have heq : 1/(128*A)*A = 1/128 := by field_simp
    rw [heq] at hh
    rw [hs]
    nlinarith only [hh]
  have hβR : ‖β‖ ≤ R := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) hβ 2
    rw [mul_pow,Real.sq_sqrt hD0.le] at hh
    have hAC := mul_le_mul_of_nonneg_right hA.2.1 hD0.le
    nlinarith only [hh,hAC,hs,Real.sqrt_nonneg (A*D),norm_nonneg β]
  refine ⟨one_le_mul_of_one_le_of_one_le hM hD,le_max_left _ _,hLR,hR,?_,?_,hapR,hβR,?_,?_⟩
  · rw [hs]
    have hh := mul_le_mul_of_nonneg_right hA.2.2.1 hD0.le
    have hMD : 1 ≤ M*D := one_le_mul_of_one_le_of_one_le hM hD
    nlinarith only [hh,hMD]
  · rw [hs]
    convert mul_le_mul_of_nonneg_right hA.2.2.2 hD0.le using 1
    ring
  · have hden : 1/(128*A) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [hA.1])
    exact hprec.trans hden
  · have hh := (le_div_iff₀ (by positivity : 0<p*D)).1 hsmall
    have hh' := hh.trans (min_le_left _ _)
    have hprod : a*p ≤ a*p*D := le_mul_of_one_le_right (by positivity) hD
    linarith

/-- Exact nonlinear posterior-mean remainder, with the source precision
`a <= c'(c,C)/(pD)` and scale `a p sqrt(D) L`. Includes the zero-precision
boundary and gives genuine Lp membership. -/
theorem posterior_shift_linear_remainder (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {c C D a p : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hbudget : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp (C*D))
    (hcenter : ∫ ω,U ω ∂μ = 0)
    (hsmall : a ≤ posteriorShiftPrecisionConstant c C/(p*D))
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ C*Real.sqrt D) :
    let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
    let err := fun g => gaussianTiltMean μ a (Real.sqrt a) β U g-
      Real.sqrt a • gaussianMatrixLinearMap (secondMomentMatrix (μ:=μ) U) g
    MemLp err (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm err (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal (posteriorShiftErrorConstant c C*a*p*Real.sqrt D*L) := by
  let M := max 1 C
  let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
  let R := Real.sqrt (posteriorShiftRadiusCoefficient c C*D)
  obtain ⟨hK,hL,hLR,hR,hKR,hκR,hap,hβR,_,_⟩ :=
    posterior_shift_radius_margins U hU hc hC hD ha hp hexp hbudget hsmall β hβ
  by_cases ha0 : a=0
  · subst a
    have heq : (fun g : EuclideanSpace ℝ ι => gaussianTiltMean μ 0 (Real.sqrt 0) β U g-
        Real.sqrt 0 • gaussianMatrixLinearMap (secondMomentMatrix (μ:=μ) U) g) = fun _ => 0 := by
      funext g
      simp [gaussianTiltMean,gaussianTiltPartition,gaussianWeightedNumerator,gaussianExponential,hcenter]
    rw [heq]
    constructor
    · exact memLp_const 0
    · simp
  have hb := hbudget.trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by linarith : (0:ℝ)≤D)))
  have hκ4 : 4*(max 1 C*D)/c ≤ R^2 :=
    (div_le_div_of_nonneg_right (by nlinarith only [hK] : 4*(max 1 C*D) ≤ 8*(max 1 C*D)) hc.le).trans hκR
  have he := gaussianTiltMean_unbounded_linear_precision_no_tail a p (lt_of_le_of_ne ha (Ne.symm ha0))
    hp β U hU hc hK hL hLR hR hKR hκ4 hap hβR hexp hb
    (le_max_right _ _) hcenter
  refine ⟨he.1,he.2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have hRsplit : R = Real.sqrt (posteriorShiftRadiusCoefficient c C)*Real.sqrt D :=
    Real.sqrt_mul (posteriorShiftRadiusCoefficient_pos (C:=C) hc).le D
  dsimp [posteriorShiftErrorConstant]
  change 33*Real.exp (weightedSecondMomentGrowthConstant c)*a*p*R*L ≤ _
  rw [hRsplit]
  apply le_of_eq
  ring

set_option maxHeartbeats 1600000 in
/-- The actual tilted mean has the source Frobenius scale sqrt(a p) L,
with genuine Lp membership and no truncation or Gaussian exceptional event. -/
theorem posterior_shift_mean (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    {c C D a p : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hD : 1 ≤ D) (ha : 0 ≤ a) (hp : 2 ≤ p)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hbudget : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) ≤ Real.exp (C*D))
    (hcenter : ∫ ω,U ω ∂μ = 0)
    (hsmall : a ≤ posteriorShiftPrecisionConstant c C/(p*D))
    (β : EuclideanSpace ℝ ι) (hβ : ‖β‖ ≤ C*Real.sqrt D) :
    let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
    MemLp (gaussianTiltMean μ a (Real.sqrt a) β U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ∧
      eLpNorm (gaussianTiltMean μ a (Real.sqrt a) β U) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) ≤
        ENNReal.ofReal ((posteriorShiftErrorConstant c C+1)*Real.sqrt (a*p)*L) := by
  let L := max 1 (Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U)))
  let B : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := gaussianMatrixLinearMap (secondMomentMatrix (μ:=μ) U)
  let err := fun g => gaussianTiltMean μ a (Real.sqrt a) β U g-Real.sqrt a • B g
  have herr := posterior_shift_linear_remainder U hU hc hC hD ha hp hexp hbudget hcenter hsmall β hβ
  have hB := gaussianMatrixLinearMap_memLp_bound p hp (secondMomentMatrix (μ:=μ) U)
  have hlinear : MemLp (fun g => Real.sqrt a • B g) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    exact hB.1.const_smul' (Real.sqrt a)
  have heq : gaussianTiltMean μ a (Real.sqrt a) β U = err+(fun g => Real.sqrt a • B g) := by
    funext g
    simp only [Pi.add_apply,err,sub_add_cancel]
  have hL0 : 0 ≤ L := (by norm_num : (0:ℝ)≤1).trans (le_max_left _ _)
  have hp0 : 0 ≤ p := by linarith
  have hscale : a*p*Real.sqrt D ≤ Real.sqrt (a*p) := by
    have hD0 : 0 ≤ D := by linarith
    have hsmall' := (posterior_shift_radius_margins U hU hc hC hD ha hp hexp hbudget hsmall β hβ).2.2.2.2.2.2.2.2.1
    have hs : (a*p*Real.sqrt D)^2 = (a*p)^2*D := by rw [mul_pow,Real.sq_sqrt hD0]
    have hmul := mul_le_mul_of_nonneg_left hsmall' (mul_nonneg ha hp0)
    nlinarith only [hs,hmul,Real.sq_sqrt (mul_nonneg ha hp0),Real.sqrt_nonneg (a*p),
      show (0:ℝ)≤a*p*Real.sqrt D by positivity]
  have hlinearBound : eLpNorm (fun g => Real.sqrt a • B g) (ENNReal.ofReal p)
      (stdGaussian (EuclideanSpace ℝ ι)) ≤ ENNReal.ofReal (Real.sqrt (a*p)*L) := by
    change eLpNorm (Real.sqrt a • B) (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) ≤ _
    rw [eLpNorm_const_smul,Real.enorm_eq_ofReal_abs,abs_of_nonneg (Real.sqrt_nonneg a)]
    refine (mul_le_mul' le_rfl hB.2).trans ?_
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg a)]
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.sqrt a*(Real.sqrt (p-1)*Real.sqrt (frobeniusSq (secondMomentMatrix (μ:=μ) U))) ≤
          Real.sqrt a*(Real.sqrt p*L) := by
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg a)
        exact mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (le_max_right _ _)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (a*p)*L := by rw [Real.sqrt_mul ha p]; ring
  rw [heq]
  refine ⟨herr.1.add hlinear,?_⟩
  calc
    _ ≤ eLpNorm err (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι))+
        eLpNorm (fun g => Real.sqrt a • B g) (ENNReal.ofReal p)
          (stdGaussian (EuclideanSpace ℝ ι)) :=
      eLpNorm_add_le (by simpa using ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ)≤p))
    _ ≤ ENNReal.ofReal (posteriorShiftErrorConstant c C*a*p*Real.sqrt D*L)+
        ENNReal.ofReal (Real.sqrt (a*p)*L) := add_le_add herr.2 hlinearBound
    _ ≤ _ := by
      have hE0 := (posteriorShiftErrorConstant_pos (C:=C) hc).le
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hscale (posteriorShiftErrorConstant_pos (C:=C) hc).le) hL0
      nlinarith only [hh]

end SqrtDiffusion.CurrentUpper
