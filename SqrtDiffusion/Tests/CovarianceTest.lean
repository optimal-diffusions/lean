import SqrtDiffusion.Tests.CovarianceProbeRMS
import SqrtDiffusion.Tests.CovarianceIdealEvent
import SqrtDiffusion.Tests.RootMeanSquareGeometry

/-! # Actual approximate covariance statistic outside a proved Gaussian event

The score-error prescription is conditional at the same actual queries. The
Gaussian bad-event probability is derived from posterior conditioning and the
actual moment-only matrix-square concentration, before any test decision.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def covarianceEstimateStatistic (field : ℝ → E → E) (u a : ℝ) (x anchor : E) (J : ℕ)
    (gs : Fin J → E × E) : ℝ :=
  rootMeanSquare J (fun i gs => pairedCovarianceProbe field u a x anchor (gs i)) gs

def covarianceIdealRMS (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) (x : E) (J : ℕ)
    (gs : Fin J → E × E) : ℝ :=
  rootMeanSquare J (fun i gs => Posterior.gaussianMatrixLinearMap
    (Posterior.channelCovarianceMatrix prior u x) (covarianceProbeDirection (gs i))) gs

def covarianceIdealBad (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) (x : E) (J : ℕ) :
    Set (Fin J → E × E) :=
  {gs | gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J
      (fun i => covarianceProbeDirection (gs i)) < Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) / 2 ∨
    2 * Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) <
      gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J
        (fun i => covarianceProbeDirection (gs i))}

def covarianceGaussianBad (prior : Measure E) [IsProbabilityMeasure prior]
    (u a p c C₀ rate D B : ℝ) (x anchor : E) (J : ℕ) : Set (Fin J → E × E) :=
  {gs | 2 * (Real.sqrt 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x) <
    covarianceProbeErrorRMS prior u a x anchor J gs} ∪ covarianceIdealBad prior u x J

def covarianceTestTheta (a p c C₀ rate D B : ℝ) : ℝ :=
  144 * Real.sqrt 2 * Real.sqrt a * p * Posterior.conditioningCoarseComparisonRadius c C₀ rate D p B

def covarianceTestAdditiveError (p rate cCov L : ℝ) : ℝ :=
  2 * Real.sqrt 2 * Real.exp (-rate * p) + Real.sqrt 2 * cCov * L

/-- Score errors here are errors of the two returned estimates at the same actual queries. -/
def covarianceReturnedErrorBounds (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a cCov L : ℝ) (x anchor : E) (J : ℕ) (gs : Fin J → E × E) : Prop :=
  ∀ i, ‖covarianceProbeEstimate field u a x anchor (gs i).1 -
    covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (gs i).1‖ ≤ cCov * Real.sqrt a * L ∧
    ‖covarianceProbeEstimate field u a x anchor (gs i).2 -
    covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor (gs i).2‖ ≤ cCov * Real.sqrt a * L

omit [DecidableEq ι] in
/-- Actual paired perturbation preserves the returned-error normalization. -/
theorem pairedCovarianceProbe_perturbation_le (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a cCov L : ℝ) (ha : 0 < a) (_hC : 0 ≤ cCov) (_hL : 0 ≤ L)
    (x anchor : E) (g : E × E)
    (hp : ‖covarianceProbeEstimate field u a x anchor g.1 -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g.1‖ ≤ cCov * Real.sqrt a * L)
    (hm : ‖covarianceProbeEstimate field u a x anchor g.2 -
      covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g.2‖ ≤ cCov * Real.sqrt a * L) :
    ‖pairedCovarianceProbe field u a x anchor g - exactPairedCovarianceProbe prior u a x anchor g‖ ≤
      Real.sqrt 2 * cCov * L := by
  have heq : pairedCovarianceProbe field u a x anchor g - exactPairedCovarianceProbe prior u a x anchor g =
      (Real.sqrt (2 * a))⁻¹ •
        ((covarianceProbeEstimate field u a x anchor g.1 - covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g.1) -
        (covarianceProbeEstimate field u a x anchor g.2 - covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g.2)) := by
    unfold exactPairedCovarianceProbe pairedCovarianceProbe
    module
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (2 * a))⁻¹)]
  apply ((mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add hp hm) (by positivity))).trans_eq
  have hcoef : (Real.sqrt (2 * a))⁻¹ * (2 * Real.sqrt a) = Real.sqrt 2 := by
    rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)) a]
    have h2 := Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))
    field_simp
    nlinarith
  calc
    _ = ((Real.sqrt (2 * a))⁻¹ * (2 * Real.sqrt a)) * cCov * L := by ring
    _ = _ := by rw [hcoef]

/-- The actual independent Gaussian difference array controls the ideal moment-only event. -/
theorem covarianceIdealBad_measure_le (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x : E) (J : ℕ) (hJ : 0 < J) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ)) (covarianceIdealBad prior u x J) ≤
      ENNReal.ofReal (2 * Real.exp (-(J : ℝ) / 16)) := by
  let A : Matrix ι ι ℝ := Posterior.channelCovarianceMatrix prior u x
  have h := gaussian_probe_moment_half_double A (channelCovarianceMatrix_posSemidef prior u x) J hJ
  have hm := measurePreserving_covarianceProbeDirections (ι := ι) J
  have hmeas : MeasurableSet {g : Fin J → E |
      gaussianProbeMomentSq A J g < Posterior.frobeniusSq (ι := ι) A / 2 ∨
      2 * Posterior.frobeniusSq (ι := ι) A < gaussianProbeMomentSq A J g} := by
    have hf : Measurable (gaussianProbeMomentSq A J) := by unfold gaussianProbeMomentSq; fun_prop
    exact (measurableSet_lt hf measurable_const).union (measurableSet_lt measurable_const hf)
  rw [← hm.map_eq, Measure.map_apply hm.measurable hmeas] at h
  exact h

omit [DecidableEq ι] in
/-- The half/double squared interval gives the exact square-root source interval. -/
theorem covarianceIdealRMS_bounds (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (x : E) (J : ℕ) (gs : Fin J → E × E) (hgood : gs ∉ covarianceIdealBad prior u x J) :
    Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) / Real.sqrt 2 ≤
      covarianceIdealRMS prior u x J gs ∧
    covarianceIdealRMS prior u x J gs ≤ Real.sqrt 2 *
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) := by
  let F := Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x))
  let M := covarianceIdealRMS prior u x J gs
  have hF : 0 ≤ F := Real.sqrt_nonneg _
  have hM : 0 ≤ M := Real.sqrt_nonneg _
  have hF₂ : F ^ 2 = Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) :=
    Real.sq_sqrt (by unfold Posterior.frobeniusSq; positivity)
  have hM₂ : M ^ 2 = gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J
      (fun i => covarianceProbeDirection (gs i)) := Real.sq_sqrt (by positivity)
  have hlow : Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) / 2 ≤
      gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J (fun i => covarianceProbeDirection (gs i)) := by
    exact le_of_not_gt (fun hh => hgood (Or.inl hh))
  have hupp : gaussianProbeMomentSq (Posterior.channelCovarianceMatrix prior u x) J
      (fun i => covarianceProbeDirection (gs i)) ≤ 2 * Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x) := by
    exact le_of_not_gt (fun hh => hgood (Or.inr hh))
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := by positivity
  change F / Real.sqrt 2 ≤ M ∧ M ≤ Real.sqrt 2 * F
  constructor
  · apply (div_le_iff₀ hspos).mpr
    apply (sq_le_sq₀ hF (mul_nonneg hM hspos.le)).mp
    rw [mul_pow, hs]
    nlinarith
  · apply (sq_le_sq₀ hM (mul_nonneg hspos.le hF)).mp
    rw [mul_pow, hs]
    nlinarith

/-- Derived Gaussian bad-event mass, before any current decision or score-error restriction. -/
theorem covarianceGaussianBad_measure_le
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ)) (covarianceGaussianBad prior u a p c C₀ rate D B x anchor J) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) := by
  have hR := covarianceProbeErrorRMS_coarse_relative_tail prior u a p c K C₀ rate D x anchor
    ha hp hc hrate hD hK1 hKD hexp hK hprec B hB hfloor hanchor J hJ 2 (by norm_num)
  have hI := covarianceIdealBad_measure_le prior u x J hJ
  unfold covarianceGaussianBad
  apply ((measure_union_le _ _).trans (add_le_add hR hI)).trans_eq
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

omit [DecidableEq ι] in
private theorem rms_difference_comm {T : Type*} (J : ℕ)
    (f g : Fin J → T → E) (ω : T) :
    rootMeanSquare J (fun i ω => f i ω - g i ω) ω =
      rootMeanSquare J (fun i ω => g i ω - f i ω) ω := by
  unfold rootMeanSquare
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_sub_rev]

omit [DecidableEq ι] in
/-- Outside the proved Gaussian event, same-query returned errors imply the source sandwich. -/
theorem covarianceEstimateStatistic_sandwich (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a p c C₀ rate D B cCov L : ℝ) (ha : 0 < a)
    (hC : 0 ≤ cCov) (hL : 0 ≤ L) (x anchor : E) (J : ℕ) (hJ : 0 < J)
    (gs : Fin J → E × E) (hgood : gs ∉ covarianceGaussianBad prior u a p c C₀ rate D B x anchor J)
    (hreturn : covarianceReturnedErrorBounds prior field u a cCov L x anchor J gs) :
    (1 / Real.sqrt 2 - covarianceTestTheta a p c C₀ rate D B) *
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) -
        covarianceTestAdditiveError p rate cCov L ≤ covarianceEstimateStatistic field u a x anchor J gs ∧
    covarianceEstimateStatistic field u a x anchor J gs ≤
      (Real.sqrt 2 + covarianceTestTheta a p c C₀ rate D B) *
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) +
          covarianceTestAdditiveError p rate cCov L := by
  let f := fun (i : Fin J) (g : Fin J → E × E) => pairedCovarianceProbe field u a x anchor (g i)
  let e := fun (i : Fin J) (g : Fin J → E × E) => exactPairedCovarianceProbe prior u a x anchor (g i)
  let ideal := fun (i : Fin J) (g : Fin J → E × E) =>
    Posterior.gaussianMatrixLinearMap (Posterior.channelCovarianceMatrix prior u x) (covarianceProbeDirection (g i))
  let F := Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x))
  let R := covarianceProbeErrorRMS prior u a x anchor J gs
  let S := covarianceEstimateStatistic field u a x anchor J gs
  let I := covarianceIdealRMS prior u x J gs
  have hSI := rootMeanSquare_le_add_difference J f e gs
  have hIS := rootMeanSquare_le_add_difference J e f gs
  have hEI := rootMeanSquare_le_add_difference J e ideal gs
  have hIE := rootMeanSquare_le_add_difference J ideal e gs
  rw [rms_difference_comm J e f gs] at hIS
  rw [rms_difference_comm J ideal e gs] at hIE
  have hpert : rootMeanSquare J (fun i g => f i g - e i g) gs ≤ Real.sqrt 2 * cCov * L := by
    apply rootMeanSquare_le_of_node_bounds J hJ _ gs _ (by positivity)
    intro i
    exact pairedCovarianceProbe_perturbation_le prior field u a cCov L ha hC hL x anchor (gs i)
      (hreturn i).1 (hreturn i).2
  have hR : R ≤ 2 * (Real.sqrt 2 * covarianceProbeCoarseBudget prior u a p c C₀ rate D B x) := by
    exact le_of_not_gt (fun hh => hgood (Or.inl hh))
  have hIG : gs ∉ covarianceIdealBad prior u x J := fun hh => hgood (Or.inr hh)
  obtain ⟨hIlow, hIupp⟩ := covarianceIdealRMS_bounds prior u x J gs hIG
  have hRbound : R ≤ covarianceTestTheta a p c C₀ rate D B * F +
      2 * Real.sqrt 2 * Real.exp (-rate * p) := by
    apply hR.trans_eq
    unfold covarianceProbeCoarseBudget covarianceTestTheta
    dsimp [F]
    ring
  change (1 / Real.sqrt 2 - covarianceTestTheta a p c C₀ rate D B) * F -
    covarianceTestAdditiveError p rate cCov L ≤ S ∧
    S ≤ (Real.sqrt 2 + covarianceTestTheta a p c C₀ rate D B) * F + covarianceTestAdditiveError p rate cCov L
  change S ≤ rootMeanSquare J e gs + _ at hSI
  change rootMeanSquare J e gs ≤ S + _ at hIS
  change rootMeanSquare J e gs ≤ I + R at hEI
  change I ≤ rootMeanSquare J e gs + R at hIE
  change F / Real.sqrt 2 ≤ I at hIlow
  change I ≤ Real.sqrt 2 * F at hIupp
  unfold covarianceTestAdditiveError
  constructor
  · have hh : F / Real.sqrt 2 - covarianceTestTheta a p c C₀ rate D B * F -
        (2 * Real.sqrt 2 * Real.exp (-rate * p) + Real.sqrt 2 * cCov * L) ≤ S := by
      linarith
    convert hh using 1
    ring
  · nlinarith

private theorem covariance_sandwich_decisions (S F θ errorBudget L κ : ℝ) (hF : 0 ≤ F) (hL : 0 ≤ L)
    (hκ : 0 < κ) (hθ : θ ≤ 1 / 8) (hE : errorBudget ≤ κ * L / 4)
    (hlo : (1 / Real.sqrt 2 - θ) * F - errorBudget ≤ S) (hup : S ≤ (Real.sqrt 2 + θ) * F + errorBudget) :
    (S ≤ κ * L → F ≤ 3 * κ * L) ∧ (F ≤ κ * L / 4 → S ≤ κ * L) := by
  have hspos : 0 < Real.sqrt 2 := by positivity
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsupper : Real.sqrt 2 ≤ 3 / 2 := by nlinarith
  have hinv : 5 / 8 ≤ 1 / Real.sqrt 2 := by
    apply (le_div_iff₀ hspos).mpr
    nlinarith
  have hloSlope : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 2 - θ := by linarith
  have hupSlope : Real.sqrt 2 + θ ≤ 2 := by linarith
  have hLoF := mul_le_mul_of_nonneg_right hloSlope hF
  have hUpF := mul_le_mul_of_nonneg_right hupSlope hF
  have hkL : 0 ≤ κ * L := mul_nonneg hκ.le hL
  constructor <;> intro hh <;> nlinarith

/-- Source covariance-test guarantee: the Gaussian event is proved, while same-query score prescriptions stay conditional. -/
theorem covarianceTest_gaussian_guarantee
    (prior : Measure E) [IsProbabilityMeasure prior]
  (u a p c K C₀ rate D : ℝ) (x anchor : E)
  (ha : 0 < a) (hp : 2 ≤ p) (hc : 0 < c) (hrate : 0 ≤ rate)
  (hD : 1 ≤ D) (hK1 : 1 ≤ K) (hKD : K ≤ C₀ * D)
  (hexp : Integrable (fun y => Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y)))
    (Channel.posterior prior u x))
  (hK : (∫ y, Real.exp (c * Posterior.eulerTiltStatistic
    (x - Channel.posteriorMean prior u x) (Channel.posteriorFluctuation prior u x y))
    ∂Channel.posterior prior u x) ≤ Real.exp K)
  (hprec : a * p ^ 2 * D ≤ Posterior.conditioningPrecisionThreshold c
    (Posterior.conditioningRadiusCoefficient c C₀ rate)) (B : ℝ) (hB : 0 ≤ B)
    (hfloor : Real.exp (-B * p) ≤ a)
    (hanchor : ‖anchor - Channel.posteriorMean prior u x‖ ≤
      Real.sqrt (Posterior.conditioningCoarseRadiusSq (Posterior.conditioningRadiusCoefficient c C₀ rate) D p))
    (J : ℕ) (hJ : 0 < J)
    (field : ℝ → E → E) (L cCov κ : ℝ) (hL : 1 ≤ L) (hCov : 0 ≤ cCov) (hκ : 0 < κ)
    (hθ : covarianceTestTheta a p c C₀ rate D B ≤ 1 / 8)
    (hE : covarianceTestAdditiveError p rate cCov L ≤ κ * L / 4) :
    (Measure.pi (fun _ : Fin J => (γ).prod γ)) (covarianceGaussianBad prior u a p c C₀ rate D B x anchor J) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-p) + 2 * Real.exp (-(J : ℝ) / 16)) ∧
    ∀ gs : Fin J → E × E, gs ∉ covarianceGaussianBad prior u a p c C₀ rate D B x anchor J →
      covarianceReturnedErrorBounds prior field u a cCov L x anchor J gs →
      (covarianceEstimateStatistic field u a x anchor J gs ≤ κ * L →
        Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ 3 * κ * L) ∧
      (Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior u x)) ≤ κ * L / 4 →
        covarianceEstimateStatistic field u a x anchor J gs ≤ κ * L) := by
  refine ⟨covarianceGaussianBad_measure_le prior u a p c K C₀ rate D x anchor ha hp hc hrate hD
    hK1 hKD hexp hK hprec B hB hfloor hanchor J hJ, ?_⟩
  intro gs hgood hreturn
  have hs := covarianceEstimateStatistic_sandwich prior field u a p c C₀ rate D B cCov L ha hCov
    (by linarith) x anchor J hJ gs hgood hreturn
  exact covariance_sandwich_decisions _ _ _ _ _ κ (Real.sqrt_nonneg _) (by linarith)
    hκ hθ hE hs.1 hs.2

omit [DecidableEq ι] in
/-- The raw field error at the actual later query is rescaled by `b⁻¹` in the returned estimate. -/
theorem covarianceProbeEstimate_score_error (prior : Measure E) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (u a : ℝ) (ha : 0 < a) (x anchor g : E) :
    ‖covarianceProbeEstimate field u a x anchor g - covarianceProbeEstimate (Channel.posteriorMean prior) u a x anchor g‖ =
      (Oracle.queryScale a)⁻¹ *
        ‖field (u + Real.log (Oracle.queryScale a)) (Oracle.estimateQuery a x anchor g) -
          Channel.posteriorMean prior (u + Real.log (Oracle.queryScale a)) (Oracle.estimateQuery a x anchor g)‖ := by
  unfold covarianceProbeEstimate
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Oracle.queryScale_pos ha))]

end SqrtDiffusion.Tests
