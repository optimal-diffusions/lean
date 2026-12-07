import SqrtDiffusion.Predictor.NovemberRealStartDerivative
import SqrtDiffusion.Predictor.NovemberPriorSpatial

/-! Hilbert–Schmidt algebra for the actual real-start derivative:
the identity term is composed before it is measured, so no sqrt(d)
loss appears. -/
noncomputable section
open MeasureTheory SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "F" => EuclideanSpace ℂ ι

def startColumns (A : E →L[ℝ] F) : PiLp 2 (fun _ : ι => F) :=
  WithLp.toLp 2 (fun j => A (EuclideanSpace.basisFun ι ℝ j))

def startFrobenius (A : E →L[ℝ] F) : ℝ := ‖startColumns A‖

theorem startFrobenius_sq (A : E →L[ℝ] F) :
    startFrobenius A ^ 2 = ∑ j, ‖A (EuclideanSpace.basisFun ι ℝ j)‖^2 := by
  rw [startFrobenius,PiLp.norm_sq_eq_of_L2]
  rfl

theorem startFrobenius_nonneg (A : E →L[ℝ] F) : 0 ≤ startFrobenius A := norm_nonneg _

theorem startFrobenius_add_le (A B : E →L[ℝ] F) :
    startFrobenius (A+B) ≤ startFrobenius A+startFrobenius B := by
  change ‖startColumns (A+B)‖ ≤ _
  rw [show startColumns (A+B) = startColumns A+startColumns B from rfl]
  exact norm_add_le _ _

theorem startFrobenius_sub_le (A B : E →L[ℝ] F) :
    startFrobenius (A-B) ≤ startFrobenius A+startFrobenius B := by
  change ‖startColumns (A-B)‖ ≤ _
  rw [show startColumns (A-B) = startColumns A-startColumns B from rfl]
  exact norm_sub_le _ _

theorem startFrobenius_smul (a : ℂ) (A : E →L[ℝ] F) :
    startFrobenius (a•A) = ‖a‖*startFrobenius A := by
  change ‖startColumns (a•A)‖ = _
  rw [show startColumns (a•A) = a•startColumns A from rfl, norm_smul]
  rfl

theorem startFrobenius_comp_le (B : F →L[ℝ] F) (A : E →L[ℝ] F) :
    startFrobenius (B.comp A) ≤ ‖B‖ * startFrobenius A := by
  apply (sq_le_sq₀ (startFrobenius_nonneg _) (by unfold startFrobenius; positivity)).mp
  rw [mul_pow,startFrobenius_sq,startFrobenius_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (A (EuclideanSpace.basisFun ι ℝ j))) 2

private theorem startComplexification_basis (j : ι) :
    startComplexification (EuclideanSpace.basisFun ι ℝ j) = EuclideanSpace.basisFun ι ℂ j := by
  classical
  apply PiLp.ext
  intro i
  by_cases hi : i = j <;>
    simp [startComplexification,realEuclideanComplexification,EuclideanSpace.basisFun_apply,hi]

theorem startFrobenius_comp_complexification (A : F →L[ℂ] F) :
    startFrobenius ((A.restrictScalars ℝ).comp startComplexification) =
      complexFrobeniusNorm (fun i j => A (EuclideanSpace.basisFun ι ℂ j) i) := by
  have he : startFrobenius ((A.restrictScalars ℝ).comp startComplexification)^2 =
      complexFrobeniusNorm (fun i j => A (EuclideanSpace.basisFun ι ℂ j) i)^2 := by
    rw [startFrobenius_sq,complexFrobeniusNorm,Real.sq_sqrt (by
      unfold complexFrobeniusSq; positivity)]
    change (∑ j, ‖A (startComplexification (EuclideanSpace.basisFun ι ℝ j))‖^2) = _
    simp only [startComplexification_basis,EuclideanSpace.norm_sq_eq,complexFrobeniusSq]
    rw [Finset.sum_comm]
  exact le_antisymm
    ((sq_le_sq₀ (startFrobenius_nonneg _) (Real.sqrt_nonneg _)).mp he.le)
    ((sq_le_sq₀ (Real.sqrt_nonneg _) (startFrobenius_nonneg _)).mp he.ge)

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem startFrobenius_posteriorCovariance (s : ℝ) (z : E) :
    startFrobenius (startComplexification.comp (Channel.posteriorCovariance prior s z)) =
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) := by
  have h : startFrobenius (startComplexification.comp (Channel.posteriorCovariance prior s z))^2 =
      frobeniusSq (channelCovarianceMatrix prior s z) := by
    rw [startFrobenius_sq,frobeniusSq]
    apply Finset.sum_congr rfl
    intro j _
    change ‖realEuclideanComplexification (Channel.posteriorCovariance prior s z
      (EuclideanSpace.basisFun ι ℝ j))‖^2 = _
    rw [LinearIsometry.norm_map,EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    rw [channelCovarianceMatrix,real_inner_comm,EuclideanSpace.basisFun_inner]
  rw [← h, Real.sqrt_sq (startFrobenius_nonneg _)]

theorem centeredVelocity_displacementDerivative_matrix (s : ℝ) (t : ℂ) (z : E) (Δ : F)
    (ht : 0 < ((Complex.exp t)^2).re)
    (hz : channelComplexTiltPartition prior s z (t,Δ) ≠ 0) (i j : ι) :
    centeredVelocitySpatialMatrix prior s z (t,Δ) i j =
      fderiv ℂ (fun v => centeredVelocity prior s z (t,v)) Δ (EuclideanSpace.basisFun ι ℂ j) i := by
  let G := fun v => centeredVelocity prior s z (t,v)
  let d := EuclideanSpace.basisFun ι ℂ j
  have hcurve : HasDerivAt (fun w : ℂ => Δ+w•d) d 0 := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℂ)).smul_const d).const_add Δ)
  have hparam : DifferentiableAt ℂ (fun v : F => ((t,v) : EulerTiltParameter ι)) Δ := by fun_prop
  have hdiff : DifferentiableAt ℂ G Δ := (differentiableAt_centeredVelocity prior s z ht hz).comp Δ hparam
  have hD : HasFDerivAt G (fderiv ℂ G Δ) ((fun w : ℂ => Δ+w•d) 0) := by
    simpa only [zero_smul, add_zero] using hdiff.hasFDerivAt
  exact ((EuclideanSpace.proj (𝕜 := ℂ) i).hasFDerivAt.comp_hasDerivAt 0
    (hD.comp_hasDerivAt 0 hcurve)).deriv

set_option maxHeartbeats 1200000 in
/-- The actual real-start derivative bound is dimension free, including the
identity contribution of the physical evaluation point. -/
theorem startFrobenius_fderiv_centeredVelocity_realStart_le (s : ℝ) (t : ℂ) (z : E)
    (hp : MemLp id 2 prior) {P : E → F} {D : E →L[ℝ] F}
    (hP : HasFDerivAt P D z) (ht : 0 < ((Complex.exp t)^2).re)
    (hZ : channelComplexTiltPartition prior s z (t,P z) ≠ 0) :
    let B := complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,P z))
    let C := Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))
    startFrobenius (fderiv ℝ (fun x => centeredVelocity prior s x (t,P x)) z) ≤
      B*(1+startFrobenius D+‖Complex.exp t-1‖*C)+‖Complex.exp t‖*C := by
  dsimp only
  let A := fderiv ℂ (fun v => centeredVelocity prior s z (t,v)) (P z)
  let B := complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,P z))
  let C := startComplexification.comp (Channel.posteriorCovariance prior s z)
  let K := Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))
  let α := Complex.exp t-1
  let J := A.restrictScalars ℝ
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA : ‖J‖ ≤ B := by
    unfold J
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_fderiv_centeredVelocity_spatial_le prior s z (v := (t,P z)) ht hZ
  have hC : startFrobenius C = K := startFrobenius_posteriorCovariance prior s z
  have hI : startFrobenius (J.comp startComplexification) = B := by
    rw [show startFrobenius (J.comp startComplexification) =
      complexFrobeniusNorm (fun i j => A (EuclideanSpace.basisFun ι ℂ j) i) from
      startFrobenius_comp_complexification A]
    congr 1
    funext i j
    exact (centeredVelocity_displacementDerivative_matrix prior s t z (P z) ht hZ i j).symm
  rw [(hasFDerivAt_centeredVelocity_realStart prior s t z hp hP ht hZ).fderiv]
  change startFrobenius (J.comp (D+startComplexification+α•C)-Complex.exp t•C) ≤
    B*(1+startFrobenius D+‖α‖*K)+‖Complex.exp t‖*K
  have hsum : J.comp (D+startComplexification+α•C) =
      J.comp D+J.comp startComplexification+J.comp (α•C) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply,add_apply,map_add]
  rw [hsum]
  calc
    _ ≤ startFrobenius (J.comp D+J.comp startComplexification+J.comp (α•C))+
        startFrobenius (Complex.exp t•C) := startFrobenius_sub_le _ _
    _ ≤ (startFrobenius (J.comp D)+B+startFrobenius (J.comp (α•C)))+‖Complex.exp t‖*K := by
      rw [startFrobenius_smul,hC,←hI]
      exact add_le_add ((startFrobenius_add_le _ _).trans
        (add_le_add (startFrobenius_add_le _ _) le_rfl)) le_rfl
    _ ≤ (B*startFrobenius D+B+B*(‖α‖*K))+‖Complex.exp t‖*K := by
      have hD' := (startFrobenius_comp_le J D).trans
        (mul_le_mul_of_nonneg_right hA (startFrobenius_nonneg _))
      have hC' := (startFrobenius_comp_le J (α•C)).trans
        (mul_le_mul_of_nonneg_right hA (startFrobenius_nonneg _))
      rw [startFrobenius_smul,hC] at hC'
      exact add_le_add (add_le_add (add_le_add hD' le_rfl) hC') le_rfl
    _ = _ := by ring

end SqrtDiffusion.Predictor.NovemberCausal
