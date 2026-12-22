import SqrtDiffusion.November.CorrectedDriverFisherPrefix
import SqrtDiffusion.CurrentUpper.ReverseDiffusion
import SqrtDiffusion.Posterior.ChannelEulerCovariance

/-! Exact integrated-covariance tail in the source critical window, for
all positive dissipations through one. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Posterior
open scoped ENNReal
variable {ι : Type} [Fintype ι]

def occupationConstant : ℝ := 8*2560000000000

theorem occupation_threshold_comparison {T q ds : ℝ} (hT : 0<T) (hq : 2≤q)
    (hds : 0≤ds) (hcritical : q^3≤T*ds) :
    2560000000000*(Real.sqrt (T*(2*q+T)*ds)+T*Real.sqrt (2*q)+(2*q)^2)≤
      occupationConstant*(Real.sqrt (T*(q+T)*(ds+q))+q) := by
  let A := Real.sqrt (T*(q+T)*(ds+q))
  have hq0 : 0≤q := by linarith only [hq]
  have hA : 0≤A := Real.sqrt_nonneg _
  have hAsq : A^2=T*(q+T)*(ds+q) := Real.sq_sqrt (by positivity)
  have hbase : T*(q+T)*ds≤A^2 := by rw [hAsq]; gcongr; linarith only [hq0]
  have hTq : T^2*q≤A^2 := by
    rw [hAsq]
    calc
      T^2*q=T*(T*q) := by ring
      _≤T*((q+T)*(ds+q)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (by linarith only [hq0] : T≤q+T) (by linarith only [hds] : q≤ds+q) hq0 (by positivity)) hT.le
      _=T*(q+T)*(ds+q) := by ring
  have hqd : T*q*ds≤A^2 := by
    rw [hAsq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hT] : q≤q+T) hT.le)
      (by linarith only [hq0] : ds≤ds+q) hds (by positivity)
  have hfirst : Real.sqrt (T*(2*q+T)*ds)≤2*A := by
    have hs := Real.sq_sqrt (show 0≤T*(2*q+T)*ds by positivity)
    nlinarith only [hs,hbase,hAsq,hA,Real.sqrt_nonneg (T*(2*q+T)*ds),mul_nonneg (sq_nonneg T) hds]
  have hsecond : T*Real.sqrt (2*q)≤2*A := by
    have hs := Real.sq_sqrt (show 0≤2*q by positivity)
    have he : (T*Real.sqrt (2*q))^2=T^2*(2*q) := by rw [mul_pow,hs]
    nlinarith only [he,hTq,hA,Real.sqrt_nonneg (2*q),hT]
  have hthird : (2*q)^2≤4*A := by
    have hs := mul_le_mul_of_nonneg_right hcritical hq0
    have hqsq : (q^2)^2≤A^2 := by nlinarith only [hs,hqd]
    have hqA : q^2≤A := by nlinarith only [hqsq,hA,sq_nonneg q]
    nlinarith only [hqA]
  unfold occupationConstant
  nlinarith only [hfirst,hsecond,hthird,hq0]

theorem current_covarianceEnergy_eq (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) (z : EuclideanSpace ℝ ι) :
    frobeniusSq (channelCovarianceMatrix prior u z)=covarianceEnergy prior u z := by
  rw [covarianceEnergy_eq_sum_norm_sq]
  unfold frobeniusSq channelCovarianceMatrix
  apply Finset.sum_congr rfl
  intro i _
  exact (EuclideanSpace.basisFun ι ℝ).sum_sq_inner_left _

/-- Source thm:occ for the actual canonical reverse solution, in the full
critical window q^3 <= (b-a) dstar, with probability exp(-2q). -/
theorem integrated_covariance_tail_canonical
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {D η a b δ ds q : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (hη : 0<η) (hη1 : η≤1) (hab : a<b) (hδ : 0<δ) (hend : b≤-Real.log δ/2)
    (hintr : intrinsicDimension (Fintype.card ι) δ prior.support≤ds) (hds : 0≤ds)
    (hq : 2≤q) (hcritical : q^3≤(b-a)*ds) :
    let P := (outputLaw prior a).prod (vectorPathLaw hab.le ι)
    let Z := fun r p => forcingExtension hab.le (reverseSolutionPath prior hD hm hη.le hab.le p) r
    P.real {p | occupationConstant*(Real.sqrt ((b-a)*(q+(b-a))*(ds+q))+q)<
      ∫ r in a..b,Real.sqrt (frobeniusSq (channelCovarianceMatrix prior r (Z r p)))}≤Real.exp (-2*q) := by
  intro P Z
  let : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have ht := SqrtDiffusion.November.CorrectedDriver.physical_occupation_tail prior hD hm hη hη1 hab hδ hend hintr
    (show 2≤2*q by linarith only [hq])
  have hthreshold := occupation_threshold_comparison (sub_pos.2 hab) hq hds hcritical
  have htail : P.real {p | 2560000000000*(Real.sqrt ((b-a)*(2*q+(b-a))*ds)+(b-a)*Real.sqrt (2*q)+(2*q)^2)≤
      ∫ r in a..b,Real.sqrt (covarianceEnergy prior r (Z r p))}≤Real.exp (-2*q) := by
    simpa only [neg_mul] using ht
  refine (measureReal_mono ?_).trans htail
  intro p hp
  change 2560000000000*(Real.sqrt ((b-a)*(2*q+(b-a))*ds)+(b-a)*Real.sqrt (2*q)+(2*q)^2)≤_
  simp_rw [current_covarianceEnergy_eq] at hp
  exact hthreshold.trans hp.le

end SqrtDiffusion.CurrentUpper
