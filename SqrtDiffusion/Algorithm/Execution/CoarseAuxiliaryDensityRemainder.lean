import SqrtDiffusion.Parameters.CoarseAuxiliaryDensityBudget
import SqrtDiffusion.Algorithm.Execution.CoarseAllAuxiliaryGuard
import SqrtDiffusion.Algorithm.Execution.CoarseAuxiliarySegment
import SqrtDiffusion.Algorithm.Execution.CoarseScalarTrace

/-! The four physical auxiliary density terms at the actual look-ahead time 3h.
The fixed-ellipse derivative coefficient bound and original auxiliary displacement are
used directly; this is not an out-of-interval application of the real candidate remainder. -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar : ℝ)

/-- The literal perturbed-Euler remainder for an actual auxiliary point at time s+3h. -/
def coarseAuxiliaryDensityRemainder (k : Fin J × HullIndex J) (x : EuclideanSpace ℝ ι) : ℝ :=
  4*((3*h)^2*Matrix.trace (channelCovMat prior s x) +
    (3*h)^2*frobeniusSq (channelCovMat prior s x) +
    ‖coarseAuxPerturbation prior hJ s h Cstar k x‖^2 +
    clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar k x))

theorem coarseAuxiliaryDensityRemainder_nonneg (k : Fin J × HullIndex J) (x : EuclideanSpace ℝ ι) :
    0≤coarseAuxiliaryDensityRemainder prior hJ s h Cstar k x := by
  have ht := (channelCovMat_posSemidef prior s x).trace_nonneg
  have hc := frobeniusSq_nonneg (channelCovMat prior s x)
  have hd := frobeniusSq_nonneg (clmMatrix (coarseAuxPerturbationDeriv prior hJ s h Cstar k x))
  unfold coarseAuxiliaryDensityRemainder clmFrobeniusSq
  positivity

variable {H : Type*} (eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The original analytic coefficient estimate pays a quarter-norm derivative, not an assumed bound. -/
theorem coarseAuxiliaryDensity_derivative_small (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (a : HullIndex J) :
    Real.sqrt (clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)))≤1/4 ∧
    clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w))≤1/16 := by
  have hcoef := coarseAuxiliaryCoefficientDerivative_prefix prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a.1.1 a.1.2
  have hscale : ‖hullAuxSign a.2*(Cstar*h*(J:ℝ)^2*(26/25:ℝ)^a.1.2.val)‖=
      Cstar*h*(J:ℝ)^2*(26/25:ℝ)^a.1.2.val := by
    cases a.2 <;> simp [hullAuxSign,Real.norm_eq_abs,
      abs_of_nonneg p.auxiliary_nonneg,abs_of_pos p.step_pos]
  have hquarter : Real.sqrt (clmFrobeniusSq
      (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)))≤1/4 := by
    rw [←norm_clmComplexEuclidean,coarseAuxPerturbationDeriv_eq_coefficient,map_smul,
      norm_smul,hscale,norm_clmComplexEuclidean]
    calc
      _ = (Cstar*h*(J:ℝ)^2)*((26/25:ℝ)^a.1.2.val*Real.sqrt
          (clmFrobeniusSq (coarsePotentialCoefficientDeriv prior hJ s h k0 (z w) a.1.1 a.1.2))) := by ring
      _ ≤ (Cstar*h*(J:ℝ)^2)*(1080000*L) := mul_le_mul_of_nonneg_left hcoef (by
        have := p.auxiliary_nonneg; have := p.step_pos; positivity)
      _ ≤ 1/4 := by convert p.auxiliaryDensity_derivative_margin using 1; ring
  have hs := Real.sq_sqrt (show 0≤clmFrobeniusSq
    (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)) from frobeniusSq_nonneg _)
  have hn := Real.sqrt_nonneg (clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w)))
  exact ⟨hquarter,by nlinarith⟩

/-- Each of the four actual physical terms fits one sixteenth, at time 3h itself. -/
theorem coarseAuxiliaryDensity_terms (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J) :
    (3*h)^2*Matrix.trace (channelCovMat prior s (z w))≤1/16 ∧
    (3*h)^2*frobeniusSq (channelCovMat prior s (z w))≤1/16 ∧
    ‖coarseAuxPerturbation prior hJ s h Cstar (k0,a) (z w)‖^2≤1/16 ∧
    clmFrobeniusSq (coarseAuxPerturbationDeriv prior hJ s h Cstar (k0,a) (z w))≤1/16 := by
  let q : Fin J := ⟨0,by omega⟩
  have ht : directCoarseNode hJ s h (q,q)∈directCoarsePanel J s h q :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q)).le q
  have htrace := (coarseScalarTrace_traces prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm 0 (Nat.zero_le _) q ht).1.2
  have hcov := (coarseFrobenius_start_covariance prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 heps hepsL).2
  rw [clmFrobeniusSq_posteriorCovariance] at hcov
  have hc := (Real.sqrt_le_iff).1 hcov |>.2
  have hd := coarseAuxPerturbation_prefix_norm prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a
  have hds := pow_le_pow_left₀ (norm_nonneg _) hd 2
  refine ⟨?_,?_,hds.trans p.auxiliaryDensity_displacement_budget,
    (coarseAuxiliaryDensity_derivative_small prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a).2⟩
  · rw [trace_channelCovMat]
    exact (mul_le_mul_of_nonneg_left htrace (sq_nonneg _)).trans p.auxiliaryDensity_start_trace_budget
  · exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans p.auxiliaryDensity_covariance_budget

/-- The complete actual auxiliary quadratic remainder is paid by the original source budget. -/
theorem coarseAuxiliaryDensityRemainder_le_one (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m)
    (a : HullIndex J) :
    coarseAuxiliaryDensityRemainder prior hJ s h Cstar (k0,a) (z w)≤1 := by
  obtain ⟨ht,hc,hv,hd⟩ := coarseAuxiliaryDensity_terms prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a
  unfold coarseAuxiliaryDensityRemainder
  linarith

end SqrtDiffusion.Algorithm.Execution
