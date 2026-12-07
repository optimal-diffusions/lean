import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPartial
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreysTime
import SqrtDiffusion.Parameters.CoarseJeffreysBudget
import SqrtDiffusion.Predictor.RhoJ.CoarseAuxiliary
import SqrtDiffusion.Predictor.RhoJ.CoarsePotentialPoints
import SqrtDiffusion.Predictor.RhoJ.CoarseRealJeffreys
import SqrtDiffusion.Predictor.RhoJ.CoarseHullHellinger
import SqrtDiffusion.Predictor.RhoJ.CoarseHullLikelihoodBound
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDensity
import SqrtDiffusion.Predictor.RhoJ.CoarseHullReal
import SqrtDiffusion.Predictor.RhoJ.CoarseHullBounds
import SqrtDiffusion.Predictor.RhoJ.CoarseHullMoment
import SqrtDiffusion.Predictor.RhoJ.CoarseHullDomain
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryInduction
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryStep
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryBase
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryPrefix
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryPerturbation
import SqrtDiffusion.Predictor.RhoJ.CanonicalAuxiliaryJacobian
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryDisplacement
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryRows
import SqrtDiffusion.Predictor.RhoJ.CoarseTrajectoryCoefficients
import SqrtDiffusion.Algorithm.Execution.CoarseCanonicalJeffreys
import SqrtDiffusion.Predictor.RhoJ.Basic
import SqrtDiffusion.Predictor.RhoJ.RhoGood

set_option linter.unusedSectionVars false

/-! # Actual good-prefix canonical Jeffreys and normalized first trace term

G_m supplies precisely P_n for n≤m. Real panels have t>s, so the retained
linear time factor cancels the apparent near-start pole. No conclusion about
P_(m+1), startup, the remaining trace terms or auxiliary injectivity is made.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.RhoJ
open SqrtDiffusion.Algorithm.Execution
variable (cρ : ℝ)
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable [RhoJOK J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : EuclideanSpace ℝ ι)
variable (m : ℕ)
variable (hg : RhoGood cρ prior hJ s h Cstar eps L b d1 z m)
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Both KL directions are finite before the exact two-term bound is simplified. -/
theorem coarseTrajectory_prefix_jeffreys_time (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≤
      ENNReal.ofReal ((2/3)*((t-s)/h)*coarseTrajectoryQ J b +
        1792*(17*(t-s)*h*coarseTrajectoryDbar J b d1 h L Cstar/(1/80))^2) := by
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h z p.step_pos n q ht]
  exact jeffreysDiv_coarseHullCurve_le_time cρ prior J s h Cstar z _ q
    (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction cρ prior hJ s h Cstar eps L b d1 z m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

/-- The unchanged epsilon-square guard gives the constant 5 and retains (t−s)/h. -/
theorem coarseTrajectory_prefix_jeffreys_le (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s z)
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z)) ≤
      ENNReal.ofReal (5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h)) := by
  obtain ⟨hf,hb⟩ := coarseTrajectory_prefix_jeffreys_time cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q ht
  obtain ⟨v,hv,hvh,hl,hr⟩ := directCoarsePanel_geometry J s p.step_pos q
  have ht' : s+v≤t ∧ t≤s+v+v := by
    change directCoarseEndpoint J s h q.castSucc≤t ∧ t≤directCoarseEndpoint J s h q.succ at ht
    simpa only [hl,hr] using ht
  exact ⟨hf,hb.trans (ENNReal.ofReal_le_ofReal (p.realJeffreys_time_budget
    (by linarith) (by linarith)))⟩

/-- The actual normalized first trace term is nonnegative and uniformly bounded. -/
theorem coarseTrajectory_prefix_jeffreys_trace (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    0 ≤ Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z))).toReal ∧
    |Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z))).toReal| ≤
      10*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  obtain ⟨v,hv,hvh,hl,hr⟩ := directCoarsePanel_geometry J s p.step_pos q
  have ht' : s+v≤t ∧ t≤s+v+v := by
    change directCoarseEndpoint J s h q.castSucc≤t ∧ t≤directCoarseEndpoint J s h q.succ at ht
    simpa only [hl,hr] using ht
  have hτ : 0<t-s := by linarith
  have hτh : t-s≤h := by linarith
  have hden : 0<Real.exp (t-s)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
  have hnonneg : 0 ≤ Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t z))).toReal :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hden.le) ENNReal.toReal_nonneg
  refine ⟨hnonneg,?_⟩
  rw [abs_of_nonneg hnonneg]
  have hC2 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hB : 0≤5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC2) p.Q_pos.le)
      (div_nonneg hτ.le p.step_pos.le)
  have hb := (coarseTrajectory_prefix_jeffreys_le cρ prior hJ s h Cstar eps L b d1
    z m hg p h3 hC heps hepsL hm n hn q ht).2
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hB] at hb'
  calc
    _ ≤ (2/(t-s))*(5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h)) :=
      mul_le_mul (CoarseTrajectoryScale.realJeffreys_exp_ratio_le hτ hτh h3) hb'
        ENNReal.toReal_nonneg (by positivity)
    _ = _ := by field_simp; ring

end SqrtDiffusion.RhoJ
