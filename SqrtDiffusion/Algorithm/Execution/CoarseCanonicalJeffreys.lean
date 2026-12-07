import SqrtDiffusion.Algorithm.Execution.CoarseTrajectoryPartial
import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseRealJeffreysTime
import SqrtDiffusion.Parameters.CoarseJeffreysBudget

/-! # Actual good-prefix canonical Jeffreys and normalized first trace term

G_m supplies precisely P_n for n≤m. Real panels have t>s, so the retained
linear time factor cancels the apparent near-start pole. No conclusion about
P_(m+1), startup, the remaining trace terms or auxiliary injectivity is made.
-/
noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- Both KL directions are finite before the exact two-term bound is simplified. -/
theorem coarseTrajectory_prefix_jeffreys_time (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ≤
      ENNReal.ofReal ((2/3)*((t-s)/h)*coarseTrajectoryQ J b +
        1792*(17*(t-s)*h*coarseTrajectoryDbar J b d1 h L Cstar/(1/80))^2) := by
  rw [canonicalCoarsePicard_eq_prior_hull prior hJ s h (z w) p.step_pos n q ht]
  exact jeffreysDiv_coarseHullCurve_le_time prior J s h Cstar (z w) _ q
    (by omega) p.step_pos h3 hC
    (coarseTrajectory_prefix_induction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
      p h3 hC heps hepsL hm n hn) p.tilt_guard t ht

/-- The unchanged epsilon-square guard gives the constant 5 and retains (t−s)/h. -/
theorem coarseTrajectory_prefix_jeffreys_le (hm : m≤J) (n : ℕ) (hn : n≤m) (q : Fin J)
    {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w))) ≤
      ENNReal.ofReal (5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h)) := by
  obtain ⟨hf,hb⟩ := coarseTrajectory_prefix_jeffreys_time prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q ht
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
      (jeffreysDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w)))).toReal ∧
    |Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w)))).toReal| ≤
      10*interpolationRemainderConstant 2*coarseTrajectoryQ J b/h := by
  obtain ⟨v,hv,hvh,hl,hr⟩ := directCoarsePanel_geometry J s p.step_pos q
  have ht' : s+v≤t ∧ t≤s+v+v := by
    change directCoarseEndpoint J s h q.castSucc≤t ∧ t≤directCoarseEndpoint J s h q.succ at ht
    simpa only [hl,hr] using ht
  have hτ : 0<t-s := by linarith
  have hτh : t-s≤h := by linarith
  have hden : 0<Real.exp (t-s)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hτ)
  have hnonneg : 0 ≤ Real.exp (t-s)/(Real.exp (t-s)-1) *
      (jeffreysDiv (Channel.posterior prior s (z w))
        (Channel.posterior prior t (canonicalCoarsePicard prior hJ s h n t (z w)))).toReal :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le hden.le) ENNReal.toReal_nonneg
  refine ⟨hnonneg,?_⟩
  rw [abs_of_nonneg hnonneg]
  have hC2 : 0 ≤ interpolationRemainderConstant 2 :=
    le_trans (by norm_num) one_le_interpolationRemainderConstant_two
  have hB : 0≤5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC2) p.Q_pos.le)
      (div_nonneg hτ.le p.step_pos.le)
  have hb := (coarseTrajectory_prefix_jeffreys_le prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn q ht).2
  have hb' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal hB] at hb'
  calc
    _ ≤ (2/(t-s))*(5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((t-s)/h)) :=
      mul_le_mul (CoarseTrajectoryScale.realJeffreys_exp_ratio_le hτ hτh h3) hb'
        ENNReal.toReal_nonneg (by positivity)
    _ = _ := by field_simp; ring

/-- Paired panel/node indices instantiate the literal canonical posterior. -/
theorem coarseTrajectory_prefix_nodal_jeffreys (hm : m≤J) (n : ℕ) (hn : n≤m)
    (ij : Fin J × Fin J) :
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (directCoarseNode hJ s h ij)
        (canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w))) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (directCoarseNode hJ s h ij)
        (canonicalCoarsePicard prior hJ s h n (directCoarseNode hJ s h ij) (z w))) ≤
      ENNReal.ofReal (5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*((directCoarseNode hJ s h ij-s)/h)) :=
  coarseTrajectory_prefix_jeffreys_le prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm n hn ij.1
    (lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2)

/-- The current raw row is P_m, including its unchanged full-record slot address. -/
theorem coarseTrajectory_raw_jeffreys (hm : m<J) (i j : Fin J) :
    let r := coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w
    r.2.2[2+2*J+m*coarseRoundAllowance J+i.val*J+j.val]? =
      some (coarsePicardRawEvent m i j r) ∧
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (coarsePicardRawEvent m i j r).1.time
        (coarsePicardRawEvent m i j r).1.point) ≠ ∞ ∧
    jeffreysDiv (Channel.posterior prior s (z w))
      (Channel.posterior prior (coarsePicardRawEvent m i j r).1.time
        (coarsePicardRawEvent m i j r).1.point) ≤
      ENNReal.ofReal (5*interpolationRemainderConstant 2*coarseTrajectoryQ J b*
        (((coarsePicardRawEvent m i j r).1.time-s)/h)) := by
  dsimp only
  refine ⟨(coarseTrajectory_raw_row prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm i j).1,?_⟩
  have hr := coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs w m hg hm
  rw [coarsePicardRawEvent_point prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j,
    coarsePicardRawEvent_time prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j]
  exact coarseTrajectory_prefix_nodal_jeffreys prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm.le m le_rfl (i,j)

end SqrtDiffusion.Algorithm.Execution
