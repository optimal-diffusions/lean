import SqrtDiffusion.Algorithm.Execution.CoarseEulerRetention
import SqrtDiffusion.Algorithm.Execution.EulerNominalCalibration

/-! # Derived Euler image domination for the first actual coarse row -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory
open scoped ENNReal
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def coarseEulerBudget (tau D L : ℝ) : ℝ := (Real.exp tau-1)^2/2*(32*D+9*L^2)

theorem coarseEulerStart_distortion {s tau D L : ℝ} {x : EuclideanSpace ℝ ι}
    (hx : x ∈ eulerStartGood prior s D L) :
    (Real.exp tau-1)^2/2*(Matrix.trace (Posterior.channelCovMat prior s x)+
      Posterior.frobeniusSq (Posterior.channelCovMat prior s x)) ≤ coarseEulerBudget tau D L :=
  mul_le_mul_of_nonneg_left (add_le_add (posteriorTrace_le_of_nominalMoment prior hx.1)
    (eulerStartGood_frobeniusSq prior hx)) (by positivity)

theorem coarseEulerBudget_le_lookahead {tau h D L : ℝ}
    (ht : 0 ≤ tau) (htu : tau ≤ 3*h) (hD : 0 ≤ D) :
    coarseEulerBudget tau D L ≤ eulerNominalBudget h D L := by
  have hn : 0 ≤ Real.exp tau-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr ht)
  have he : Real.exp tau-1 ≤ Real.exp (3*h)-1 := sub_le_sub_right (Real.exp_le_exp.mpr htu) 1
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hn he 2) (by norm_num)) (by positivity)

theorem coarseEuler_source_budget_le_one {c : Parameters.Constants} {data : Parameters.ProblemData}
    (p : Parameters.ExactSchedule c data) (hc : Parameters.FullReservationCalibration c)
    {tau h : ℝ} (ht : 0 ≤ tau) (hth : tau ≤ h) (hlo : p.hF < h) (hhi : h ≤ p.hC) :
    coarseEulerBudget tau (16*p.common.d1) (p.tolerance h) ≤ 1 := by
  have hh := p.hF_pos.trans hlo
  exact (coarseEulerBudget_le_lookahead ht (by linarith) (by have := p.common.d1_pos; positivity)).trans
    (eulerNominal_source_budget_le_one p hc hlo hhi)

variable (hJ : 2 ≤ J) (s h Cstar eps L ell D : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → Posterior.HullIndex J → Fin J → EuclideanSpace ℝ ι) (A : Set H) (μ : Measure H)

theorem coarseEuler_startProjection_le (hz : Measurable z) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) :
    (μ.restrict (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A)).map z ≤
      (Channel.outputLaw prior s).restrict (eulerStartGood prior s D L) :=
  retainedProjection_le_restrict μ _ z hz A _ _ (measurableSet_eulerStartGood prior s D L)
    (fun _ hw => hw.1) (coarseEulerRetained_startGood prior hJ s h Cstar eps L ell D z g0 g1 gs A heps hepsL) hdom

theorem coarseEuler_image_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (heps : 0 < eps) (hepsL : eps ≤ L) (tau : ℝ) (ht : 0 ≤ tau)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) :
    (μ.restrict (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A)).map
      (fun w => Posterior.eulerMap prior s tau (z w)) ≤
      ENNReal.ofReal (Real.exp (coarseEulerBudget tau D L)) • Channel.outputLaw prior (s+tau) := by
  classical
  have he := Posterior.measurable_eulerMap prior hprior s tau
  have hp := Measure.map_mono
    (coarseEuler_startProjection_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz heps hepsL hdom) he
  rw [Measure.map_map he hz] at hp
  exact hp.trans (Oracle.eulerMap_pushforward_le prior hprior s tau ht
    (measurableSet_eulerStartGood prior s D L) le_rfl (fun _ hx => coarseEulerStart_distortion prior hx))

theorem coarseEuler_record_image_eq (hz : Measurable z) (h0 : Measurable g0)
    (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A) (i j : Fin J) :
    (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).map
      (fun r => (coarseFirstRawEvent i j r).1.point) =
      (μ.restrict (coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A)).map
        (fun w => Posterior.eulerMap prior s (coarseNode hJ s h i j-s) (z w)) := by
  rw [coarseEuler_kept_eq_map prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA,
    Measure.map_map (measurable_coarseFirstPoint i j)
      (measurable_coarseEulerRecord hJ s h Cstar eps L ell z g0 g1 gs prior hz h0 h1 hg)]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (measurableSet_coarseEulerRetained prior hJ s h Cstar eps L ell D z g0 g1 gs A hz h0 h1 hg hA)] with w hw
  exact coarseFirstRawEvent_point hJ s h Cstar eps L ell z g0 g1 gs prior w hw.2.2.2 i j

theorem coarseEuler_record_image_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A)
    (hh : 0 < h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (i j : Fin J) :
    (coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ).map
      (fun r => (coarseFirstRawEvent i j r).1.point) ≤
      ENNReal.ofReal (Real.exp (coarseEulerBudget (coarseNode hJ s h i j-s) D L)) •
        Channel.outputLaw prior (coarseNode hJ s h i j) := by
  rw [coarseEuler_record_image_eq prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hz h0 h1 hg hA i j]
  have hn := (coarseNode_time hJ s h hh i j).1
  have hs := Predictor.directCoarseStartup_pos J hh
  have hb := coarseEuler_image_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ hprior hz heps hepsL
    (coarseNode hJ s h i j-s) (by linarith) hdom
  simpa only [add_sub_cancel] using hb

theorem coarseEuler_record_lintegral_le (hprior : MemLp id 2 prior) (hz : Measurable z)
    (h0 : Measurable g0) (h1 : Measurable g1) (hg : Measurable gs) (hA : MeasurableSet A)
    (hh : 0 < h) (heps : 0 < eps) (hepsL : eps ≤ L)
    (hdom : (μ.restrict A).map z ≤ Channel.outputLaw prior s) (i j : Fin J)
    (f : EuclideanSpace ℝ ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ r, f (coarseFirstRawEvent i j r).1.point
      ∂coarseEulerKeptLaw prior hJ s h Cstar eps L ell D z g0 g1 gs A μ) ≤
      ENNReal.ofReal (Real.exp (coarseEulerBudget (coarseNode hJ s h i j-s) D L)) *
        ∫⁻ x, f x ∂Channel.outputLaw prior (coarseNode hJ s h i j) :=
  dominatedHistory_lintegral_le _ _ _ (measurable_coarseFirstPoint i j) _
    (coarseEuler_record_image_le prior hJ s h Cstar eps L ell D z g0 g1 gs A μ
      hprior hz h0 h1 hg hA hh heps hepsL hdom i j) f hf

end SqrtDiffusion.Algorithm.Execution
