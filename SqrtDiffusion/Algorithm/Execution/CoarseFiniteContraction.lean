import SqrtDiffusion.Algorithm.Execution.CoarseTwoRowSecant
import SqrtDiffusion.Algorithm.Execution.CoarseComplexCorrection
import SqrtDiffusion.Predictor.CoarseComplexIntegralLinear

/-! # Source-quarter contraction of the actual finite certified Picard prefix

Only input rows through m are certified. The next mathematical update m+1
is defined from row m; it is not an additional executed row beyond J.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace SqrtDiffusion.Parameters.CoarseTrajectoryScale
open Posterior
variable {J : ℕ} {b d1 h L Cstar : ℝ}

/-- The original100million component pays the source-quarter contraction constant. -/
theorem twoRowContraction_margin (p : CoarseTrajectoryScale J b d1 h L Cstar) :
    13105152*(J:ℝ)*h*L≤1 := by
  have hbig := p.component_budget (coarseTrajectoryB_terms p.auxiliary_nonneg).2.2.2.2.1
  have hb : 13105152≤b := by nlinarith [p.J_cube]
  have hb24 : b^2≤b^4 := pow_le_pow_right₀ p.large.le (by norm_num)
  have hpay : 13105152*(J:ℝ)≤b^4 := by
    have h1 := mul_le_mul_of_nonneg_left p.J_le_b (by norm_num : (0:ℝ)≤13105152)
    have h2 := mul_le_mul_of_nonneg_right hb p.b_pos.le
    nlinarith
  have he : 13105152*(J:ℝ)*h*L=(13105152*(J:ℝ))/b^4 := by
    calc _ = 13105152*(J:ℝ)*(h*L) := by ring
         _ = _ := by rw [p.product]; ring
  rw [he]
  exact (div_le_one (pow_pos p.b_pos 4)).mpr hpay

end SqrtDiffusion.Parameters.CoarseTrajectoryScale
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h : ℝ) (x : EuclideanSpace ℝ ι)

/-- The actual hull curve equals the common Euler curve plus its actual finite correction. -/
theorem coarsePicardComplexPoint_eq_correction (hh : 0<h) (k : ℕ) (q : Fin J) (u : ℂ) :
    coarsePicardComplexPoint prior hJ s h x k q u =
      realEuclideanComplexification x+(Complex.exp (u-(s:ℂ))-1) •
        realEuclideanComplexification (Channel.posteriorMean prior s x)+
        coarseCorrectionComplex prior hJ s h x k q u := by
  rw [coarseCorrectionComplex_eq_hull prior hJ s h x hh]
  rfl

/-- Subtracting two actual updates cancels their one common Euler term. -/
theorem coarsePicardComplexPoint_succ_sub (hh : 0<h) (r0 r1 : ℕ) (q : Fin J) (u : ℂ) :
    coarsePicardComplexPoint prior hJ s h x (r1+1) q u-
      coarsePicardComplexPoint prior hJ s h x (r0+1) q u=
    coarseNodalIntegralC hJ s h
      (coarseFieldSamplesComplex prior hJ s h x r1-coarseFieldSamplesComplex prior hJ s h x r0) q u := by
  rw [coarsePicardComplexPoint_eq_correction prior hJ s h x hh,
    coarsePicardComplexPoint_eq_correction prior hJ s h x hh,coarseNodalIntegralC_sub hJ s hh]
  simp only [coarseCorrectionComplex,add_sub_add_left_eq_sub]

/-- Explicit first-update budget; it uses the actual row-zero field certificate. -/
def coarseContractionFirstBound (b L : ℝ) : ℝ :=
  432*(J:ℝ)*h*coarseTrajectoryFieldBound J b L

variable (Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- One step of the actual recurrence under a previous point-difference bound.
The source induction below derives this helper's bound; it is not a final input. -/
theorem coarseTrajectory_twoRow_update_bound (hm : m≤J) (rows : Bool → ℕ)
    (hrows : ∀ side,rows side≤m) {S : ℝ} (hS : 0≤S)
    (hprevious : ∀ j : Fin J, ∀ v∈panelEllipse (directCoarseEndpoint J s h j.castSucc)
      (directCoarseEndpoint J s h j.succ) (26/25),
      ‖coarsePicardComplexPoint prior hJ s h (z w) (rows true) j v-
        coarsePicardComplexPoint prior hJ s h (z w) (rows false) j v‖≤S)
    (q : Fin J) {u : ℂ} (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖coarsePicardComplexPoint prior hJ s h (z w) (rows true+1) q u-
      coarsePicardComplexPoint prior hJ s h (z w) (rows false+1) q u‖≤(1/4:ℝ)*S := by
  let F := fun side j => coarseHullField prior J s h Cstar (z w)
    (coarsePriorCoefficient prior hJ s h (z w) (rows side)) j
  have hF (j : Fin J) : AnalyticOnBernsteinEllipse (directCoarseEndpoint J s h j.castSucc)
      (directCoarseEndpoint J s h j.succ) (26/25) (7584*L*S)
      (fun v => F true j v-F false j v) := by
    obtain ⟨U0,hU0,hd0,hsub0,_⟩ := coarseTrajectory_prefix_analytic prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm (rows false) (hrows false) j
    obtain ⟨U1,hU1,hd1,hsub1,_⟩ := coarseTrajectory_prefix_analytic prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm (rows true) (hrows true) j
    apply AnalyticOnBernsteinEllipse.of_filled_bound (by norm_num : (1:ℝ)≤26/25)
      (hU0.inter hU1) ((hd1.mono inter_subset_right).sub (hd0.mono inter_subset_left))
      (fun v hv => ⟨hsub0 hv,hsub1 hv⟩)
    intro v hv
    rw [joukowskiFilledEllipse_eq_panelEllipse] at hv
    exact (coarseTwoRow_field_secant prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
      hg p h3 hC heps hepsL hm rows hrows j v hv).trans
      (mul_le_mul_of_nonneg_left (hprevious j v hv) (by have := p.tolerance_pos; positivity))
  have hnode (j : Fin J) (r : Fin J) :
      (fun v => F true j v-F false j v)
        (lobattoNode J hJ (directCoarseEndpoint J s h j.castSucc) (directCoarseEndpoint J s h j.succ) r : ℂ)=
      (coarseFieldSamplesComplex prior hJ s h (z w) (rows true)-
        coarseFieldSamplesComplex prior hJ s h (z w) (rows false)) j r := by
    simp only [F,Pi.sub_apply]
    rw [coarseHullField_node_eq_samples prior hJ s h (z w) Cstar p.step_pos h3 hC,
      coarseHullField_node_eq_samples prior hJ s h (z w) Cstar p.step_pos h3 hC]
  have hi := norm_coarseNodalIntegralC_le_of_panel_analytic hJ s p.step_pos
    (coarseFieldSamplesComplex prior hJ s h (z w) (rows true)-
      coarseFieldSamplesComplex prior hJ s h (z w) (rows false))
    (fun j v => F true j v-F false j v) q (fun j _ => hF j) (fun j _ => hnode j) hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  rw [coarsePicardComplexPoint_succ_sub prior hJ s h (z w) p.step_pos]
  calc _ ≤ 216*(J:ℝ)*(7584*L*S)*(2*h) := hi.trans
          (mul_le_mul_of_nonneg_left (by linarith : ‖u-(s:ℂ)‖≤2*h)
            (by have := p.tolerance_pos; positivity))
       _ = (13105152*(J:ℝ)*h*L)*S/4 := by ring
       _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right p.twoRowContraction_margin hS]

/-- The first mathematical update uses only the row-zero family, even when m=0. -/
theorem coarseTrajectory_first_update_bound (hm : m≤J) (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) :
    ‖coarsePicardComplexPoint prior hJ s h (z w) 1 q u-
      coarsePicardComplexPoint prior hJ s h (z w) 0 q u‖≤coarseContractionFirstBound (J := J) h b L := by
  have hf (j : Fin J) := coarseTrajectory_prefix_analytic prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm 0 (Nat.zero_le _) j
  have hi := norm_coarseNodalIntegralC_le_of_panel_analytic hJ s p.step_pos
    (coarseFieldSamplesComplex prior hJ s h (z w) 0)
    (fun j => coarseHullField prior J s h Cstar (z w) (coarsePriorCoefficient prior hJ s h (z w) 0) j) q
    (fun j _ => hf j) (fun j _ r => coarseHullField_node_eq_samples prior hJ s h (z w) Cstar p.step_pos h3 hC 0 j r) hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  rw [coarsePicardComplexPoint_eq_correction prior hJ s h (z w) p.step_pos,
    coarsePicardComplexPoint_eq_correction prior hJ s h (z w) p.step_pos]
  simp only [coarseCorrectionComplex,add_zero,add_sub_cancel_left]
  calc _ ≤ 216*(J:ℝ)*coarseTrajectoryFieldBound J b L*(2*h) := hi.trans
          (mul_le_mul_of_nonneg_left (by linarith : ‖u-(s:ℂ)‖≤2*h)
            (by unfold coarseTrajectoryFieldBound; positivity))
       _ = _ := by unfold coarseContractionFirstBound; ring

/-- The genuine source-quarter contraction for every finite certified input row.
The update m+1 is a mathematical value, not an additional executed row beyond J. -/
theorem coarseTrajectory_prefix_contraction (hm : m≤J) :
    ∀ k : ℕ,k≤m → ∀ q : Fin J,∀ u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25),
      ‖coarsePicardComplexPoint prior hJ s h (z w) (k+1) q u-
        coarsePicardComplexPoint prior hJ s h (z w) k q u‖≤
        (1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L := by
  intro k
  induction k with
  | zero =>
    intro _ q u hu
    simpa only [pow_zero,one_mul] using coarseTrajectory_first_update_bound prior hJ s h Cstar eps L b d1
      z g0 g1 gs w m hg p h3 hC heps hepsL hm q hu
  | succ k ih =>
    intro hk q u hu
    let rows : Bool → ℕ := fun side => if side then k+1 else k
    have hrows : ∀ side,rows side≤m := by intro side; cases side <;> dsimp [rows] <;> omega
    have hnonneg : 0≤(1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L := by
      unfold coarseContractionFirstBound coarseTrajectoryFieldBound
      have := p.step_pos
      positivity
    have hh := coarseTrajectory_twoRow_update_bound prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
      hg p h3 hC heps hepsL hm rows hrows hnonneg (fun j v hv => ih (by omega) j v hv) q hu
    calc _ ≤ (1/4:ℝ)*((1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L) := by
           simpa only [rows,ite_true,Bool.false_eq_true,ite_false] using hh
         _ = _ := by rw [pow_succ]; ring

/-- Real-panel contraction is about the original canonical iterates, not a new recursion. -/
theorem coarseTrajectory_prefix_contraction_real (hm : m≤J) (k : ℕ) (hk : k≤m)
    (q : Fin J) {t : ℝ} (ht : t∈directCoarsePanel J s h q) :
    ‖canonicalCoarsePicard prior hJ s h (k+1) t (z w)-canonicalCoarsePicard prior hJ s h k t (z w)‖≤
      (1/4:ℝ)^k*coarseContractionFirstBound (J := J) h b L := by
  have hu := ofReal_mem_panelEllipse (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos q))
    (by norm_num : (1:ℝ)≤26/25) ht
  have hh := coarseTrajectory_prefix_contraction prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k hk q (t:ℂ) hu
  rw [coarsePicardComplexPoint_real prior hJ s h p.step_pos _ _ _ ht,
    coarsePicardComplexPoint_real prior hJ s h p.step_pos _ _ _ ht,←map_sub,
    realEuclideanComplexification.norm_map] at hh
  exact hh

end SqrtDiffusion.Algorithm.Execution
