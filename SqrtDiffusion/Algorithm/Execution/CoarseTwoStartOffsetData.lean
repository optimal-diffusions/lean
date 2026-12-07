import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartHull
import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartResidualMoment
import SqrtDiffusion.Posterior.AbsoluteTiltControl

/-! # Actual absolute domination and common moments for the restored Euler-offset tilt -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Literal Euler-offset exponent, centered at the first actual starting mean. -/
def coarseTwoStartOffsetExponent (s h : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (lam : ℝ) (u : ℂ) (y : EuclideanSpace ℝ ι) : ℂ :=
  hullEulerOffset s h u * (⟪coarseTwoStartResidual prior s x lam,
    Channel.posteriorFluctuation prior s (x false) y⟫ : ℂ)

def coarseTwoStartOffsetWeight (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) (y : EuclideanSpace ℝ ι) : ℂ :=
  coarseTwoStartHullDensity prior hJ s h Cstar x n q lam u y *
    Complex.exp (coarseTwoStartOffsetExponent prior s h x lam u y)

def coarseTwoStartOffsetPartition (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : ℂ :=
  partition (Channel.posterior prior s (x false))
    (coarseTwoStartOffsetWeight prior hJ s h Cstar x n q lam u)

def coarseTwoStartOffsetDensity (hJ : 2≤J) (s h Cstar : ℝ) (x : Bool → EuclideanSpace ℝ ι)
    (n : ℕ) (q : Fin J) (lam : ℝ) (u : ℂ) : EuclideanSpace ℝ ι → ℂ :=
  normalizedDensity (Channel.posterior prior s (x false))
    (coarseTwoStartOffsetWeight prior hJ s h Cstar x n q lam u)

/-- The original ellipse geometry has the unchanged 34 h² offset bound. -/
theorem coarseTwoStart_offset_scalar_bound (hJ : 2≤J) (s h Cstar : ℝ)
    (hh : 0<h) (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (q : Fin J) {u : ℂ}
    (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) (26/25)) : ‖hullEulerOffset s h u‖≤34*h^2 := by
  obtain ⟨_,_,_,_,_,_,hcu⟩ := hull_coefficients_on_ellipse (by omega : J≠0) s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu
  obtain ⟨_,_,_,_,_,_,hus,_⟩ := hullTotalWeight_on_ellipse s hh h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q hu
  nlinarith [mul_le_mul_of_nonneg_right hus hh.le]

variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : Bool → H) (m : ℕ)
variable (hg : ∀ i, CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z (w i)) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior (w i)))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
variable (hm : m≤J) (k0 : Fin J) (hk0 : k0.val≤m) (a : HullIndex J)
variable (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1)
variable (hcollision : coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w false))=
  coarseAuxiliarySegment prior hJ s h Cstar (k0,a) θ (z (w true)))
variable (n : ℕ) (hn : n≤m) (q : Fin J) (lam : ℝ) (hlam : lam∈Icc (0:ℝ) 1)
variable (u : ℂ) (hu : u∈panelEllipse (directCoarseEndpoint J s h q.castSucc)
  (directCoarseEndpoint J s h q.succ) (26/25))
include hg p h3 hC heps hepsL hm hk0 hθ hcollision hn hlam hu

theorem coarseTwoStart_hull_absolute_domination :
    AbsoluteHullDomination (Channel.posterior prior s (z (w false))) Finset.univ
      (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n)
      (fun i => (twoStartHullWeight (hullWeightsAt J s h Cstar (26/25) q u) lam i).re) 2
      (coarseTwoStartHullDensity prior hJ s h Cstar (fun j => z (w j)) n q lam u) := by
  have hd := coarseTwoStartDensity_control prior hJ s h Cstar (fun j => z (w j)) n
  have hσ := (hullCoefficients_on_ellipse (by omega : J≠0) s p.step_pos h3
    (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) hC q hu).2.2.2
  have hw := twoStartHullWeight_sector hσ hlam
  have hc := coarseTwoStartHull_density_control prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q lam hlam u hu
  refine { measurable := (measurable_twoPointWeight _ _ (fun i => (hd i).1)).div_const _
           psi_measurable := fun i _ => (hd i).1
           psi_nonneg := fun i _ y => (hd i).2.2.1 y |>.le
           psi_integral := fun i _ => (hd i).2.2.2.1
           alpha_nonneg := fun i _ => (hw i).1
           alpha_sum := ?_
           one_le_C₁ := by norm_num
           dom_abs := Filter.Eventually.of_forall hc.2.2.2.1 }
  exact (re_sum_eq_one_of_sum_eq_one _ (sum_twoStartHullWeight _ _)).le

omit hu in
theorem coarseTwoStart_offset_tiltedMoments (hp : MemLp id 2 prior) :
    TiltedMoments (Channel.posterior prior s (z (w false))) Finset.univ
      (coarseTwoStartDensity prior hJ s h Cstar (fun j => z (w j)) n)
      (coarseTwoStartStatistic prior s (fun j => z (w j)) lam)
      (coarseTwoStartOffsetExponent prior s h (fun j => z (w j)) lam u)
      ‖hullEulerOffset s h u‖ (1/160) (coarseTwoStartOffsetBudget J d1) := by
  have hd := coarseTwoStartDensity_control prior hJ s h Cstar (fun j => z (w j)) n
  have hUm := measurable_posteriorFluctuation (prior := prior) s (z (w false))
  have hinner : Measurable (fun y => ⟪coarseTwoStartResidual prior s (fun j => z (w j)) lam,
      Channel.posteriorFluctuation prior s (z (w false)) y⟫) :=
    (continuous_const.inner continuous_id).measurable.comp hUm
  have hc := coarseTwoStart_convex_residual_moment prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n hn lam hlam
  refine { Θ_measurable := measurable_coarseTwoStartStatistic prior s _ lam
           Θ_nonneg := coarseTwoStartStatistic_nonneg prior s _ lam
           g_measurable := measurable_const.mul hinner.complex_ofReal
           b_nonneg := norm_nonneg _
           g_bound := fun y => norm_eulerOffsetExponent_le _ _ _
           θ_pos := by norm_num
           one_le_D := p.two_start_offset_budget_one
           exp_integrable := ?_
           exp_moment := ?_ }
  · intro i _
    change Integrable _ (positiveDensityLaw _ _)
    rw [←(hd i).2.2.2.2]
    exact (hc i).1
  · intro i _
    change (∫ y, _ ∂positiveDensityLaw _ _)≤_
    rw [←(hd i).2.2.2.2]
    exact (hc i).2

end SqrtDiffusion.Algorithm.Execution
