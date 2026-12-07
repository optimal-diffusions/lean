import SqrtDiffusion.Algorithm.Execution.CoarseTwoStartCoefficientRecurrence
import SqrtDiffusion.Parameters.CoarseTwoStartStabilityBudget

/-! Finite collision-conditioned coefficient stability under the original numerical regime.
The range n<=m+1 is mathematical; no additional row execution or test is asserted. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Posterior Predictor Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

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
include hg p h3 hC heps hepsL hm hk0 hθ hcollision


/-- Explicit solution of the actual finite weighted recurrence, starting from the true zero row. -/
theorem coarseTwoStart_coefficient_gap_geometric (hp : MemLp id 2 prior)
    (n : ℕ) (hn : n≤m+1) :
    coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
      (coarsePriorCoefficient prior hJ s h (z (w true)) n) ≤
      coarseCoefficientForcing J h L*‖z (w true)-z (w false)‖*
        ∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j := by
  induction n with
  | zero => simp [coarsePriorCoefficient,coarseCoefficientGap]
  | succ n ih =>
    have hstep := coarseTwoStart_coefficient_gap_recurrence prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
      hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n (by omega) hp
    have hprev := ih (by omega)
    have he : (J:ℝ)^2*(54*(768*L*((6+9216*h*L)*‖z (w true)-z (w false)‖+
        4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
          (coarsePriorCoefficient prior hJ s h (z (w true)) n)))) =
        coarseCoefficientForcing J h L*‖z (w true)-z (w false)‖+
          coarseCoefficientFeedback J h L*
            coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
              (coarsePriorCoefficient prior hJ s h (z (w true)) n) := by
      unfold coarseCoefficientForcing coarseCoefficientFeedback
      ring
    rw [he] at hstep
    calc
      _ ≤ coarseCoefficientForcing J h L*‖z (w true)-z (w false)‖+
          coarseCoefficientFeedback J h L*
            coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
              (coarsePriorCoefficient prior hJ s h (z (w true)) n) := hstep
      _ ≤ coarseCoefficientForcing J h L*‖z (w true)-z (w false)‖+
          coarseCoefficientFeedback J h L*
            (coarseCoefficientForcing J h L*‖z (w true)-z (w false)‖*
              ∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hprev p.coefficient_feedback_nonneg)
      _ = _ := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero,pow_succ',←Finset.mul_sum]
        ring

/-- Uniform finite coefficient stability is proved using the source-paid feedback, not assumed. -/
theorem coarseTwoStart_coefficient_gap_stable (hp : MemLp id 2 prior)
    (n : ℕ) (hn : n≤m+1) :
    coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
      (coarsePriorCoefficient prior hJ s h (z (w true)) n) ≤
      580608*(J:ℝ)^2*L*‖z (w true)-z (w false)‖ := by
  have hq0 := p.coefficient_feedback_nonneg
  have hq := p.coefficient_feedback_le_half hC
  have hsum := geom_sum_range_le_one_div_one_sub hq0 (by linarith : coarseCoefficientFeedback J h L<1) n
  have hsum2 : (∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j)≤2 :=
    hsum.trans ((div_le_iff₀ (by linarith : 0<1-coarseCoefficientFeedback J h L)).2 (by linarith))
  have hA := p.coefficient_forcing_nonneg
  calc
    _ ≤ coarseCoefficientForcing J h L*‖z (w true)-z (w false)‖*
        ∑ j∈Finset.range n, (coarseCoefficientFeedback J h L)^j :=
      coarseTwoStart_coefficient_gap_geometric prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
        hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n hn
    _ ≤ (290304*(J:ℝ)^2*L)*‖z (w true)-z (w false)‖*2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (p.coefficient_forcing_le hC) (norm_nonneg _)) hsum2
        (Finset.sum_nonneg fun j _ => pow_nonneg hq0 j) (by have := p.tolerance_pos; positivity)
    _ = _ := by ring

/-- Every actual successor mode has a dimension-free uniform coefficient secant.
The conclusion remains collision-conditioned, including the mathematical n=m successor. -/
theorem coarseTwoStart_coefficient_stable (hp : MemLp id 2 prior)
    (n : ℕ) (hn : n≤m) (q r : Fin J) :
    (26/25:ℝ)^r.val *
      ‖coarsePriorCoefficient prior hJ s h (z (w true)) (n+1) q r-
        coarsePriorCoefficient prior hJ s h (z (w false)) (n+1) q r‖ ≤
      331776*L*‖z (w true)-z (w false)‖ := by
  have hh := p.step_pos
  have hL := p.tolerance_pos
  have hgap := coarseTwoStart_coefficient_gap_stable prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
    hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision hp n (by omega)
  have hsmall : 4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
      (coarsePriorCoefficient prior hJ s h (z (w true)) n) ≤ ‖z (w true)-z (w false)‖ := by
    have hpaid := mul_le_mul_of_nonneg_right (p.coefficient_sum_step_margin hC) (norm_nonneg (z (w true)-z (w false)))
    have hg := mul_le_mul_of_nonneg_left hgap (by positivity : 0≤4*h)
    nlinarith
  have hb := p.coefficient_hL_margin hC
  have hb' := mul_le_mul_of_nonneg_right (show 6+9216*h*L≤7 by linarith) (norm_nonneg (z (w true)-z (w false)))
  have hsum : (6+9216*h*L)*‖z (w true)-z (w false)‖+
      4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
        (coarsePriorCoefficient prior hJ s h (z (w true)) n) ≤ 8*‖z (w true)-z (w false)‖ := by linarith
  calc
    _ ≤ 54*(768*L*((6+9216*h*L)*‖z (w true)-z (w false)‖+
        4*h*coarseCoefficientGap (coarsePriorCoefficient prior hJ s h (z (w false)) n)
          (coarsePriorCoefficient prior hJ s h (z (w true)) n))) :=
      coarseTwoStart_coefficient_difference prior hJ s h Cstar eps L b d1 z g0 g1 gs w m
        hg p h3 hC heps hepsL hm k0 hk0 a θ hθ hcollision n hn q hp r
    _ ≤ 54*(768*L*(8*‖z (w true)-z (w false)‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by positivity)) (by norm_num)
    _ = _ := by ring

end SqrtDiffusion.Algorithm.Execution
