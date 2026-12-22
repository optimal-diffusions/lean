import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Smoothness of a finite-measure Laplace integral with bounded
local exponential moments of every derivative order. The exponent
is linear in its parameter; differentiating only modifies the
fixed measurement weight, so no derivative ansatz is assumed. -/
open MeasureTheory Set Filter Metric Real
open scoped ContDiff Topology
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2900000
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ] {U : Set E}

def wrappedLaplaceIntegrand {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : X → E →L[ℝ] ℝ) (w : X → F) (q : E) (x : X) : F := exp (a x q) • w x

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] in
private theorem wrapped_laplace_integrand_continuous {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : X → E →L[ℝ] ℝ) (w : X → F) (ha : Continuous a) (hw : Continuous w) (q : E) :
    Continuous (wrappedLaplaceIntegrand a w q) :=
  (continuous_exp.comp (ha.clm_apply continuous_const)).smul hw

theorem wrapped_laplace_contDiff_of_all_local_bounds (hU : IsOpen U)
    (a : X → E →L[ℝ] ℝ) (ha : Continuous a)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (w : X → F) (hw : Continuous w)
    (hd : ∀ (j : ℕ) (q₀ : E), q₀∈U → ∃ δ>0, ball q₀ δ⊆U ∧ ∃ C : ℝ,
      ∀ q∈ball q₀ δ, ∀ x : X, ‖a x‖^j*‖w x‖*exp (a x q)≤C) :
    ContDiffOn ℝ ∞ (fun q => ∫ x, wrappedLaplaceIntegrand a w q x ∂μ) U := by
  have H : ∀ n : ℕ, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F], ∀ w : X → F,
      Continuous w →
      (∀ (j : ℕ) (q₀ : E), q₀∈U → ∃ δ>0, ball q₀ δ⊆U ∧ ∃ C : ℝ,
        ∀ q∈ball q₀ δ, ∀ x : X, ‖a x‖^j*‖w x‖*exp (a x q)≤C) →
      ContDiffOn ℝ n (fun q => ∫ x, wrappedLaplaceIntegrand a w q x ∂μ) U := by
    intro n
    induction n with
    | zero =>
      intro F _ _ _ w hw hW
      rw [Nat.cast_zero,contDiffOn_zero]
      intro q₀ hq
      apply ContinuousAt.continuousWithinAt
      obtain ⟨δ,hδ,_,C,hC⟩ := hW 0 q₀ hq
      refine continuousAt_of_dominated (bound:=fun _ => C) ?_ ?_ (integrable_const C) ?_
      · filter_upwards [] with q
        exact (wrapped_laplace_integrand_continuous a w ha hw q).aestronglyMeasurable
      · filter_upwards [ball_mem_nhds q₀ hδ] with q hq
        filter_upwards [] with x
        have H := hC q hq x
        simpa only [pow_zero,one_mul,mul_one,wrappedLaplaceIntegrand,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (exp_nonneg _),mul_comm] using H
      · filter_upwards [] with x
        exact ((continuous_exp.comp (a x).continuous).smul continuous_const).continuousAt
    | succ n ih =>
      intro F _ _ _ w hw hW
      let w' := fun x => (a x).smulRight (w x)
      have hw' : Continuous w' := (ContinuousLinearMap.smulRightL ℝ E F).continuous₂.comp
        (ha.prodMk hw)
      have hW' (j : ℕ) (q₀ : E) (hq : q₀∈U) :
          ∃ δ>0, ball q₀ δ⊆U ∧ ∃ C : ℝ,
            ∀ q∈ball q₀ δ, ∀ x : X, ‖a x‖^j*‖w' x‖*exp (a x q)≤C := by
        obtain ⟨δ,hδ,hδ',C,hC⟩ := hW (j+1) q₀ hq
        refine ⟨δ,hδ,hδ',C,fun q hq x => ?_⟩
        have K : ‖w' x‖≤‖a x‖*‖w x‖ := (ContinuousLinearMap.norm_smulRight_apply ..).le
        calc
          _ ≤ ‖a x‖^j*(‖a x‖*‖w x‖)*exp (a x q) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K (pow_nonneg (norm_nonneg _) _)) (exp_nonneg _)
          _ = ‖a x‖^(j+1)*‖w x‖*exp (a x q) := by rw [pow_succ]; ring
          _ ≤ _ := hC q hq x
      have hDer (q₀ : E) (hq₀ : q₀∈U) :
          HasFDerivAt (fun q => ∫ x, wrappedLaplaceIntegrand a w q x ∂μ)
            (∫ x, wrappedLaplaceIntegrand a w' q₀ x ∂μ) q₀ := by
        obtain ⟨δ,hδ,_,C,hC⟩ := hW 0 q₀ hq₀
        obtain ⟨δ',hδ',_,C',hC'⟩ := hW' 0 q₀ hq₀
        apply hasFDerivAt_integral_of_dominated_of_fderiv_le
          (bound:=fun _ => C') (F':=wrappedLaplaceIntegrand a w') (ball_mem_nhds q₀ hδ')
        · filter_upwards [] with q
          exact (wrapped_laplace_integrand_continuous a w ha hw q).aestronglyMeasurable
        · apply (integrable_const C).mono'
            (wrapped_laplace_integrand_continuous a w ha hw q₀).aestronglyMeasurable
          filter_upwards [] with x
          have H := hC q₀ (mem_ball_self hδ) x
          simpa only [pow_zero,one_mul,mul_one,wrappedLaplaceIntegrand,norm_smul,Real.norm_eq_abs,
            abs_of_nonneg (exp_nonneg _),mul_comm] using H
        · exact (wrapped_laplace_integrand_continuous a w' ha hw' q₀).aestronglyMeasurable
        · filter_upwards [] with x q hq
          have H := hC' q hq x
          simpa only [pow_zero,one_mul,mul_one,wrappedLaplaceIntegrand,norm_smul,Real.norm_eq_abs,
            abs_of_nonneg (exp_nonneg _),mul_comm] using H
        · exact integrable_const _
        · filter_upwards [] with x q _
          change HasFDerivAt (fun z => exp (a x z) • w x) (exp (a x q) • w' x) q
          have H := ((a x).hasFDerivAt (x:=q) |>.exp).smul_const (w x)
          refine H.congr_fderiv ?_
          ext v
          simp only [w',smul_apply,ContinuousLinearMap.smulRight_apply,
            smul_eq_mul,mul_smul]
      rw [show ((n+1:ℕ):WithTop ℕ∞)=(n:WithTop ℕ∞)+1 by push_cast; ring,
        contDiffOn_succ_iff_fderiv_of_isOpen hU]
      refine ⟨fun q hq => (hDer q hq).differentiableAt.differentiableWithinAt,fun h => by simp at h,?_⟩
      exact (ih w' hw' hW').congr (fun q hq => (hDer q hq).fderiv)
  exact contDiffOn_infty.2 (fun j => H j w hw hd)

end
end DiffusionLower.Revision20261203
