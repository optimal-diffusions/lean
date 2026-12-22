import SqrtDiffusion.CurrentUpper.GuideReference

/-! The general Gaussian reference uses only the source curve's AC property,
uniform mean offset and almost-everywhere velocity defect. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Algorithm SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Oracle

theorem ac_guide_derivative_bound {d : ℕ} {h eps K : ℝ}
    (curve mean : ℝ → E d) (cache : E d)
    (hm : ∀ t∈Icc (0:ℝ) h,‖mean t-Real.exp t • cache‖≤K)
    (hv : ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → ‖intervalACDerivative h curve t-mean t‖≤eps) :
    ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h →
      ‖intervalACDerivative h curve t‖≤eps+K+Real.exp h*‖cache‖ := by
  filter_upwards [hv] with t ht htI
  calc
    ‖intervalACDerivative h curve t‖≤‖intervalACDerivative h curve t-mean t‖+‖mean t‖ :=
      norm_le_norm_sub_add _ _
    _≤eps+(‖mean t-Real.exp t • cache‖+‖Real.exp t • cache‖) :=
      add_le_add (ht htI) (norm_le_norm_sub_add _ _)
    _≤eps+(K+Real.exp h*‖cache‖) := by
      apply add_le_add le_rfl
      apply add_le_add (hm t htI)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr htI.2) (norm_nonneg _)
    _=eps+K+Real.exp h*‖cache‖ := by ring

/-- The same actual reference weak solution and Gaussian marginal are obtained
from every source AC curve; no assumed law or integral representation is added. -/
theorem exists_ac_guide_reference {d : ℕ} {h eta eps K : ℝ}
    (hh : 0≤h) (he0 : 0≤eta) (he1 : eta≤1) (heps : 0≤eps) (hK : 0≤K)
    (curve mean : ℝ → E d) (cache : E d)
    (hAC : AbsolutelyContinuousOnInterval curve 0 h)
    (hm : ∀ t∈Icc (0:ℝ) h,‖mean t-Real.exp t • cache‖≤K)
    (hv : ∀ᵐ t : ℝ,t∈Icc (0:ℝ) h → ‖intervalACDerivative h curve t-mean t‖≤eps) :
    ∃ v : ℝ → E d,∃ hi : Integrable v volume,
      Measurable v ∧ (∀ t,‖v t‖≤eps+K+Real.exp h*‖cache‖) ∧
      v=ᵐ[volume] intervalACDerivative h curve ∧
      IsWeakAdditiveSolution hh eta (curve 0) (fun t y => boundedGuideForce eta cache v t-eta • y)
        (brownianHistoryFiltration hh) ((Measure.dirac ()).prod (vectorPathLaw hh (Fin d)))
        Prod.snd (affineReference hh he0 (boundedGuidePath h eta (curve 0) cache v hi)) ∧
      ∀ t : Icc (0:ℝ) h,
        ((Measure.dirac ()).prod (vectorPathLaw hh (Fin d))).map
          (fun w => affineReference hh he0 (boundedGuidePath h eta (curve 0) cache v hi) w t)=
          (stdGaussian (E d)).map (fun g => estimateQuery (referenceTilt eta t.val)
            (curve (lag eta t.val)) (Real.exp (lag eta t.val) • cache) g) := by
  let M:=eps+K+Real.exp h*‖cache‖
  have hM : 0≤M:=by dsimp [M]; positivity
  obtain ⟨v,hvm,hvi,hvb,hve,hvp,_⟩:=exists_bounded_guide_derivative hh hM curve hAC
    (ac_guide_derivative_bound curve mean cache hm hv)
  refine ⟨v,hvi,hvm,hvb,hve,boundedGuidePath_weak hh he0 hM (curve 0) cache v hvi hvb,?_⟩
  intro t
  have ht : lag eta t.val∈Icc (0:ℝ) h := by
    unfold lag
    constructor
    · exact mul_nonneg (sub_nonneg.mpr he1) t.property.1
    · have H:=mul_le_mul_of_nonneg_right (by linarith only [he0] : 1-eta≤1) t.property.1
      have H' : (1-eta)*t.val≤t.val:=by simpa only [one_mul] using H
      exact H'.trans t.property.2
  rw [boundedGuidePath_query_marginal hh he0 (curve 0) cache v hvi t,← hvp _ ht]

end SqrtDiffusion.CurrentUpper
