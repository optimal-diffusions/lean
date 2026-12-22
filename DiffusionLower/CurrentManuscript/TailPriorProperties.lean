import DiffusionLower.CurrentManuscript.TailCommonOracle
import DiffusionLower.CurrentManuscript.TailMoments
import DiffusionLower.CurrentManuscript.TailSupport

/-! Exact ambient support and moments of the literal tail construction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace DiffusionLower.CurrentManuscript
open Revision20261203

def tailLine {d : ℕ} (hd : 1 ≤ d) : ℝ →ₗᵢ[ℝ] Euc d :=
  (Dense.padding hd).comp compactScalarCoord.symm.toLinearIsometry

theorem currentTailPrior_eq_map {d : ℕ} (hd : 1 ≤ d) (δ R β w : ℝ) :
    currentTailPrior hd δ R β w=
      (currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w).map (tailLine hd) := by
  unfold currentTailPrior Dense.embeddedPrior compactModelPrior
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp only [Real.sqrt_one,one_mul,one_smul,Function.comp_apply]
  rfl

theorem support_currentTailPrior {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (haR : Real.sqrt δ/4 < R) (hβ : 0 ≤ β) (hβ' : β ≤ 1/4)
    (hw : 1 ≤ w) (hw' : w ≤ 2) :
    (currentTailPrior hd δ R β w).support=tailLine hd '' Icc (Real.sqrt δ/4) R := by
  let μ := currentTailScalarLaw (Real.sqrt δ/4) R (Real.sqrt δ/8) β w
  have hμ : μ.support=Icc (Real.sqrt δ/4) R := support_currentTailScalarLaw
    haR (by positivity) hβ hβ' hw hw'
  have hc : Continuous (tailLine hd) := (tailLine hd).continuous
  rw [currentTailPrior_eq_map]
  apply subset_antisymm
  · have hK : IsClosed (tailLine hd '' Icc (Real.sqrt δ/4) R) := (isCompact_Icc.image hc).isClosed
    apply Measure.support_subset_of_isClosed hK
    apply (ae_map_iff hc.measurable.aemeasurable hK.measurableSet).mpr
    filter_upwards [currentTailScalarLaw_ae_mem (Real.sqrt δ/4) R (Real.sqrt δ/8) β w] with y hy
    exact ⟨y,hy,rfl⟩
  · rintro _ ⟨y,hy,rfl⟩
    rw [Measure.support_eq_forall_isOpen]
    intro U hyU hU
    rw [Measure.map_apply hc.measurable hU.measurableSet]
    have hym : y ∈ μ.support := by rw [hμ]; exact hy
    rw [Measure.support_eq_forall_isOpen] at hym
    exact hym _ hyU (hU.preimage hc)

theorem currentTailPrior_second_moment {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    (∫⁻ y, ENNReal.ofReal (‖y‖^2) ∂currentTailPrior hd δ R β w) ≤ (d:ℝ≥0∞) := by
  rw [currentTailPrior_eq_map,lintegral_map (by fun_prop) (tailLine hd).continuous.measurable]
  simp only [LinearIsometry.norm_map]
  have hh := currentTailScalarLaw_physical_moment (show (1:ℝ) ≤ d by exact_mod_cast hd)
    hδ hδ' hβ hβ' haR hR hJ hw hw'
  simpa only [ENNReal.ofReal_natCast] using hh

theorem currentTailPrior_admissible {d : ℕ} (hd : 1 ≤ d) {δ R β w : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (haR : Real.sqrt δ/4 < R)
    (hβ : 0 < β) (hβ' : β ≤ 1/4) (hR : R ≤ Real.sqrt ((d:ℝ)/(4*β)))
    (hJ : 1 ≤ Real.log (R/(Real.sqrt δ/4))) (hw : 1 ≤ w) (hw' : w ≤ 2) :
    IsAdmissiblePrior d d δ (currentTailPrior hd δ R β w) := by
  let := isProbabilityMeasure_currentTailPrior hd hδ haR hβ.le hβ' hw hw'
  exact ⟨inferInstance,currentTailPrior_second_moment hd hδ hδ' haR hβ hβ' hR hJ hw hw',
    SqrtDiffusion.Channel.intrinsicDimension_le_dimension hd _ _⟩

end DiffusionLower.CurrentManuscript
