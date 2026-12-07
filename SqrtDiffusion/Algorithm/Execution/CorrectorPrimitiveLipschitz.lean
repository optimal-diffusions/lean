import SqrtDiffusion.Algorithm.Execution.CorrectorStoredCertificates
import SqrtDiffusion.Algorithm.Execution.CorrectorDerivative

/-! Two-time control of the literal stored correction, using right derivatives at joins. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Set MeasureTheory Predictor
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (hJ : 2 ≤ J) (s h : ℝ) (hh : 0 < h)
variable (z m : EuclideanSpace ℝ ι) (values : CoarseArray J ι)
include hh

/-- Every nonterminal physical time has the actual selected right derivative. -/
theorem hasDerivWithinAt_coarseStoredEval_selected_right_of_mem {u : ℝ}
    (hu : u ∈ Ico s (s+h)) :
    HasDerivWithinAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredDerivative hJ s h m (some values) u) (Ici u) u := by
  by_cases hs : u < s + directCoarseStartup J h
  · exact (hasDerivAt_coarseStoredEval_startup hJ s hh z m values hs).hasDerivWithinAt
  · obtain ⟨i,hi⟩ := exists_directCoarsePanel_halfOpen hJ s hh
      ⟨le_of_not_gt hs,hu.2⟩
    by_cases he : u = directCoarseEndpoint J s h i.castSucc
    · subst u
      exact hasDerivWithinAt_coarseStoredEval_selected_right hJ s hh z m values i
    · exact (hasDerivAt_coarseStoredEval_panel hJ s hh z m values i
        ⟨lt_of_le_of_ne hi.1 (Ne.symm he),hi.2⟩).hasDerivWithinAt

/-- The actual primitive is Omega-Lipschitz between any ordered physical times. -/
theorem coarseStoredCorrection_lipschitz {M u v : ℝ}
    (hu : u ∈ Icc s (s+h)) (hv : v ∈ Icc s (s+h)) (huv : u ≤ v)
    (hOmega : ∀ᵐ t ∂volume.restrict (Icc s (s+h)),
      ‖coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m‖ ≤ M) :
    ‖(coarseStoredEval hJ s h z m (some values) v - directEulerCurve s z m v) -
      (coarseStoredEval hJ s h z m (some values) u - directEulerCurve s z m u)‖ ≤
      M*(v-u) := by
  have hc : Continuous (coarseStoredEval hJ s h z m (some values)) := by
    exact continuous_correctorStoredEval hJ s h z m (Sum.inr (some values))
  apply norm_image_sub_le_of_norm_deriv_right_le_segment
    (hc.sub (continuous_directEulerCurve s z m)).continuousOn
    (f' := fun t => coarseStoredDerivative hJ s h m (some values) t - Real.exp (t-s) • m)
    (fun t ht => (hasDerivWithinAt_coarseStoredEval_selected_right_of_mem
      hJ s h hh z m values ⟨hu.1.trans ht.1,lt_of_lt_of_le ht.2 hv.2⟩).sub
      (hasDerivAt_directEulerCurve s z m t).hasDerivWithinAt)
    (fun t ht => coarseStoredCorrection_norm_bound hJ s h m values hh
      ⟨hu.1.trans ht.1,ht.2.le.trans hv.2⟩ hOmega) v ⟨huv,le_rfl⟩

end SqrtDiffusion.Algorithm.Execution
