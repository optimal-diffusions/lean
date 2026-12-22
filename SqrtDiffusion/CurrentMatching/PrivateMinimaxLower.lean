import SqrtDiffusion.CurrentMatching.Minimax

/-! A true stopped private lower bound transfers to the identical public
minimax class without changing its accuracy or cost suprema. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching.KernelCompiler

 theorem queryComplexity_lower_of_private {d : ℕ} {D δ esc ε : ℝ}
    (hε : 0 ≤ ε) (S : Set (Input d D δ esc)) (q : ℝ≥0∞)
    (hLower : ∀ A : Algorithm Tape (PositiveQuery d) (Euc d) (Euc d),
      positiveTerminatesOn A tapeLaw S → positiveSquaredHellingerOn A tapeLaw S ≤ ε^2 →
      q ≤ positiveCountOn A tapeLaw S) : q ≤ queryComplexity ε S := by
  apply le_queryComplexity S
  intro K hK
  let := K.property
  obtain ⟨A,hA⟩ := exists_positive_realization K.val
  obtain ⟨hcount,hterm,hrisks⟩ := hA D δ esc S
  obtain ⟨hout,_,_⟩ := hrisks hK.terminates
  have hH : positiveSquaredHellingerOn A tapeLaw S ≤ ε^2 := by
    apply Real.iSup_le _ (sq_nonneg ε)
    intro I
    have h := hK.accuracy I
    let := output_probability K.val I.val (hK.terminates I)
    have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) hε).mpr h
    rw [Real.sq_sqrt (squaredHellinger_nonneg _ _)] at hs
    simpa only [hout I] using hs
  exact (hLower A (hterm.mpr hK.terminates) hH).trans_eq hcount

end DiffusionLower.CurrentManuscript.PublicPolicy
