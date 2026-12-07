import SqrtDiffusion.Algorithm.Execution.CorrectorGuideEquation

/-! # The unlagged guide on a possibly degenerate local interval

`correctorGuide_self` and `correctorGuide_integralEquation` of
`CorrectorGuideEquation` both require `0 < h`, through
`correctorStoredEval_self` and `directCoarseStartup_pos`.  Every call site that
would consume them -- the physical equation of `CorrectorPhysicalEquation` and the
two raw reverse-path constructions of `CorrectorV3GuideConjugacy` -- carries only
`0 ≤ h`, whereas the retarded guide they replace satisfies
`retardedGuide_zero` and `retardedGuide_integralEquation` with no hypothesis on `h`
at all.

This module removes the gap.  On `h = 0` the only elapsed time in `Icc 0 h` is `0`,
the coarse panel endpoints all collapse to `s`, and the stored correction therefore
vanishes at the starting time, so both facts reduce to `directEulerCurve_self`.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set Predictor
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s : ℝ) {h : ℝ} (eta : ℝ)

/-- The stored predictor curve returns its starting value on a possibly degenerate
interval.  This is `correctorStoredEval_self` with `0 < h` relaxed to `0 ≤ h`. -/
theorem correctorStoredEval_self_of_nonneg (hh : 0 ≤ h) (z m : E)
    (stored : CorrectorStored J ι) :
    correctorStoredEval hJ s h z m stored s = z := by
  rcases hh.lt_or_eq with hpos | h0
  · exact correctorStoredEval_self hJ s hpos z m stored
  · subst h0
    rcases stored with v | v
    · exact fineStoredEval_self hJ s 0 z m v
    · change coarseStoredEval hJ s 0 z m v s = z
      cases v with
      | none => simp [coarseStoredEval]
      | some values =>
        have hmono : Monotone (directCoarseEndpoint J s 0) := by
          intro i j _
          simp [directCoarseEndpoint, directCoarseStartup]
        have hle : s ≤ directCoarseEndpoint J s 0 0 := by
          simp [directCoarseEndpoint, directCoarseStartup]
        have hzero : directCoarseNodalIntegral hJ s 0 values s = 0 :=
          piecewisePrimitive_of_le _ hmono _ hle
        simp [coarseStoredEval, hzero]

/-- The unlagged guide starts at `z` on a possibly degenerate interval.
This is `correctorGuide_self` with `0 < h` relaxed to `0 ≤ h`. -/
theorem correctorGuide_self_of_nonneg (hh : 0 ≤ h) (z m : E)
    (stored : CorrectorStored J ι) :
    correctorGuide hJ s h eta z m stored s = z := by
  simp [correctorGuide, correctorStoredEval_self_of_nonneg hJ s hh]

/-- Closed integral equation of the unlagged guide on a possibly degenerate interval,
in elapsed time.  This is `correctorGuide_integralEquation` with `0 < h` relaxed to
`0 ≤ h`; the time restriction `t ∈ Icc 0 h` is unchanged. -/
theorem correctorGuide_integralEquation_of_nonneg (hh : 0 ≤ h) (heta : 0 < eta)
    (z m : E) (stored : CorrectorStored J ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    correctorGuide hJ s h eta z m stored (s + t) = z +
      ∫ v in (0 : ℝ)..t, ((1 + eta) • correctorGuidingMean hJ s h eta z m stored (s + v) -
        eta • correctorGuide hJ s h eta z m stored (s + v)) := by
  rcases hh.lt_or_eq with hpos | h0
  · exact correctorGuide_integralEquation hJ s h eta hpos heta z m stored ht
  · subst h0
    obtain rfl : t = 0 := le_antisymm ht.2 ht.1
    simp [correctorGuide_self_of_nonneg hJ s eta le_rfl]

/-- The same integral equation written in physical time, with `0 ≤ h`. -/
theorem correctorGuide_integralEquation_physical_of_nonneg (hh : 0 ≤ h) (heta : 0 < eta)
    (z m : E) (stored : CorrectorStored J ι) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    correctorGuide hJ s h eta z m stored u = z +
      ∫ v in (0 : ℝ)..(u - s), ((1 + eta) • correctorGuidingMean hJ s h eta z m stored (s + v) -
        eta • correctorGuide hJ s h eta z m stored (s + v)) := by
  have ht : u - s ∈ Icc (0 : ℝ) h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have := correctorGuide_integralEquation_of_nonneg hJ s eta hh heta z m stored ht
  rwa [show s + (u - s) = u by ring] at this

end SqrtDiffusion.Algorithm.Execution
