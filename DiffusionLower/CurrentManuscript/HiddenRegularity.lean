import DiffusionLower.CurrentManuscript.HiddenSizes
import DiffusionLower.CurrentManuscript.OracleRegularity
import DiffusionLower.Revision20261203.PreprocessingExactCompactSmooth

/-! Joint measurability and positive-variance smoothness of both literal
fields in the hidden-size experiment, with the probability capped at one. -/

noncomputable section
open MeasureTheory

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised

theorem measurable_dyadicHidden_exactScore {d N : ℕ} (hd : 1 ≤ d) :
    Measurable (fun p : DyadicHidden d N × PositiveQuery d =>
      exactScore (mixturePrior p.1.2) p.2.val.1 p.2.val.2) := by
  have hfield (j : Fin N) : Measurable
      (fun p : Cloud d (2 ^ (j : ℕ)) × PositiveQuery d =>
        referenceField d p.2.val.1 p.2.val.2 +
          mixtureCorrection p.1 p.2.val.1 p.2.val.2) := by
    have hq : Measurable (fun p : Cloud d (2 ^ (j : ℕ)) × PositiveQuery d =>
        (p.1, p.2.val)) := measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd)
    exact (((measurable_referenceField hd).comp measurable_snd).add
      (measurable_mixtureCorrection hd (2 ^ (j : ℕ)))).comp hq
  have h := measurable_dyadic_joint
    (fun j (S : Cloud d (2 ^ (j : ℕ))) (q : PositiveQuery d) =>
      referenceField d q.val.1 q.val.2 + mixtureCorrection S q.val.1 q.val.2) hfield
  convert h using 1
  funext p
  exact exactScore_mixturePrior hd (by positivity) p.1.2 p.2.property p.2.val.2

theorem dyadicHidden_exactScore_smooth {d N : ℕ} (hd : 1 ≤ d)
    (h : DyadicHidden d N) : IsSmoothField d (exactScore (mixturePrior h.2)) := by
  let := isProbabilityMeasure_mixturePrior hd (show 0 < 2 ^ (h.1 : ℕ) by positivity) h.2
  exact Revision20261203.exactScore_joint_smooth_of_bounded_prior _
    (ae_norm_mixturePrior_le h.2)

theorem dyadicHiddenOracle_smooth {d N : ℕ} (hd : 1 ≤ d)
    (h : DyadicHidden d N) (esc : ℝ) : IsSmoothField d (dyadicHiddenOracle h esc) :=
  contDiffOn_pointwiseOracle hd (by positivity) h.2 esc

theorem current_hidden_revelation_rate_min {d : ℕ} (hd : 1 ≤ d) {κ t esc : ℝ}
    (hκ : 0 < κ) (ht : 0 < t) (he : 0 < esc) (he1 : esc ≤ 1) (x : Euc d) :
    (dyadicHiddenLaw d (currentSizeCount d κ)).real
      {h | dyadicHiddenOracle h esc t x ≠ referenceField d t x} ≤
      min 1 ((1 + 1024 * (Real.log 2 + 2) / κ) *
        Real.sqrt (currentScoreLog esc / d)) := by
  let := isProbabilityMeasure_dyadicHiddenLaw hd (currentSizeCount_pos d κ)
  exact le_min measureReal_le_one (current_hidden_revelation_rate hd hκ ht he he1 x)

end DiffusionLower.CurrentManuscript
