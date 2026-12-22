import DiffusionLower.Revision20261203.PreprocessingSineManuscriptEndpoint
import DiffusionLower.CurrentManuscript.Classes

/-! The actual frequency witnesses satisfy the current normalized
pointwise promise at every positive variance, with genuine C/t regularity. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
namespace SqrtDiffusion.CurrentMatching.VariancePreprocessing
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript

theorem sine_input_allTime_pointwise {r : ℕ} {δ esc : ℝ} (hδ : 0<δ) (he : 0<esc) (he1 : esc≤1)
    (X : SineBooks r (sinePaperK r esc δ)) :
    sinePaperInput hδ he he1 X ∈ allTimePointwiseClass (r+1) ((r+1:ℕ):ℝ) δ esc := by
  intro t ht x
  exact sinePaper_true_score_calibrated he he1 X ht x

theorem sine_input_allTime_both {r : ℕ} {δ esc : ℝ} (hδ : 0<δ) (he : 0<esc) (he1 : esc≤1)
    (X : SineBooks r (sinePaperK r esc δ)) :
    sinePaperInput hδ he he1 X ∈ allTimePointwiseBothScoresClass (r+1) ((r+1:ℕ):ℝ) δ esc 45 := by
  let I := sinePaperInput hδ he he1 X
  have hp : AllTimePointwiseScore I := sine_input_allTime_pointwise hδ he he1 X
  have hreg := sinePaper_admitted_joint_pointwise_and_spatial hδ he he1 X
  refine ⟨hp,allTimePointwise_implies_scoreError I he.le hp,?_⟩
  intro t ht x y
  have hdim : (1:ℝ)≤(r+1:ℕ) := by exact_mod_cast (Nat.succ_pos r)
  have hbase : (45:ℝ)/t ≤ 45*(((r+1:ℕ):ℝ)/t+((r+1:ℕ):ℝ)*δ/t^2) := by
    have hd := div_le_div_of_nonneg_right hdim ht.le
    have hn : (0:ℝ)≤((r+1:ℕ):ℝ)*δ/t^2 := by positivity
    calc
      45/t = 45*(1/t) := by ring
      _ ≤ 45*(((r+1:ℕ):ℝ)/t+((r+1:ℕ):ℝ)*δ/t^2) :=
        mul_le_mul_of_nonneg_left (hd.trans (le_add_of_nonneg_right hn)) (by norm_num)
  have hfour : (4:ℝ)/t ≤ 45/t := div_le_div_of_nonneg_right (by norm_num) ht.le
  exact ⟨(hreg.2.2.2.2 t ht x y).trans
      (mul_le_mul_of_nonneg_right (hfour.trans hbase) (norm_nonneg _)),
    (hreg.2.2.2.1 t ht x y).trans (mul_le_mul_of_nonneg_right hbase (norm_nonneg _))⟩

end SqrtDiffusion.CurrentMatching.VariancePreprocessing
