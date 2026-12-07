import DiffusionLower.Ambiguity.RevisedCommonRisk
import DiffusionLower.Ambiguity.RevisedCommonFieldRegular
import DiffusionLower.Ambiguity.Geometry

/-! Actual two-atom inputs: second moment, intrinsic dimension one, fixed field, and (2.3). -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.Ambiguity.Revised

variable {d : ℕ} {D δ esc : ℝ}

theorem finiteMixture_support_subset {ι : Type*} [Fintype ι] (P : FiniteMixture ι d) :
    P.prior.support ⊆ Set.range P.atom := by
  classical
  apply Measure.support_subset_of_isClosed (Set.finite_range _).isClosed
  rw [mem_ae_iff]
  simp only [FiniteMixture.prior,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [Measure.dirac_apply' _ ((Set.finite_range _).measurableSet.compl)]
  simp

theorem twoAtoms_support_encard_le (hd : 0 < d) {β a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    (twoAtoms hd β a hβ hβ1).prior.support.encard ≤ (2:ℕ) := by
  let P := twoAtoms hd β a hβ hβ1
  calc
    _ ≤ (Set.range P.atom).encard := Set.encard_le_encard (finiteMixture_support_subset P)
    _ ≤ (Fintype.card Bool:ℕ) := by
      simpa only [Set.image_univ,Set.encard_univ,ENat.card_eq_coe_fintype_card] using
        Set.encard_image_le P.atom Set.univ
    _ = _ := by simp

theorem intrinsic_le_one_twoAtoms (hd : 0 < d) {β a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) :
    SqrtDiffusion.Channel.intrinsicDimension d δ (twoAtoms hd β a hβ hβ1).prior.support ≤ 1 := by
  let P := twoAtoms hd β a hβ hβ1
  have hEnc := twoAtoms_support_encard_le hd (a:=a) hβ hβ1
  have hLog : Real.log (2:ℝ) ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).2 (by linarith only [Real.add_one_le_exp (1:ℝ)])
  exact intrinsic_le_of_encard_le hδ
    (Measure.nonempty_support (μ:=P.prior) (NeZero.ne _)) hEnc le_rfl (by exact_mod_cast hLog)

/-- The exact physical C/δ witness class; it embeds in both the ambient
and the genuine intrinsic smooth classes, which use different cap multipliers. -/
def commonApproxScoreClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | IsSmoothField d I.field ∧ SpatialLipschitzOn δ (C/δ) I.field}

theorem commonApproxScoreClass_subset_ambient (hd : 0 < d) {C : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    commonApproxScoreClass d D δ esc C ⊆ revisedApproxScoreClass d D δ esc C := by
  intro I hI
  refine ⟨hI.1,?_⟩
  intro t ht x y
  apply (hI.2 t ht x y).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply div_le_div_of_nonneg_right _ hδ.le
  have h : (1:ℝ) ≤ d := by exact_mod_cast hd
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h hC

def commonClassCoefficient (M : ℝ) : ℝ := 1048579+2*M

theorem commonClassCoefficient_pos {M : ℝ} (hM : 0 ≤ M) : 0 < commonClassCoefficient M := by
  unfold commonClassCoefficient
  positivity

def twoAtomInput (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ)
    {β a M : ℝ} (hβ : 0 < β) (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (ha : a ∈ Set.Icc (anchor d β) ((1+relativeWidth β)*anchor d β))
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M)
    (herr : commonRiskConstant M*β ≤ esc^2) : Input d D δ esc where
  prior := (twoAtoms hd β a hβ.le hβ1).prior
  field := twoAtomCommonField hd hβ.le hβ1
  prior_ok :=
    let P := isAdmissiblePrior_twoAtoms (δ:=δ) hd hβ.le hβ1
      (location_secondMoment hd hβ hβcap ha)
    ⟨P.isProbability,P.second_moment,(intrinsic_le_one_twoAtoms hd hβ.le hβ1 hδ).trans hD⟩
  field_ok :=
    ⟨measurable_twoAtomCommonField hd hβ.le hβ1, fun _ ht =>
      (common_score_lintegral hd hβ hβcap hβ1 ha (hδ.trans_le ht) hM hχ).trans
        (ENNReal.ofReal_le_ofReal herr)⟩

theorem twoAtomInput_mem_approxClass (hd : 0 < d) (hD : 1 ≤ D) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {β a M C : ℝ} (hβ : 0 < β) (hβcap : β ≤ betaCap) (hβ1 : β ≤ 1)
    (ha : a ∈ Set.Icc (anchor d β) ((1+relativeWidth β)*anchor d β))
    (hM : 0 ≤ M) (hχ : ∀ z, |deriv Dense.cutoff z| ≤ M)
    (herr : commonRiskConstant M*β ≤ esc^2) (hC : commonClassCoefficient M ≤ C) :
    twoAtomInput hd hD hδ hβ hβcap hβ1 ha hM hχ herr ∈ commonApproxScoreClass d D δ esc C := by
  refine ⟨smooth_twoAtomCommonField hd hβ.le hβ1,?_⟩
  intro t ht x y
  have h := commonField_uniform_spatial hd hβ hβcap hβ1 hδ hδ1 hM hχ t ht x y
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact div_le_div_of_nonneg_right hC hδ.le

end DiffusionLower.Ambiguity.Revised
