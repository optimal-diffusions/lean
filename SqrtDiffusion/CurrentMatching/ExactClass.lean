import SqrtDiffusion.CurrentMatching.ExactSupport
import SqrtDiffusion.CurrentMatching.ExactPadding
import DiffusionLower.CurrentManuscript.Dilation

/-! The exact-score preprocessing class means equality at every spatial
point and every positive variance; it is not an a.e. score-error promise. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactModel
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript

def EverywhereExact {d : ℕ} {D δ esc : ℝ} (I : Input d D δ esc) : Prop :=
  ∀ t, 0<t → ∀ x, I.field t x = exactScore I.prior t x

def exactBothClass (d : ℕ) (D δ esc C : ℝ) : Set (Input d D δ esc) :=
  {I | EverywhereExact I ∧ AllTimePairedLipschitz d δ C (exactScore I.prior) I.field}

theorem exactBothClass_subset_allTimeBoth (d : ℕ) (D δ esc C : ℝ) :
    exactBothClass d D δ esc C ⊆ allTimeBothScoresClass d D δ esc C := by
  intro I hI
  refine ⟨?_,hI.2⟩
  intro t ht
  simp only [hI.1 t ht,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),ENNReal.ofReal_zero,
    lintegral_zero,mul_zero,zero_le]

theorem exactInput_mem {M n J : ℕ} [NeZero J] {B δ esc C : ℝ}
    (hd : 1≤ExactProduct.dim n J) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc n) (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) (hC : 1≤C) :
    ExactProduct.exactInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu ∈
      exactBothClass (ExactProduct.dim n J) (ExactProduct.dim n J) δ esc C :=
  ⟨fun _ ht x => ExactProduct.exactInput_field hd hM hB hδ hδ1 zPlus zMinus hNorm u hu ht x,
    (ExactProduct.exactInput_both hd hM hB hδ hδ1 zPlus zMinus hNorm u hu hC).2⟩

theorem pad_everywhereExact {m p : ℕ} {esc : ℝ} (hm : 0<m) (I : Input m m 1 esc)
    (hI : EverywhereExact I) : EverywhereExact (originalPadUnitInput (p:=p) hm (ExactPadding.asPaddable (p:=p) I)) := by
  intro t ht x
  change Dense.embeddedField (originalPadDim m p) 1 I.field t x =
    exactScore (Dense.embeddedPrior (originalPadDim m p) 1 I.prior) t x
  rw [Dense.exactScore_embeddedPrior (originalPadDim m p) zero_lt_one ht I.prior
    (ExactPadding.asPaddable (p:=p) I).memLp]
  simp only [Dense.embeddedField,ite_eq_left ht,Dense.localVariance,Dense.localPoint,
    one_pow,div_one,inv_one,one_smul]
  rw [hI t ht]

theorem pad_exactBoth {m p : ℕ} {esc C : ℝ} (hm : 0<m) (I : Input m m 1 esc)
    (hFit : RevisedPadding.fitsBall I) (hC : 1≤C) (hI : I∈exactBothClass m m 1 esc C) :
    originalPadUnitInput (p:=p) hm (ExactPadding.asPaddable (p:=p) I) ∈
      exactBothClass (m+p) ((m+p:ℕ):ℝ) 1 esc C :=
  ⟨pad_everywhereExact hm I hI.1,
    (ExactPadding.pad_allTimeBoth hm I hFit hC ((exactBothClass_subset_allTimeBoth _ _ _ _ _) hI)).2⟩

theorem dilation_everywhereExact {d : ℕ} {δ esc : ℝ} (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (I : Input d d 1 esc) (hI : EverywhereExact I) : EverywhereExact (unitDilationInput hd hδ hδ1 I) := by
  intro t ht x
  change Cloud.dilateField (Real.sqrt δ) I.field t x = exactScore (Cloud.dilate (Real.sqrt δ) I.prior) t x
  rw [Cloud.dilateField,Cloud.exactScore_dilate (Real.sqrt_pos.mpr hδ) ht,
    hI _ (div_pos ht (sq_pos_of_pos (Real.sqrt_pos.mpr hδ)))]

theorem dilation_exactBoth {d : ℕ} {δ esc C : ℝ} (hd : 1≤d) (hδ : 0<δ) (hδ1 : δ≤1)
    (I : Input d d 1 esc) (hI : I∈exactBothClass d d 1 esc C) :
    unitDilationInput hd hδ hδ1 I ∈ exactBothClass d d δ esc C :=
  ⟨dilation_everywhereExact hd hδ hδ1 I hI.1,
    (unitDilationInput_allTimeBoth hd hδ hδ1 I ((exactBothClass_subset_allTimeBoth _ _ _ _ _) hI)).2⟩

end SqrtDiffusion.CurrentMatching.ExactModel
