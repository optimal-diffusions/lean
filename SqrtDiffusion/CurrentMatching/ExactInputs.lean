import SqrtDiffusion.CurrentMatching.ExactNativeOracle
import DiffusionLower.CurrentManuscript.SharpSpatial
import DiffusionLower.CurrentManuscript.Classes

/-! Actual repeated exact-score witnesses satisfy the literal all-time
score promise and both spatial bounds, with the advertised support radius. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
variable {M n J : ℕ} [NeZero J] {B δ esc : ℝ}

omit [NeZero J] in
theorem repeated_prior_norm_sq (hM : 0<M) (hB : 0<B) (hδ : 0<δ)
    (zPlus zMinus : Fin M → Euc n)
    (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) :
    let _ := signedPair_probability hM zPlus zMinus hB u.ofLp hu
    ∀ᵐ x ∂prior (signedPairPrior zPlus zMinus B u.ofLp) J, ‖x‖^2≤δ*dim n J := by
  intro _
  have hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤(Real.sqrt (δ*n))^2 := by
    simp only [Real.sq_sqrt (by positivity : 0≤δ*n),hNorm,le_refl,implies_true]
  have hp := norm_sq_prior _ (signed_prior_norm_sq hM hB u hu zPlus zMinus hZ) J
  have he : (J:ℝ)*(Real.sqrt (δ*n))^2 = δ*dim n J := by
    rw [Real.sq_sqrt (by positivity : 0≤δ*n),dim_eq]
    push_cast
    ring
  simpa only [he] using hp

def exactInput (hd : 1≤dim n J) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc n)
    (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) : Input (dim n J) (dim n J) δ esc := by
  let P := prior (signedPairPrior zPlus zMinus B u.ofLp) J
  let f := oracle (J:=J) zPlus zMinus B u
  let := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  have hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤(Real.sqrt (δ*n))^2 := by
    simp only [Real.sq_sqrt (by positivity : 0≤δ*n),hNorm,le_refl,implies_true]
  have hf := oracle_actual (J:=J) hM hB u hu zPlus zMinus hZ
  refine ⟨P,Field.ofPositive f,⟨inferInstance,?_,Channel.intrinsicDimension_le_dimension hd δ P.support⟩,?_⟩
  · have hp := repeated_prior_norm_sq (J:=J) hM hB hδ zPlus zMinus hNorm u hu
    calc
      _ ≤ ∫⁻ _x : Euc (dim n J), ENNReal.ofReal (δ*dim n J) ∂P :=
        lintegral_mono_ae (hp.mono fun _ h => ENNReal.ofReal_le_ofReal h)
      _ = ENNReal.ofReal (δ*dim n J) := by simp
      _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Nat.cast_nonneg (α:=ℝ) (dim n J)])
  · apply IsAdmissibleField.ofPositive hδ (measurable_oracle zPlus zMinus B u)
    intro t ht
    simp [hf,P]

theorem exactInput_positive (hd : 1≤dim n J) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc n)
    (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) :
    (exactInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu).positiveOracle = oracle zPlus zMinus B u := by
  funext q
  change (Field.ofPositive (oracle (J:=J) zPlus zMinus B u)).onQueries q.val = _
  exact Field.ofPositive_apply _ q

end SqrtDiffusion.CurrentMatching.ExactProduct
