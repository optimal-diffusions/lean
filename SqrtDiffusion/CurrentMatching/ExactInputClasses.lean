import SqrtDiffusion.CurrentMatching.ExactInputs

/-! The exact witnesses belong to the current all-positive-time classes,
including both spatial bounds with any public constant at least one. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203 DiffusionLower.CurrentManuscript
variable {M n J : ℕ} [NeZero J] {B δ esc : ℝ}

theorem exactInput_field (hd : 1≤dim n J) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc n) (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) {t : ℝ} (ht : 0<t) (x : Euc (dim n J)) :
    (exactInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu).field t x =
      exactScore (prior (signedPairPrior zPlus zMinus B u.ofLp) J) t x := by
  have hZ : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2≤(Real.sqrt (δ*n))^2 := by
    simp only [Real.sq_sqrt (by positivity : 0≤δ*n),hNorm,le_refl,implies_true]
  have hf := oracle_actual (J:=J) hM hB u hu zPlus zMinus hZ
  have hp := Field.ofPositive_apply (oracle (J:=J) zPlus zMinus B u) ⟨(t,x),ht⟩
  change (Field.ofPositive (oracle (J:=J) zPlus zMinus B u)).onQueries (t,x) = _
  exact hp.trans (congrFun hf ⟨(t,x),ht⟩)

theorem exactInput_allTime (hd : 1≤dim n J) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc n) (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) :
    AllTimeScoreError (exactInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu) := by
  intro t ht
  have hx := exactInput_field (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu ht
  change ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal
    (‖(exactInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu).field t x -
      exactScore (prior (signedPairPrior zPlus zMinus B u.ofLp) J) t x‖^2)
      ∂smoothed (prior (signedPairPrior zPlus zMinus B u.ofLp) J) t) ≤ _
  simp only [hx,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ)≠0),ENNReal.ofReal_zero,lintegral_zero,mul_zero,zero_le]

theorem exactInput_both (hd : 1≤dim n J) (hM : 0<M) (hB : 0<B) (hδ : 0<δ) (hδ1 : δ≤1)
    (zPlus zMinus : Fin M → Euc n) (hNorm : ∀ i, ‖signedLabeledCenter zPlus zMinus i‖^2=δ*n)
    (u : Euc M) (hu : ∀ i, |u i|≤B) {C : ℝ} (hC : 1≤C) :
    exactInput (esc:=esc) hd hM hB hδ hδ1 zPlus zMinus hNorm u hu ∈
      allTimeBothScoresClass (dim n J) (dim n J) δ esc C := by
  refine ⟨exactInput_allTime hd hM hB hδ hδ1 zPlus zMinus hNorm u hu,?_⟩
  intro t ht x y
  let P := prior (signedPairPrior zPlus zMinus B u.ofLp) J
  let := signedPair_probability hM zPlus zMinus hB u.ofLp hu
  have hs : ∀ᵐ z ∂P, ‖z‖≤Real.sqrt (δ*dim n J) := by
    have hsq := repeated_prior_norm_sq (J:=J) hM hB hδ zPlus zMinus hNorm u hu
    filter_upwards [hsq] with z hz
    nlinarith [Real.sq_sqrt (by positivity : 0≤δ*dim n J),Real.sqrt_nonneg (δ*dim n J),norm_nonneg z]
  have h := norm_sub_exactPhysicalScore_le_sharp P (Real.sqrt_nonneg _) ht hs x y
  rw [Real.sq_sqrt (by positivity : 0≤δ*dim n J)] at h
  have hdR : (1:ℝ)≤dim n J := by exact_mod_cast hd
  have hcoef : t⁻¹+δ*dim n J/t^2 ≤ C*((dim n J:ℝ)/t+(dim n J:ℝ)*δ/t^2) := by
    have hdiv : t⁻¹≤(dim n J:ℝ)/t := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hdR ht.le
    have hn : 0≤(dim n J:ℝ)/t+(dim n J:ℝ)*δ/t^2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hC hn
    have hfirst : t⁻¹+δ*dim n J/t^2 ≤ (dim n J:ℝ)/t+(dim n J:ℝ)*δ/t^2 := by
      simpa only [mul_comm δ,add_comm] using (add_le_add le_rfl hdiv :
        δ*(dim n J:ℝ)/t^2+t⁻¹ ≤ δ*(dim n J:ℝ)/t^2+(dim n J:ℝ)/t)
    exact hfirst.trans (by simpa only [one_mul] using hm)
  have hbound := h.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg (x-y)))
  refine ⟨hbound,?_⟩
  rw [exactInput_field hd hM hB hδ hδ1 zPlus zMinus hNorm u hu ht,
    exactInput_field hd hM hB hδ hδ1 zPlus zMinus hNorm u hu ht]
  exact hbound

end SqrtDiffusion.CurrentMatching.ExactProduct
