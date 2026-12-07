import SqrtDiffusion.Probability.RareMixture
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # The entropy variational inequality `KL(P‖S) ≤ 2 KL(P‖S₀) + D₂(S₀‖S)`
(`top_down_proof.tex`, proof of `prop:auxiliary-kl`)

`docs/implementation/V3-kl.md`.

For probability laws `P ≪ S₀ ≪ S` with `∫ (dS₀/dS)² dS ≤ e^ε` (that is, the Rényi divergence of order
two `D₂(S₀‖S) = log ∫ (dS₀/dS)² dS` is at most `ε`) and `KL(P‖S₀) ≤ κ < ∞`,
```
KL(P‖S) ≤ 2 κ + ε .
```
The document derives this from the entropy variational inequality (Donsker–Varadhan).  Here it is
proved directly, from the pointwise inequality `log y ≤ y/Z − 1 + log Z` applied to
`y = (dS₀/dS)(dS₀/dP)` and the bound `∫ (dS₀/dS)(dS₀/dP) dP ≤ ∫ (dS₀/dS) dS₀ = Z`
(`P.withDensity (dS₀/dP) ≤ S₀`); the same pointwise bound is also the upper bound that makes the
log-likelihood ratio `llr P S` integrable, so that `KL(P‖S)` is finite.
-/

noncomputable section
open MeasureTheory InformationTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

variable {α : Type*} [MeasurableSpace α]

/-- `∫ (dS₀/dS)² dS = ∫ (dS₀/dS) dS₀`. -/
theorem lintegral_rnDeriv_sq_eq (S0 S : Measure α) [IsFiniteMeasure S0] [IsFiniteMeasure S]
    (h : S0 ≪ S) :
    ∫⁻ x, (S0.rnDeriv S x) ^ 2 ∂S = ∫⁻ x, S0.rnDeriv S x ∂S0 := by
  have hm := Measure.measurable_rnDeriv S0 S
  calc ∫⁻ x, (S0.rnDeriv S x) ^ 2 ∂S = ∫⁻ x, S0.rnDeriv S x * S0.rnDeriv S x ∂S := by
        simp only [pow_two]
    _ = ∫⁻ x, S0.rnDeriv S x ∂(S.withDensity (S0.rnDeriv S)) :=
        (lintegral_withDensity_eq_lintegral_mul S hm hm).symm
    _ = ∫⁻ x, S0.rnDeriv S x ∂S0 := by rw [Measure.withDensity_rnDeriv_eq S0 S h]

/-- The chain `P ≪ S₀ ≪ S` bounds `KL(P‖S)` by `2 KL(P‖S₀) + D₂(S₀‖S)`. -/
theorem klDiv_le_two_mul_add_of_rnSquare_le
    (P S0 S : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure S0]
    [IsProbabilityMeasure S] (κ ε : ℝ)
    (hPS0 : klDiv P S0 ≠ ∞) (hκ : (klDiv P S0).toReal ≤ κ)
    (hS0S : S0 ≪ S) (hD2 : ∫⁻ x, (S0.rnDeriv S x) ^ 2 ∂S ≤ ENNReal.ofReal (Real.exp ε)) :
    klDiv P S ≤ ENNReal.ofReal (2 * κ + ε) := by
  obtain ⟨hPS0ac, hi0⟩ := klDiv_ne_top_iff.mp hPS0
  have hPS : P ≪ S := hPS0ac.trans hS0S
  set Zenn : ℝ≥0∞ := ∫⁻ x, S0.rnDeriv S x ∂S0 with hZenn
  have hZeq : ∫⁻ x, (S0.rnDeriv S x) ^ 2 ∂S = Zenn := lintegral_rnDeriv_sq_eq S0 S hS0S
  have hZtop : Zenn ≠ ∞ := by
    rw [← hZeq]; exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hD2
  set Z : ℝ := Zenn.toReal with hZdef
  have hZpos : 0 < Z := by
    rw [hZdef]
    apply ENNReal.toReal_pos _ hZtop
    rw [hZenn]
    intro h0
    have hr0 := (lintegral_eq_zero_iff (Measure.measurable_rnDeriv S0 S)).mp h0
    have hpos := Measure.rnDeriv_pos hS0S
    have : ∀ᵐ x ∂S0, False := by
      filter_upwards [hr0, hpos] with x h1 h2
      simp only [Pi.zero_apply] at h1
      exact absurd h1 h2.ne'
    have := (ae_iff.mp this)
    simp at this
  have hZle : Z ≤ Real.exp ε := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hZeq ▸ hD2)
    rwa [ENNReal.toReal_ofReal (Real.exp_pos ε).le] at this
  have hlogZ : Real.log Z ≤ ε := by
    calc Real.log Z ≤ Real.log (Real.exp ε) := Real.log_le_log hZpos hZle
      _ = ε := Real.log_exp ε
  -- notation for the three densities
  let r : α → ℝ≥0∞ := S0.rnDeriv S
  let a : α → ℝ≥0∞ := S0.rnDeriv P
  have hr : Measurable r := Measure.measurable_rnDeriv S0 S
  have ha : Measurable a := Measure.measurable_rnDeriv S0 P
  -- ∫ r a dP ≤ Z
  have hra_le : ∫⁻ x, r x * a x ∂P ≤ Zenn := by
    calc ∫⁻ x, r x * a x ∂P = ∫⁻ x, (a * r) x ∂P :=
          lintegral_congr fun x => mul_comm _ _
      _ = ∫⁻ x, r x ∂(P.withDensity a) :=
          (lintegral_withDensity_eq_lintegral_mul P ha hr).symm
      _ ≤ ∫⁻ x, r x ∂S0 := lintegral_mono' (Measure.withDensity_rnDeriv_le S0 P) le_rfl
      _ = Zenn := rfl
  have hra_int : Integrable (fun x => (r x).toReal * (a x).toReal) P := by
    have := integrable_toReal_of_lintegral_ne_top (hr.mul ha).aemeasurable
      (ne_top_of_le_ne_top hZtop hra_le)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [ENNReal.toReal_mul]
  have hae : ∀ᵐ x ∂P, r x * a x < ∞ :=
    ae_lt_top (hr.mul ha) (ne_top_of_le_ne_top hZtop hra_le)
  have hra_real : ∫ x, (r x).toReal * (a x).toReal ∂P ≤ Z := by
    have h1 := ENNReal.toReal_mono hZtop hra_le
    have h2 : ∫ x, (r x * a x).toReal ∂P = (∫⁻ x, r x * a x ∂P).toReal :=
      integral_toReal (hr.mul ha).aemeasurable hae
    simp only [ENNReal.toReal_mul] at h2
    rw [h2]
    exact h1
  -- almost-everywhere facts under `P`
  have hg_pos : ∀ᵐ x ∂P, 0 < P.rnDeriv S0 x := Measure.rnDeriv_pos hPS0ac
  have hg_lt : ∀ᵐ x ∂P, P.rnDeriv S0 x < ∞ := hPS0ac.ae_le (Measure.rnDeriv_lt_top P S0)
  have hr_pos : ∀ᵐ x ∂P, 0 < r x := hPS0ac.ae_le (Measure.rnDeriv_pos hS0S)
  have hr_lt : ∀ᵐ x ∂P, r x < ∞ := hPS.ae_le (Measure.rnDeriv_lt_top S0 S)
  have hinv : ∀ᵐ x ∂P, (P.rnDeriv S0 x)⁻¹ = a x := Measure.inv_rnDeriv hPS0ac
  have hchain0 : ∀ᵐ x ∂P, (P.rnDeriv S0 * S0.rnDeriv S) x = P.rnDeriv S x :=
    hPS.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := S) hPS0ac)
  have hchain : ∀ᵐ x ∂P, P.rnDeriv S x = P.rnDeriv S0 x * r x :=
    hchain0.mono fun x hx => hx.symm
  have hpoint : llr P S ≤ᵐ[P] fun x => 2 * llr P S0 x + (Real.log Z - 1) +
      (r x).toReal * (a x).toReal / Z := by
    filter_upwards [hg_pos, hg_lt, hr_pos, hr_lt, hinv, hchain] with x h1 h2 h3 h4 h5 h6
    have hgp : 0 < (P.rnDeriv S0 x).toReal := ENNReal.toReal_pos h1.ne' h2.ne
    have hrp : 0 < (r x).toReal := ENNReal.toReal_pos h3.ne' h4.ne
    have hap : (a x).toReal = ((P.rnDeriv S0 x).toReal)⁻¹ := by
      rw [← h5, ENNReal.toReal_inv]
    have hllr : llr P S x = Real.log (P.rnDeriv S0 x).toReal + Real.log (r x).toReal := by
      change Real.log (P.rnDeriv S x).toReal = _
      rw [h6, ENNReal.toReal_mul, Real.log_mul hgp.ne' hrp.ne']
    have hllr0 : llr P S0 x = Real.log (P.rnDeriv S0 x).toReal := rfl
    have hyp : 0 < (r x).toReal * (a x).toReal := by
      rw [hap]; positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hyp hZpos)
    rw [Real.log_div hyp.ne' hZpos.ne', Real.log_mul hrp.ne' (by rw [hap]; positivity), hap,
      Real.log_inv] at hlog
    rw [hllr, hllr0, hap]
    linarith
  have hU_int : Integrable (fun x => 2 * llr P S0 x + (Real.log Z - 1) +
      (r x).toReal * (a x).toReal / Z) P :=
    ((hi0.const_mul 2).add (integrable_const _)).add (hra_int.div_const Z)
  have hiS : Integrable (llr P S) P :=
    integrable_of_le_of_le (measurable_llr _ _).aestronglyMeasurable
      (SqrtDiffusion.Probability.one_sub_rnDeriv_le_llr P S hPS) hpoint
      ((integrable_const 1).sub (Measure.integrable_toReal_rnDeriv (μ := S) (ν := P))) hU_int
  have hint : ∫ x, llr P S x ∂P ≤ 2 * κ + ε := by
    have h1 := integral_mono_ae hiS hU_int hpoint
    have h2 : ∫ x, (2 * llr P S0 x + (Real.log Z - 1) + (r x).toReal * (a x).toReal / Z) ∂P =
        2 * ∫ x, llr P S0 x ∂P + (Real.log Z - 1) +
          (∫ x, (r x).toReal * (a x).toReal ∂P) / Z := by
      have e1 := integral_add
        (f := fun x => 2 * llr P S0 x + (Real.log Z - 1))
        (g := fun x => (r x).toReal * (a x).toReal / Z) (μ := P)
        ((hi0.const_mul 2).add (integrable_const (Real.log Z - 1))) (hra_int.div_const Z)
      have e2 := integral_add
        (f := fun x => 2 * llr P S0 x) (g := fun _ => Real.log Z - 1) (μ := P)
        (hi0.const_mul 2) (integrable_const (Real.log Z - 1))
      rw [e1, e2, integral_const_mul, integral_div]
      simp only [integral_const, probReal_univ, one_smul]
    have h3 : ∫ x, llr P S0 x ∂P = (klDiv P S0).toReal := by
      rw [toReal_klDiv hPS0ac hi0]; simp
    have h4 : (∫ x, (r x).toReal * (a x).toReal ∂P) / Z ≤ 1 := by
      rw [div_le_one hZpos]; exact hra_real
    rw [h2, h3] at h1
    linarith
  rw [klDiv_of_ac_of_integrable hPS hiS]
  simp only [probReal_univ, add_sub_cancel_right]
  exact ENNReal.ofReal_le_ofReal hint

end SqrtDiffusion.Algorithm.V3KL
