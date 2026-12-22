import DiffusionLower.Revision20261203.LogUniformCore
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Integrated log-uniform score energy

Analytic consequences shared by Theorem 4.4 and Lemma 5.2 of the December 3
revision. The likelihood/posterior identities and measurability are explicit
inputs here; the ambient and compact convolution constructions must supply
them. In particular the global derivative integral is proved, not assumed.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace DiffusionLower.Revision20261203

/-- A posterior in [0,1] with a nonnegative derivative has an integrable
derivative on the full real line, with total variation at most one. No limit
or integrability hypothesis is required. -/
theorem integrable_derivative_of_bounded_posterior
    {m mp : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt m (mp x) x)
    (hm0 : ∀ x, 0 ≤ m x) (hm1 : ∀ x, m x ≤ 1)
    (hmp : ∀ x, 0 ≤ mp x) :
    Integrable mp ∧ (∫ x, mp x) ≤ 1 := by
  have hm : Monotone m := monotone_of_hasDerivAt_nonneg hd hmp
  have hAbove : BddAbove (range m) := ⟨1, by
    rintro _ ⟨x, rfl⟩
    exact hm1 x⟩
  have hBelow : BddBelow (range m) := ⟨0, by
    rintro _ ⟨x, rfl⟩
    exact hm0 x⟩
  have hTop := tendsto_atTop_ciSup hm hAbove
  have hBot := tendsto_atBot_ciInf hm hBelow
  have hiRight : IntegrableOn mp (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ => hd x) (fun x _ => hmp x) hTop
  have hdRef (x : ℝ) : HasDerivAt (m ∘ fun y : ℝ => -y) (-mp (-x)) x := by
    simpa using HasDerivAt.scomp x (hd (-x)) (hasDerivAt_neg' x)
  have hRefTop : Tendsto (m ∘ fun x : ℝ => -x) atTop (𝓝 (⨅ y, m y)) :=
    hBot.comp tendsto_neg_atTop_atBot
  have hiRefNeg : IntegrableOn (fun x : ℝ => -mp (-x)) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonpos' (fun x _ => hdRef x)
      (fun x _ => neg_nonpos.mpr (hmp (-x))) hRefTop
  have hiRef : IntegrableOn (fun x : ℝ => mp (-x)) (Ioi (0 : ℝ)) :=
    (integrableOn_fun_neg_iff (f := fun x : ℝ => mp (-x))).1 hiRefNeg
  have hpres := MeasurePreserving.integrableOn_comp_preimage
    (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Homeomorph.neg ℝ).measurableEmbedding (f := mp) (s := Iio (0 : ℝ))
  have hiLeftOpen : IntegrableOn mp (Iio (0 : ℝ)) := hpres.mp (by
    simpa [Function.comp_def] using hiRef)
  have hiLeft : IntegrableOn mp (Iic (0 : ℝ)) :=
    (integrableOn_Iic_iff_integrableOn_Iio (f := mp) (b := (0 : ℝ))).2 hiLeftOpen
  have hi : Integrable mp := by
    simpa only [Iic_union_Ioi, integrableOn_univ] using hiLeft.union hiRight
  refine ⟨hi, ?_⟩
  rw [integral_of_hasDerivAt_of_tendsto hd hi hBot hTop]
  have hu : (⨆ x, m x) ≤ 1 := ciSup_le hm1
  have hl : 0 ≤ (⨅ x, m x) := le_ciInf hm0
  linarith

/-- A measurable nonnegative score-energy density dominated by a multiple of
the posterior derivative is integrable with the stated total bound. -/
theorem integrated_energy_le_posterior_constant
    {m mp f : ℝ → ℝ} {C : ℝ}
    (hd : ∀ x, HasDerivAt m (mp x) x)
    (hm0 : ∀ x, 0 ≤ m x) (hm1 : ∀ x, m x ≤ 1)
    (hmp : ∀ x, 0 ≤ mp x) (hc : 0 ≤ C)
    (hf : AEStronglyMeasurable f volume) (hf0 : ∀ x, 0 ≤ f x)
    (hUpper : ∀ x, f x ≤ C * mp x) :
    Integrable f ∧ (∫ x, f x) ≤ C := by
  obtain ⟨hpi, hpu⟩ := integrable_derivative_of_bounded_posterior hd hm0 hm1 hmp
  have hCi : Integrable (fun x => C * mp x) := hpi.const_mul C
  have hfi := hCi.mono_nonneg hf (Eventually.of_forall hf0) (Eventually.of_forall hUpper)
  refine ⟨hfi, (integral_mono hfi hCi hUpper).trans ?_⟩
  rw [integral_const_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hpu hc

/-- Ambient logistic/convolution construction: if its density identity and
kernel score-difference bound are supplied, the actual changed-mass score
energy is globally bounded by 5 h² b. -/
theorem ambient_changed_mass_integrated_score
    {g m mp gap : ℝ → ℝ} {t b β h : ℝ}
    (ht : 0 < t) (hb : 0 ≤ b) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 3)
    (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hg : ∀ x, 0 < g x) (hm0 : ∀ x, 0 ≤ m x) (hm1 : ∀ x, m x ≤ 1)
    (hd : ∀ x, HasDerivAt m (mp x) x)
    (hgap0 : ∀ x, 0 ≤ gap x) (hgap : ∀ x, t * gap x ≤ b)
    (hidentity : ∀ x, g x * mp x = (1 - m x) * gap x)
    (hgf : AEStronglyMeasurable g volume) (hmpf : AEStronglyMeasurable mp volume) :
    let energy := fun x => t * g x * ambientRatio β h (m x) *
      (h * mp x / ((1 - β) * ambientRatio β h (m x))) ^ 2
    Integrable energy ∧ (∫ x, energy x) ≤ 5 * h ^ 2 * b := by
  let u := fun x => ambientRatio β h (m x)
  let energy := fun x => t * g x * u x * (h * mp x / ((1 - β) * u x)) ^ 2
  have hu (x : ℝ) : 0 ≤ u x :=
    (show (0 : ℝ) ≤ 1 / 2 by norm_num).trans (ambientRatio_ge_half hβ0 hβ hh0 hh1 (hm0 x))
  have hmC : Continuous m := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  have huM : AEStronglyMeasurable u volume := by
    unfold u ambientRatio
    fun_prop
  have heM : AEStronglyMeasurable energy volume := by
    unfold energy
    exact (((aemeasurable_const.mul hgf.aemeasurable).mul huM.aemeasurable).mul
      (((aemeasurable_const.mul hmpf.aemeasurable).div
        (aemeasurable_const.mul huM.aemeasurable)).pow_const 2)).aestronglyMeasurable
  have hp (x : ℝ) := ambient_posterior_energy_pointwise ht (hg x) (hm0 x) (hm1 x)
    (hgap0 x) (hgap x) (hidentity x)
  have hq (x : ℝ) : energy x ≤ (5 * h ^ 2 * b) * mp x := calc
    energy x ≤ 5 * h ^ 2 * (t * g x * mp x ^ 2) :=
      ambient_normalized_score_energy_pointwise hβ0 hβ hh0 hh1 ht.le (hg x).le (hm0 x) rfl
    _ ≤ 5 * h ^ 2 * (b * mp x) :=
      mul_le_mul_of_nonneg_left (hp x).2 (by positivity)
    _ = _ := by ring
  exact integrated_energy_le_posterior_constant hd hm0 hm1 (fun x => (hp x).1)
    (by positivity) heM
    (fun x => mul_nonneg (mul_nonneg (mul_nonneg ht.le (hg x).le) (hu x)) (sq_nonneg _)) hq

/-- Compact Gaussian construction, in standard-normal observation units. -/
theorem compact_changed_mass_integrated_score
    {g m mp pmean : ℝ → ℝ} {b β h : ℝ}
    (hb : 0 ≤ b) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (hg : ∀ x, 0 ≤ g x) (hm0 : ∀ x, 0 ≤ m x) (hm1 : ∀ x, m x ≤ 1)
    (hd : ∀ x, HasDerivAt m (mp x) x)
    (hpmean : ∀ x, 0 ≤ pmean x) (hMoment : ∀ x, g x * pmean x ≤ b)
    (hidentity : ∀ x, mp x = (1 - m x) * pmean x)
    (hgf : AEStronglyMeasurable g volume) (hmpf : AEStronglyMeasurable mp volume) :
    let energy := fun x => g x * ((1 + h * m x) / (1 + h * β)) *
      (h * mp x / (1 + h * m x)) ^ 2
    Integrable energy ∧ (∫ x, energy x) ≤ h ^ 2 * b := by
  let energy := fun x => g x * ((1 + h * m x) / (1 + h * β)) *
    (h * mp x / (1 + h * m x)) ^ 2
  have hmC : Continuous m := continuous_iff_continuousAt.2 (fun x => (hd x).continuousAt)
  have huM : AEMeasurable (fun x : ℝ => 1 + h * m x) volume := by fun_prop
  have heM : AEStronglyMeasurable energy volume := by
    unfold energy
    exact ((hgf.aemeasurable.mul (huM.div_const _)).mul
      (((aemeasurable_const.mul hmpf.aemeasurable).div huM).pow_const 2)).aestronglyMeasurable
  have hp (x : ℝ) := compact_posterior_energy_pointwise (hg x) (hm0 x) (hm1 x)
    (hpmean x) (hMoment x) (hidentity x)
  have hq (x : ℝ) : energy x ≤ (h ^ 2 * b) * mp x := calc
    energy x ≤ h ^ 2 * (g x * mp x ^ 2) :=
      compact_normalized_score_energy_pointwise hβ hh (hg x) (hm0 x)
    _ ≤ h ^ 2 * (b * mp x) := mul_le_mul_of_nonneg_left (hp x).2 (sq_nonneg h)
    _ = _ := by ring
  exact integrated_energy_le_posterior_constant hd hm0 hm1 (fun x => (hp x).1)
    (by positivity) heM (fun x =>
      mul_nonneg (mul_nonneg (hg x) (div_nonneg
        (by have := hm0 x; positivity) (by positivity))) (sq_nonneg _)) hq

end DiffusionLower.Revision20261203
