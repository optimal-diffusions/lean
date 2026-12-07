import SqrtDiffusion.November.StoppedCovariance
import SqrtDiffusion.November.PhysicalTerminalMoment

open MeasureTheory Set Real

namespace SqrtDiffusion.November

private theorem prefixInt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {t : ℝ} (ht : 0 ≤ t) {Y : ℝ → Ω → ℝ}
    (hY : Integrable (Function.uncurry Y) ((volume.restrict (uIoc 0 t)).prod P)) :
    Integrable (fun ω ↦ ∫ u in 0..t, Y u ω) P := by
  simp_rw [intervalIntegral.integral_of_le ht]
  simpa [uIoc_of_le ht] using hY.integral_prod_right

/-- Product integrability of a nonnegative continuous path energy follows
from its pathwise domination in integral by a product-integrable envelope.
Pointwise domination in time is unnecessary. -/
theorem integrated_domination_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q Γ : ℝ → Ω → ℝ) {t : ℝ}
    (ht : 0 ≤ t) (hm : Measurable (Function.uncurry Q)) (hc : ∀ ω, Continuous (fun u ↦ Q u ω))
    (hp : ∀ u ∈ Icc 0 t, ∀ ω, 0 ≤ Q u ω)
    (hdom : ∀ ω, (∫ u in 0..t, Q u ω) ≤ ∫ u in 0..t, Γ u ω)
    (hΓ : Integrable (Function.uncurry Γ) ((volume.restrict (uIoc 0 t)).prod P)) :
    Integrable (Function.uncurry Q) ((volume.restrict (uIoc 0 t)).prod P) := by
  have h : Integrable (fun ω ↦ ∫ u in 0..t, Q u ω) P := by
    apply (prefixInt ht hΓ).mono' (measurable_covariance_occupation Q hm t).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (intervalIntegral.integral_nonneg ht (fun u h ↦ hp u h ω))]
    exact hdom ω
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun ω ↦ intervalIntegrable_iff.mp ((hc ω).intervalIntegrable 0 t)
  · apply h.congr
    filter_upwards with ω
    rw [intervalIntegral.integral_of_le ht,uIoc_of_le ht]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t))] with u hu
    exact (Real.norm_of_nonneg (hp u ⟨hu.1.le,hu.2⟩ ω)).symm

/-- The stopped contraction holds under deterministic-time tests, including
tests depending on the terminal weight. Integrability of the marked products
is derived from the unweighted product-space inputs. The cap equality is
included in the test and has zero clipped derivative. -/
theorem stopped_covariance_contraction {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F Q Γ : ℝ → Ω → ℝ) (t rate q D : ℝ)
    (ht : 0 ≤ t) (hr : 0 < rate) (hq : 0 ≤ q) (hD : 1 ≤ D) (hsmall : rate*t ≤ q)
    (hm : Measurable (Function.uncurry F)) (hc : ∀ ω, Continuous (fun u ↦ F u ω))
    (hp : ∀ u ∈ Icc 0 t, ∀ ω, 0 ≤ F u ω)
    (hQc : ∀ ω, Continuous (fun u ↦ Q u ω)) (hQ : ∀ u ∈ Icc 0 t, ∀ ω, 0 ≤ Q u ω)
    (hprefix : ∀ ω r, r ∈ Icc 0 t → (∫ u in 0..r, Q u ω) ≤ ∫ u in 0..r, Γ u ω)
    (hFi : Integrable (Function.uncurry F) ((volume.restrict (uIoc 0 t)).prod P))
    (hQm : Measurable (Function.uncurry Q))
    (hΓi : Integrable (Function.uncurry Γ) ((volume.restrict (uIoc 0 t)).prod P))
    (htest : ∀ u ∈ Icc 0 t, ∀ W : Ω → ℝ, Measurable W →
      (∀ ω, 0 ≤ W ω) → (∀ ω, W ω ≤ exp (2*q)) →
      (∫ ω, W ω*Γ u ω ∂P) ≤ D*(∫ ω, W ω*F u ω ∂P)+1) :
    let A := fun u ω ↦ rate*(∫ v in 0..u, F v ω)
    let w := fun u ω ↦ occupationWeight (fun v ↦ F v ω) rate q u
    Integrable (Function.uncurry (fun u ω ↦ (if A u ω < 2*q then rate^2*w u ω else 0)*Q u ω))
      ((volume.restrict (uIoc 0 t)).prod P) ∧
    (∫ ω, (∫ u in 0..t, (if A u ω < 2*q then rate^2*w u ω else 0)*Q u ω) ∂P) ≤
      3*rate*q*D*(∫ ω, w t ω ∂P) := by
  intro A w
  have hQi := integrated_domination_integrable P Q Γ ht hQm hQc hQ
    (fun ω ↦ hprefix ω t ⟨ht,le_rfl⟩) hΓi
  let m := volume.restrict (uIoc 0 t)
  let M := m.prod P
  let mark := fun u ω ↦ if A u ω ≤ 2*q then w t ω else 0
  let slope := fun u ω ↦ if A u ω < 2*q then rate^2*w u ω else 0
  have Asec u : Measurable (A u) := measurable_const.mul (measurable_covariance_occupation F hm u)
  have Am : Measurable (Function.uncurry A) := measurable_uncurry_of_continuous_of_measurable
    (fun ω ↦ continuous_const.mul
      (intervalIntegral.differentiable_integral_of_continuous (a := (0:ℝ)) (hc ω)).continuous) Asec
  have wsec u : Measurable (w u) := ((Asec u).min measurable_const).exp
  have wm : Measurable (Function.uncurry w) := (Am.min measurable_const).exp
  have wp u ω : 0 ≤ w u ω := (exp_pos _).le
  have wb u ω : w u ω ≤ exp (2*q) := exp_le_exp.mpr (min_le_right _ _)
  have markM : Measurable (Function.uncurry mark) :=
    Measurable.ite (measurableSet_le Am measurable_const) ((wsec t).comp measurable_snd) measurable_const
  have slopeM : Measurable (Function.uncurry slope) :=
    Measurable.ite (measurableSet_lt Am measurable_const) (measurable_const.mul wm) measurable_const
  have mp u ω : 0 ≤ mark u ω := by dsimp [mark]; split <;> first | exact wp .. | exact le_rfl
  have mb u ω : mark u ω ≤ exp (2*q) := by dsimp [mark]; split <;> first | exact wb .. | positivity
  have ms u : Measurable (mark u) := markM.comp measurable_prodMk_left
  have slopeB (z : ℝ × Ω) : ‖slope z.1 z.2‖ ≤ rate^2*exp (2*q) := by
    dsimp [slope]; split
    · rw [abs_of_nonneg (mul_nonneg (sq_nonneg rate) (wp ..))]
      exact mul_le_mul_of_nonneg_left (wb ..) (sq_nonneg rate)
    · simp; positivity
  have markB (z : ℝ × Ω) : ‖mark z.1 z.2‖ ≤ exp (2*q) := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mp ..)]; exact mb ..
  have iQ : Integrable (Function.uncurry (fun u ω ↦ slope u ω*Q u ω)) M :=
    hQi.bdd_mul slopeM.aestronglyMeasurable (ae_of_all _ slopeB)
  refine ⟨iQ,?_⟩
  have iΓ : Integrable (Function.uncurry (fun u ω ↦ mark u ω*Γ u ω)) M :=
    hΓi.bdd_mul markM.aestronglyMeasurable (ae_of_all _ markB)
  have iF : Integrable (Function.uncurry (fun u ω ↦ mark u ω*F u ω)) M :=
    hFi.bdd_mul markM.aestronglyMeasurable (ae_of_all _ markB)
  have wi : Integrable (w t) P := (integrable_const (exp (2*q))).mono' (wsec t).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (wp ..)]; exact wb ..)
  have path ω := stopped_energy_path (fun u ↦ F u ω) (fun u ↦ Q u ω) (fun u ↦ Γ u ω)
    ht hr hq (hc ω) (fun u hu ↦ hp u hu ω) (hQc ω) (fun u hu ↦ hQ u hu ω) (hprefix ω)
  have lhs := integral_mono (prefixInt ht iQ) ((prefixInt ht iΓ).const_mul (rate^2)) (fun ω ↦ (path ω).1)
  have cap := integral_mono (prefixInt ht iF) (wi.mul_const (2*q/rate)) (fun ω ↦ (path ω).2)
  simp only [integral_const_mul] at lhs
  rw [integral_mul_const] at cap
  have IΓ : IntervalIntegrable (fun u ↦ ∫ ω, mark u ω*Γ u ω ∂P) volume 0 t :=
    intervalIntegrable_iff.mpr iΓ.integral_prod_left
  have IF : IntervalIntegrable (fun u ↦ ∫ ω, mark u ω*F u ω ∂P) volume 0 t :=
    intervalIntegrable_iff.mpr iF.integral_prod_left
  have row := intervalIntegral.integral_mono_on ht IΓ ((IF.const_mul D).add (intervalIntegrable_const))
    (fun u hu ↦ htest u hu (mark u) (ms u) (mp u) (mb u))
  rw [intervalIntegral.integral_add (IF.const_mul D) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    intervalIntegral_integral_swap iΓ,intervalIntegral_integral_swap iF] at row
  simp only [sub_zero,smul_eq_mul,mul_one] at row
  let G := ∫ ω, w t ω ∂P
  have G1 : 1 ≤ G := by
    have H ω : (1:ℝ) ≤ w t ω := by
      apply Real.one_le_exp_iff.mpr
      exact le_min (mul_nonneg hr.le (intervalIntegral.integral_nonneg ht (fun u hu ↦ hp u hu ω))) (by positivity)
    simpa [G] using integral_mono (integrable_const 1) wi H
  have H := lhs.trans (mul_le_mul_of_nonneg_left
    (row.trans (add_le_add (mul_le_mul_of_nonneg_left cap (by linarith : 0 ≤ D)) le_rfl)) (by positivity))
  change _ ≤ 3*rate*q*D*G
  refine H.trans ?_
  change rate^2*(D*(G*(2*q/rate))+t) ≤ _
  have eq : rate^2*(D*(G*(2*q/rate))+t) = 2*rate*q*D*G+rate*(rate*t) := by field_simp
  rw [eq]
  have low : 1 ≤ D*G := one_le_mul_of_one_le_of_one_le hD G1
  nlinarith only [mul_le_mul_of_nonneg_left hsmall hr.le,
    mul_le_mul_of_nonneg_left low (mul_nonneg hr.le hq)]

end SqrtDiffusion.November
