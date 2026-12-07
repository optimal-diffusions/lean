import SqrtDiffusion.Diffusion.BrownianEndpointForwardKL
import SqrtDiffusion.Diffusion.BrownianEndpointItoLinearity

/-!
# Forward entropy between two bounded Brownian tilts (v3 Claim A, score error step)

`prop:corrector`, step "The score error", compares the exact clipped diffusion with the clipped
diffusion driven by the approximate score by `lem:drift-comparison`.  In the canonical labelled
Brownian formulation of the corrector (`Algorithm.Execution.CorrectorRetardedTilt`) both laws are
terminal exponential tilts `Q_i` of the same reference law `P` by bounded progressive coefficients
`θ_i`.  This module proves, for two arbitrary bounded progressive coefficients,

`KL(Q₁ ‖ Q₂) = (1/2) E_{Q₁} ∫_a^b |θ₁ - θ₂|² du`,

with the log-likelihood ratio integrable under `Q₁`.  The proof uses only the proved normalization of
the exponential of the Itô integral along the segment `θ_t = (1-t)θ₁ + tθ₂`, `t ∈ ℝ`, and convexity
of the exponential (no differentiation under the integral, no martingale property under `Q₁`):

`exp(f_t) ≥ exp(f_0)(1 + f_t - f_0)`, `f_t - f_0 = t g + (t(1-t)/2) W`,

where `g = log(Z₂/Z₁)` and `W = ∫|θ₁-θ₂|²`.  Integrating and sending `t → 0±` gives
`E_{P}[Z₁ g] = -(1/2) E_P[Z₁ W]`.
-/

noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory InformationTheory Set Brownian ProgressiveAverage
open scoped ENNReal RealInnerProductSpace

/-- Abstract form of the convexity argument: if the exponential family
`exp(f + t g + (t(1-t)/2) W)` has mass one for every real `t`, then `E[e^f g] = -(1/2) E[e^f W]`. -/
theorem integral_exp_mul_eq_neg_half_of_normalized {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f g W : Ω → ℝ) (hW0 : ∀ ω, 0 ≤ W ω)
    (hZ : Integrable (fun ω => Real.exp (f ω)) P)
    (hZg : Integrable (fun ω => Real.exp (f ω) * g ω) P)
    (hZW : Integrable (fun ω => Real.exp (f ω) * W ω) P)
    (hnorm : ∀ t : ℝ, Integrable (fun ω => Real.exp (f ω + t * g ω + t * (1 - t) / 2 * W ω)) P ∧
      ∫ ω, Real.exp (f ω + t * g ω + t * (1 - t) / 2 * W ω) ∂P = 1)
    (hmass : ∫ ω, Real.exp (f ω) ∂P = 1) :
    ∫ ω, Real.exp (f ω) * g ω ∂P = -(1 / 2) * ∫ ω, Real.exp (f ω) * W ω ∂P := by
  set A := ∫ ω, Real.exp (f ω) * g ω ∂P with hA
  set B := ∫ ω, Real.exp (f ω) * W ω ∂P with hB
  have hB0 : 0 ≤ B := integral_nonneg (fun ω => mul_nonneg (Real.exp_pos _).le (hW0 ω))
  -- convexity: for each t, `0 ≥ t A + (t (1-t)/2) B`
  have key : ∀ t : ℝ, 0 ≥ t * A + t * (1 - t) / 2 * B := by
    intro t
    have hle : ∀ ω, Real.exp (f ω) * (1 + (t * g ω + t * (1 - t) / 2 * W ω)) ≤
        Real.exp (f ω + t * g ω + t * (1 - t) / 2 * W ω) := by
      intro ω
      have := Real.add_one_le_exp (t * g ω + t * (1 - t) / 2 * W ω)
      rw [add_assoc, Real.exp_add]
      nlinarith [Real.exp_pos (f ω)]
    have hlhs : Integrable (fun ω => Real.exp (f ω) * (1 + (t * g ω + t * (1 - t) / 2 * W ω))) P := by
      have := (hZ.add ((hZg.const_mul t).add (hZW.const_mul (t * (1 - t) / 2))))
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.add_apply]
      ring
    have hint := integral_mono hlhs (hnorm t).1 hle
    rw [(hnorm t).2] at hint
    have hexp : ∫ ω, Real.exp (f ω) * (1 + (t * g ω + t * (1 - t) / 2 * W ω)) ∂P =
        1 + t * A + t * (1 - t) / 2 * B := by
      have e : (fun ω => Real.exp (f ω) * (1 + (t * g ω + t * (1 - t) / 2 * W ω))) =
          fun ω => Real.exp (f ω) + (t * (Real.exp (f ω) * g ω) +
            t * (1 - t) / 2 * (Real.exp (f ω) * W ω)) := by funext ω; ring
      have h2 : Integrable (fun ω => t * (Real.exp (f ω) * g ω) +
          t * (1 - t) / 2 * (Real.exp (f ω) * W ω)) P :=
        (hZg.const_mul t).add (hZW.const_mul (t * (1 - t) / 2))
      rw [e, integral_add hZ h2, integral_add (hZg.const_mul t) (hZW.const_mul (t * (1 - t) / 2)),
        integral_const_mul, integral_const_mul, hmass]
      ring
    linarith
  -- squeeze `A + B/2 = 0`
  by_contra hne
  have hne' : A ≠ -(1 / 2) * B := hne
  have hδ : 0 < |A + 1 / 2 * B| := abs_pos.mpr (fun h0 => hne' (by linarith))
  set δ := |A + 1 / 2 * B| with hδdef
  set s := min (1 / 2 : ℝ) (δ / (B + 1)) with hs
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hsB : s * B < δ := by
    have h1 : s ≤ δ / (B + 1) := min_le_right _ _
    have h2 : s * (B + 1) ≤ δ := by rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  rcases le_or_gt 0 (A + 1 / 2 * B) with hpos | hneg
  · have h := key s
    rw [abs_of_nonneg hpos] at hδdef
    nlinarith [mul_pos hs0 hδ, mul_nonneg (mul_nonneg hs0.le hs0.le) hB0,
      mul_lt_mul_of_pos_left hsB hs0]
  · have h := key (-s)
    rw [abs_of_neg hneg] at hδdef
    nlinarith [mul_pos hs0 hδ, mul_nonneg (mul_nonneg hs0.le hs0.le) hB0,
      mul_lt_mul_of_pos_left hsB hs0]


variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K₁ K₂ : ℝ}

/-- Parallelogram identity for the segment `(1-t) x + t y`. -/
theorem norm_sq_convex_comb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E)
    (t : ℝ) :
    ‖(1 - t) • x + t • y‖ ^ 2 = (1 - t) * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - t * (1 - t) * ‖x - y‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm x y]
  ring

/-- Pointwise energy of the segment `θ_t = (1-t)θ₁ + tθ₂`:
`V(θ_t) = (1-t)V(θ₁) + tV(θ₂) - t(1-t)V(θ₁-θ₂)`. -/
theorem brownianFieldEnergy_convex_comb
    (θ₁ θ₂ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (m₁ : Measurable (fun p : Icc a b × (H × VectorPath a b ι) => θ₁ p.1 p.2))
    (m₂ : Measurable (fun p : Icc a b × (H × VectorPath a b ι) => θ₂ p.1 p.2))
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hb₁ : ∀ t ω, ‖θ₁ t ω‖ ≤ K₁) (hb₂ : ∀ t ω, ‖θ₂ t ω‖ ≤ K₂)
    (t : ℝ) (ω : H × VectorPath a b ι) :
    brownianFieldEnergy (intervalZero (fun s ω => (1 - t) • θ₁ s ω + t • θ₂ s ω)) ω =
      (1 - t) * brownianFieldEnergy (intervalZero θ₁) ω +
        t * brownianFieldEnergy (intervalZero θ₂) ω -
        t * (1 - t) * brownianFieldEnergy (intervalZero (fun s ω => θ₁ s ω - θ₂ s ω)) ω := by
  have i1 := integrableOn_brownianField_norm_sq (intervalZero θ₁)
    (measurable_intervalZero θ₁ m₁) K₁ hK₁ (fun u _ ω => intervalZero_norm_le θ₁ hK₁ hb₁ u ω) ω
  have i2 := integrableOn_brownianField_norm_sq (intervalZero θ₂)
    (measurable_intervalZero θ₂ m₂) K₂ hK₂ (fun u _ ω => intervalZero_norm_le θ₂ hK₂ hb₂ u ω) ω
  have i3 := integrableOn_brownianField_norm_sq (intervalZero (fun s ω => θ₁ s ω - θ₂ s ω))
    (measurable_intervalZero _ (m₁.sub m₂)) (K₁ + K₂) (add_nonneg hK₁ hK₂)
    (fun u _ ω => intervalZero_norm_le _ (add_nonneg hK₁ hK₂)
      (fun s ω => (norm_sub_le _ _).trans (add_le_add (hb₁ s ω) (hb₂ s ω))) u ω) ω
  unfold brownianFieldEnergy
  have hpt : ∀ u ∈ Icc a b,
      ‖intervalZero (fun s ω => (1 - t) • θ₁ s ω + t • θ₂ s ω) u ω‖ ^ 2 =
        (1 - t) * ‖intervalZero θ₁ u ω‖ ^ 2 + t * ‖intervalZero θ₂ u ω‖ ^ 2 -
          t * (1 - t) * ‖intervalZero (fun s ω => θ₁ s ω - θ₂ s ω) u ω‖ ^ 2 := by
    intro u hu
    simp only [intervalZero, dite_eq_left hu]
    exact norm_sq_convex_comb _ _ t
  have j1 : Integrable (fun u => (1 - t) * ‖intervalZero θ₁ u ω‖ ^ 2)
      (volume.restrict (Icc a b)) := i1.const_mul _
  have j2 : Integrable (fun u => t * ‖intervalZero θ₂ u ω‖ ^ 2) (volume.restrict (Icc a b)) :=
    i2.const_mul _
  have j3 : Integrable (fun u => t * (1 - t) *
      ‖intervalZero (fun s ω => θ₁ s ω - θ₂ s ω) u ω‖ ^ 2) (volume.restrict (Icc a b)) :=
    i3.const_mul _
  have j12 : Integrable (fun u => (1 - t) * ‖intervalZero θ₁ u ω‖ ^ 2 +
      t * ‖intervalZero θ₂ u ω‖ ^ 2) (volume.restrict (Icc a b)) := j1.add j2
  rw [setIntegral_congr_fun measurableSet_Icc hpt,
    integral_sub j12 j3, integral_add j1 j2, integral_const_mul, integral_const_mul,
    integral_const_mul]


/-- **Forward entropy between two bounded terminal tilts.**  For bounded progressive coefficients
`θ₁, θ₂` with tilts `Q_i` (strength one) of the labelled Brownian law,
`KL(Q₁ ‖ Q₂) = (1/2) E_{Q₁} ∫|θ₁ - θ₂|²`, with `llr Q₁ Q₂` integrable under `Q₁`. -/
theorem brownianEndpointTiltedMeasure_two_tilt_kl
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (θ₁ θ₂ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (h₁ : IsProgressive (brownianHistoryFiltration hab) θ₁)
    (h₂ : IsProgressive (brownianHistoryFiltration hab) θ₂)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hb₁ : ∀ t ω, ‖θ₁ t ω‖ ≤ K₁) (hb₂ : ∀ t ω, ‖θ₂ t ω‖ ≤ K₂) :
    let Q₁ := brownianEndpointTiltedMeasure hab μ θ₁ h₁ hK₁ hb₁ 1
    let Q₂ := brownianEndpointTiltedMeasure hab μ θ₂ h₂ hK₂ hb₂ 1
    Integrable (llr Q₁ Q₂) Q₁ ∧
    klDiv Q₁ Q₂ = ENNReal.ofReal (1 / 2 * ∫ ω,
      brownianFieldEnergy (intervalZero (fun t ω => θ₁ t ω - θ₂ t ω)) ω ∂Q₁) := by
  intro Q₁ Q₂
  set P := μ.prod (vectorPathLaw hab ι) with hP
  have m₁ := measurable_process _ hab θ₁ h₁
  have m₂ := measurable_process _ hab θ₂ h₂
  set I₁ := brownianEndpointIto hab μ θ₁ h₁ hK₁ hb₁ with hI₁
  set I₂ := brownianEndpointIto hab μ θ₂ h₂ hK₂ hb₂ with hI₂
  set V₁ := brownianFieldEnergy (intervalZero θ₁) with hV₁
  set V₂ := brownianFieldEnergy (intervalZero θ₂) with hV₂
  set W := brownianFieldEnergy (intervalZero (fun t ω => θ₁ t ω - θ₂ t ω)) with hW
  have hKΨ : 0 ≤ K₁ + K₂ := add_nonneg hK₁ hK₂
  have hbΨ : ∀ t ω, ‖θ₁ t ω - θ₂ t ω‖ ≤ K₁ + K₂ :=
    fun t ω => (norm_sub_le _ _).trans (add_le_add (hb₁ t ω) (hb₂ t ω))
  -- energies are bounded, measurable, integrable
  have hV₁b := brownianFieldEnergy_bounds hab (intervalZero θ₁) (measurable_intervalZero θ₁ m₁) K₁ hK₁
    (fun u _ ω => intervalZero_norm_le θ₁ hK₁ hb₁ u ω)
  have hV₂b := brownianFieldEnergy_bounds hab (intervalZero θ₂) (measurable_intervalZero θ₂ m₂) K₂ hK₂
    (fun u _ ω => intervalZero_norm_le θ₂ hK₂ hb₂ u ω)
  have hWb := brownianFieldEnergy_bounds hab (intervalZero (fun t ω => θ₁ t ω - θ₂ t ω))
    (measurable_intervalZero _ (m₁.sub m₂)) (K₁ + K₂) hKΨ
    (fun u _ ω => intervalZero_norm_le _ hKΨ hbΨ u ω)
  have hV₁i := integrable_brownianFieldEnergy hab μ (intervalZero θ₁) (measurable_intervalZero θ₁ m₁)
    K₁ hK₁ (fun u _ ω => intervalZero_norm_le θ₁ hK₁ hb₁ u ω)
  have hV₂i := integrable_brownianFieldEnergy hab μ (intervalZero θ₂) (measurable_intervalZero θ₂ m₂)
    K₂ hK₂ (fun u _ ω => intervalZero_norm_le θ₂ hK₂ hb₂ u ω)
  have hWi := integrable_brownianFieldEnergy hab μ (intervalZero (fun t ω => θ₁ t ω - θ₂ t ω))
    (measurable_intervalZero _ (m₁.sub m₂)) (K₁ + K₂) hKΨ
    (fun u _ ω => intervalZero_norm_le _ hKΨ hbΨ u ω)
  have hI₁m : Integrable I₁ P := (Lp.memLp I₁).integrable (by norm_num)
  have hI₂m : Integrable I₂ P := (Lp.memLp I₂).integrable (by norm_num)
  -- exponentials of the two tilts
  have hn₁ := brownianEndpointExponential_normalization hab μ θ₁ h₁ hK₁ hb₁ 1
  have hn₂ := brownianEndpointExponential_normalization hab μ θ₂ h₂ hK₂ hb₂ 1
  set Z₁ := brownianEndpointExponential hab μ θ₁ h₁ hK₁ hb₁ 1 with hZ₁
  set Z₂ := brownianEndpointExponential hab μ θ₂ h₂ hK₂ hb₂ 1 with hZ₂
  have hZ₁e : ∀ ω, Z₁ ω = Real.exp (I₁ ω - V₁ ω / 2) := fun ω => by
    simp only [hZ₁, brownianEndpointExponential]; congr 1; ring
  have hZ₂e : ∀ ω, Z₂ ω = Real.exp (I₂ ω - V₂ ω / 2) := fun ω => by
    simp only [hZ₂, brownianEndpointExponential]; congr 1; ring
  -- `Z₁ ∈ L²`
  have hn₁2 := brownianEndpointExponential_normalization hab μ θ₁ h₁ hK₁ hb₁ 2
  have hZ₁sq : Integrable (fun ω => Z₁ ω ^ 2) P := by
    refine (hn₁2.1.const_mul (Real.exp (K₁ ^ 2 * (b - a)))).mono'
      (hn₁.1.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    have e : Z₁ ω ^ 2 = Real.exp (2 * I₁ ω - V₁ ω) := by
      rw [hZ₁e, sq, ← Real.exp_add]; congr 1; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), e]
    simp only [brownianEndpointExponential]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := (hV₁b ω).2
    nlinarith
  have hZ₁L2 : MemLp Z₁ 2 P := (memLp_two_iff_integrable_sq hn₁.1.aestronglyMeasurable).2 hZ₁sq
  have hZ₁I₁ : Integrable (fun ω => Z₁ ω * I₁ ω) P := hZ₁L2.integrable_mul (Lp.memLp I₁)
  have hZ₁I₂ : Integrable (fun ω => Z₁ ω * I₂ ω) P := hZ₁L2.integrable_mul (Lp.memLp I₂)
  have hmulb : ∀ (C : ℝ) (V : H × VectorPath a b ι → ℝ), Integrable V P → (∀ ω, 0 ≤ V ω ∧ V ω ≤ C) →
      Integrable (fun ω => Z₁ ω * V ω) P := by
    intro C V hVi hVb
    refine (hn₁.1.const_mul C).mono' (hn₁.1.aestronglyMeasurable.mul hVi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    have hz : 0 ≤ Z₁ ω := by rw [hZ₁e]; exact (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hz (hVb ω).1)]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr (hVb ω).2)]
  have hZ₁V₁ := hmulb _ V₁ hV₁i hV₁b
  have hZ₁V₂ := hmulb _ V₂ hV₂i hV₂b
  have hZ₁W := hmulb _ W hWi hWb
  set f : H × VectorPath a b ι → ℝ := fun ω => I₁ ω - V₁ ω / 2 with hf
  set g : H × VectorPath a b ι → ℝ := fun ω => (I₂ ω - V₂ ω / 2) - (I₁ ω - V₁ ω / 2) with hg
  have hef : ∀ ω, Real.exp (f ω) = Z₁ ω := fun ω => (hZ₁e ω).symm
  have hef' : (fun ω => Real.exp (f ω)) = Z₁ := funext hef
  have hZg : Integrable (fun ω => Real.exp (f ω) * g ω) P := by
    have := ((hZ₁I₂.sub (hZ₁V₂.const_mul (1 / 2))).sub (hZ₁I₁.sub (hZ₁V₁.const_mul (1 / 2))))
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hef, hg]
    ring
  have hZW : Integrable (fun ω => Real.exp (f ω) * W ω) P := by
    simpa only [hef] using hZ₁W
  -- the segment family
  have hfam : ∀ s : ℝ, Integrable (fun ω => Real.exp (f ω + s * g ω + s * (1 - s) / 2 * W ω)) P ∧
      ∫ ω, Real.exp (f ω + s * g ω + s * (1 - s) / 2 * W ω) ∂P = 1 := by
    intro s
    have hs1 : IsProgressive (brownianHistoryFiltration hab) (fun u ω => (1 - s) • θ₁ u ω) :=
      fun i => (h₁ i).const_smul (1 - s)
    have hs2 : IsProgressive (brownianHistoryFiltration hab) (fun u ω => s • θ₂ u ω) :=
      fun i => (h₂ i).const_smul s
    have hk1 : 0 ≤ ‖1 - s‖ * K₁ := mul_nonneg (norm_nonneg _) hK₁
    have hk2 : 0 ≤ ‖s‖ * K₂ := mul_nonneg (norm_nonneg _) hK₂
    have hb1' : ∀ u ω, ‖(1 - s) • θ₁ u ω‖ ≤ ‖1 - s‖ * K₁ := fun u ω => by
      simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hb₁ u ω) (norm_nonneg _)
    have hb2' : ∀ u ω, ‖s • θ₂ u ω‖ ≤ ‖s‖ * K₂ := fun u ω => by
      simpa only [norm_smul] using mul_le_mul_of_nonneg_left (hb₂ u ω) (norm_nonneg _)
    have hθs := hs1.add hs2
    have hKs := add_nonneg hk1 hk2
    have hbs : ∀ u ω, ‖(1 - s) • θ₁ u ω + s • θ₂ u ω‖ ≤ ‖1 - s‖ * K₁ + ‖s‖ * K₂ :=
      fun u ω => (norm_add_le _ _).trans (add_le_add (hb1' u ω) (hb2' u ω))
    have hns := brownianEndpointExponential_normalization hab μ
      (fun u ω => (1 - s) • θ₁ u ω + s • θ₂ u ω) hθs hKs hbs 1
    have hIs : brownianEndpointIto hab μ (fun u ω => (1 - s) • θ₁ u ω + s • θ₂ u ω) hθs hKs hbs =
        (1 - s) • I₁ + s • I₂ := by
      have hadd := brownianEndpointIto_add hab μ (fun u ω => (1 - s) • θ₁ u ω)
        (fun u ω => s • θ₂ u ω) hs1 hs2 hk1 hk2 hb1' hb2'
      rw [brownianEndpointIto_smul hab μ θ₁ h₁ hK₁ hb₁ (1 - s),
        brownianEndpointIto_smul hab μ θ₂ h₂ hK₂ hb₂ s] at hadd
      exact hadd
    have hIs' : ∀ᵐ ω ∂P, brownianEndpointIto hab μ (fun u ω => (1 - s) • θ₁ u ω + s • θ₂ u ω)
        hθs hKs hbs ω = (1 - s) * I₁ ω + s * I₂ ω := by
      rw [hIs]
      filter_upwards [Lp.coeFn_add ((1 - s) • I₁) (s • I₂), Lp.coeFn_smul (1 - s) I₁,
        Lp.coeFn_smul s I₂] with ω h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
      simp
    have hae : (fun ω => brownianEndpointExponential hab μ
        (fun u ω => (1 - s) • θ₁ u ω + s • θ₂ u ω) hθs hKs hbs 1 ω) =ᵐ[P]
        fun ω => Real.exp (f ω + s * g ω + s * (1 - s) / 2 * W ω) := by
      filter_upwards [hIs'] with ω hω
      simp only [brownianEndpointExponential]
      rw [hω, brownianFieldEnergy_convex_comb θ₁ θ₂ m₁ m₂ hK₁ hK₂ hb₁ hb₂ s ω]
      congr 1
      simp only [hf, hg]
      ring
    exact ⟨hns.1.congr hae, by rw [← integral_congr_ae hae]; exact hns.2.1⟩
  have hkey := integral_exp_mul_eq_neg_half_of_normalized P f g W (fun ω => (hWb ω).1)
    (by simpa only [hef'] using hn₁.1) hZg hZW hfam (by simpa only [hef'] using hn₁.2.1)
  -- identification of the two tilts
  have hZpos : ∀ ω, 0 ≤ Z₁ ω := fun ω => by rw [hZ₁e]; exact (Real.exp_pos _).le
  have hQ₁P : Q₁ ≪ P := (brownianEndpointTiltedMeasure_equivalent hab μ θ₁ h₁ hK₁ hb₁ 1).1
  have hQ₂P : Q₂ ≪ P := (brownianEndpointTiltedMeasure_equivalent hab μ θ₂ h₂ hK₂ hb₂ 1).1
  have hPQ₂ : P ≪ Q₂ := (brownianEndpointTiltedMeasure_equivalent hab μ θ₂ h₂ hK₂ hb₂ 1).2
  have hQ₁Q₂ : Q₁ ≪ Q₂ := hQ₁P.trans hPQ₂
  have : IsProbabilityMeasure Q₁ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ θ₁ h₁ hK₁ hb₁ 1
  have : IsProbabilityMeasure Q₂ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ θ₂ h₂ hK₂ hb₂ 1
  have hr₁ : (fun ω => Q₁.rnDeriv P ω) =ᵐ[P] fun ω => ENNReal.ofReal (Z₁ ω) :=
    Measure.rnDeriv_withDensity₀ P hn₁.1.aemeasurable.ennreal_ofReal
  have hr₂ : (fun ω => Q₂.rnDeriv P ω) =ᵐ[P] fun ω => ENNReal.ofReal (Z₂ ω) :=
    Measure.rnDeriv_withDensity₀ P hn₂.1.aemeasurable.ennreal_ofReal
  have hchain : Q₁.rnDeriv Q₂ * Q₂.rnDeriv P =ᵐ[Q₂] Q₁.rnDeriv P := Measure.rnDeriv_mul_rnDeriv' hQ₂P
  have hl : llr Q₁ Q₂ =ᵐ[Q₁] fun ω => -g ω := by
    filter_upwards [hQ₁Q₂.ae_le hchain, hQ₁P.ae_le hr₁, hQ₁P.ae_le hr₂] with ω h1 h2 h3
    rw [Pi.mul_apply, h3, h2] at h1
    have hz₂ : 0 < Z₂ ω := by rw [hZ₂e]; exact Real.exp_pos _
    have hz₁ : 0 < Z₁ ω := by rw [hZ₁e]; exact Real.exp_pos _
    have h1' := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hz₂.le, ENNReal.toReal_ofReal hz₁.le] at h1'
    have hrpos : (Q₁.rnDeriv Q₂ ω).toReal = Z₁ ω / Z₂ ω := by
      field_simp; linarith
    show Real.log ((Q₁.rnDeriv Q₂ ω).toReal) = -g ω
    rw [hrpos, Real.log_div hz₁.ne' hz₂.ne', hZ₁e, hZ₂e, Real.log_exp, Real.log_exp]
    simp only [hg]
    ring
  have htransfer : ∀ (φ : H × VectorPath a b ι → ℝ), Integrable (fun ω => Z₁ ω * φ ω) P →
      Integrable φ Q₁ := by
    intro φ hφ
    apply (integrable_withDensity_iff_integrable_smul₀'
      hn₁.1.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).2
    simpa only [ENNReal.toReal_ofReal (hZpos _), smul_eq_mul] using hφ
  have hint : ∀ (φ : H × VectorPath a b ι → ℝ), (∫ ω, φ ω ∂Q₁) = ∫ ω, Z₁ ω * φ ω ∂P := by
    intro φ
    exact (integral_withDensity_eq_integral_toReal_smul₀ hn₁.1.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) φ).trans
      (integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        simp only [ENNReal.toReal_ofReal (hZpos ω), smul_eq_mul]))
  have hgQ : Integrable g Q₁ := htransfer g (by simpa only [hef] using hZg)
  have hi : Integrable (llr Q₁ Q₂) Q₁ := hgQ.neg.congr hl.symm
  refine ⟨hi, ?_⟩
  rw [klDiv_of_ac_of_integrable hQ₁Q₂ hi, integral_congr_ae hl, integral_neg, hint g, hint W]
  have hkey' : ∫ ω, Z₁ ω * g ω ∂P = -(1 / 2) * ∫ ω, Z₁ ω * W ω ∂P := by
    simpa only [hef] using hkey
  rw [hkey']
  simp only [probReal_univ, add_sub_cancel_right]
  congr 1
  ring

/-- The exponential of a bounded progressive tilt has second moment at most `exp(K²(b-a))`
(exponential martingale with doubled integrand): `E Z² = E e^{2I - V} ≤ e^{K²(b-a)} E e^{2I - 2V}`. -/
theorem brownianEndpointExponential_sq_lintegral_le
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (θ : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hθ : IsProgressive (brownianHistoryFiltration hab) θ)
    (hK : 0 ≤ K₁) (hbound : ∀ t ω, ‖θ t ω‖ ≤ K₁) :
    ∫⁻ ω, ENNReal.ofReal (brownianEndpointExponential hab μ θ hθ hK hbound 1 ω ^ 2)
        ∂(μ.prod (vectorPathLaw hab ι)) ≤ ENNReal.ofReal (Real.exp (K₁ ^ 2 * (b - a))) := by
  set P := μ.prod (vectorPathLaw hab ι) with hP
  have m₁ := measurable_process _ hab θ hθ
  have hVb := brownianFieldEnergy_bounds hab (intervalZero θ) (measurable_intervalZero θ m₁) K₁ hK
    (fun u _ ω => intervalZero_norm_le θ hK hbound u ω)
  have hn2 := brownianEndpointExponential_normalization hab μ θ hθ hK hbound 2
  have hpt : ∀ ω, brownianEndpointExponential hab μ θ hθ hK hbound 1 ω ^ 2 ≤
      Real.exp (K₁ ^ 2 * (b - a)) * brownianEndpointExponential hab μ θ hθ hK hbound 2 ω := by
    intro ω
    simp only [brownianEndpointExponential]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := (hVb ω).2
    nlinarith
  calc ∫⁻ ω, ENNReal.ofReal (brownianEndpointExponential hab μ θ hθ hK hbound 1 ω ^ 2) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (K₁ ^ 2 * (b - a))) *
          ENNReal.ofReal (brownianEndpointExponential hab μ θ hθ hK hbound 2 ω) ∂P := by
        apply lintegral_mono
        intro ω
        dsimp only
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (hpt ω)
    _ = ENNReal.ofReal (Real.exp (K₁ ^ 2 * (b - a))) *
          ∫⁻ ω, ENNReal.ofReal (brownianEndpointExponential hab μ θ hθ hK hbound 2 ω) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (K₁ ^ 2 * (b - a))) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hn2.1
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le), hn2.2.1]
        simp

end SqrtDiffusion.Diffusion

