import SqrtDiffusion.Oracle.NormalizedField
import Mathlib.Tactic.FinCases

/-! One-dimensional data, embedded into the exact two-dimensional heat channel.
Only the first raw score coordinate is queried; the second is an analytic
zero-signal Gaussian score. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Digestion.Padding

local notation "E[" d "]" => EuclideanSpace ℝ (Fin d)

def one (a : ℝ) : E[1] := WithLp.toLp 2 (fun _ => a)
def first (z : E[2]) : E[1] := one (z 0)
def pair (z : E[1]) (b : ℝ) : E[2] := WithLp.toLp 2 (fun i => if i = 0 then z 0 else b)

@[simp] theorem one_apply (a : ℝ) (i : Fin 1) : one a i = a := rfl
@[simp] theorem first_apply (z : E[2]) (i : Fin 1) : first z i = z 0 := rfl
@[simp] theorem pair_zero (z : E[1]) (b : ℝ) : pair z b 0 = z 0 := by simp [pair]
@[simp] theorem pair_one (z : E[1]) (b : ℝ) : pair z b 1 = b := by simp [pair]

theorem first_add (z w : E[2]) : first (z+w) = first z+first w := by
  ext i
  rfl

theorem first_smul (a : ℝ) (z : E[2]) : first (a • z) = a • first z := by
  ext i
  rfl

@[simp] theorem first_pair (z : E[1]) (b : ℝ) : first (pair z b) = z := by
  ext i
  fin_cases i
  simp

theorem measurable_one : Measurable one :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp (Measurable.of_eval fun _ => measurable_id)

theorem measurable_coordinate {n : ℕ} (i : Fin n) : Measurable (fun z : E[n] => z i) :=
  (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurable

theorem measurable_first : Measurable first := measurable_one.comp (measurable_coordinate 0)

theorem measurable_pair : Measurable (Function.uncurry pair) := by
  apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp
  apply Measurable.of_eval
  intro i
  by_cases hi : i=0
  · simpa [hi, Function.comp_def] using (measurable_coordinate (0 : Fin 1)).comp
      (measurable_fst : Measurable (Prod.fst : E[1] × ℝ → E[1]))
  · simpa [hi] using (measurable_snd : Measurable (Prod.snd : E[1] × ℝ → ℝ))

/-- Embed the data, not the observation noise, by a zero second coordinate. -/
def embed : E[1] →ₗᵢ[ℝ] E[2] where
  toFun z := pair z 0
  map_add' := by
    intro z w
    ext i
    fin_cases i <;> simp
  map_smul' := by
    intro a z
    ext i
    fin_cases i <;> simp
  norm_map' := by
    intro z
    change ‖pair z 0‖ = ‖z‖
    have h : ‖pair z 0‖^2 = ‖z‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (pair z 0), norm_nonneg z]

@[simp] theorem embed_zero (z : E[1]) : embed z 0 = z 0 := pair_zero z 0
@[simp] theorem embed_one (z : E[1]) : embed z 1 = 0 := pair_one z 0
@[simp] theorem first_embed (z : E[1]) : first (embed z) = z := first_pair z 0

theorem measurable_embed : Measurable embed := embed.continuous.measurable

def prior (π : Measure (E[1])) : Measure (E[2]) := π.map embed

instance prior_probability (π : Measure (E[1])) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (prior π) :=
  (Measure.isProbabilityMeasure_map_iff measurable_embed.aemeasurable).mpr inferInstance

theorem prior_secondMoment (π : Measure (E[1])) :
    (∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂prior π) =
      ∫⁻ z, ENNReal.ofReal (‖z‖^2) ∂π := by
  rw [prior, lintegral_map (by fun_prop) measurable_embed]
  simp only [embed.norm_map]

theorem coordinate_stdGaussian {n : ℕ} (i : Fin n) :
    (stdGaussian (E[n])).map (fun z => z i) = gaussianReal 0 1 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (measurable_coordinate i)
    (show Measurable (WithLp.toLp 2 : (Fin n → ℝ) → E[n]) from
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable)]
  exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).map_eq

theorem first_stdGaussian : (stdGaussian (E[2])).map first = stdGaussian (E[1]) := by
  calc
    _ = ((stdGaussian (E[2])).map (fun z => z 0)).map one := by
      rw [Measure.map_map measurable_one (measurable_coordinate (0 : Fin 2))]
      rfl
    _ = ((stdGaussian (E[1])).map (fun z => z 0)).map one := by
      rw [coordinate_stdGaussian, coordinate_stdGaussian]
    _ = _ := by
      rw [Measure.map_map measurable_one (measurable_coordinate (0 : Fin 1))]
      have he : one ∘ (fun z : E[1] => z 0) = id := by
        funext z
        ext i
        fin_cases i
        rfl
      rw [he, Measure.map_id]

/-- The projected heat law is exactly the caller's true heat law. -/
theorem physicalOutput_first (π : Measure (E[1])) [SFinite π] (u : ℝ) :
    (Oracle.physicalOutputLaw (prior π) u).map first = Oracle.physicalOutputLaw π u := by
  let F₂ : E[2] × E[2] → E[2] := fun p => p.1 + Oracle.noiseScale u • p.2
  let F₁ : E[1] × E[1] → E[1] := fun p => p.1 + Oracle.noiseScale u • p.2
  let γ := stdGaussian (E[2])
  have hf₂ : Measurable F₂ := by unfold F₂; fun_prop
  have hf₁ : Measurable F₁ := by unfold F₁; fun_prop
  rw [Oracle.physicalOutputLaw_eq_gaussian_convolution,
    Oracle.physicalOutputLaw_eq_gaussian_convolution]
  change (((prior π).prod γ).map F₂).map first =
    (π.prod (stdGaussian (E[1]))).map F₁
  rw [Measure.map_map measurable_first hf₂, ← first_stdGaussian]
  have hp₂ : (π.map embed).prod γ = (π.prod γ).map (Prod.map embed id) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map π γ measurable_embed measurable_id)
  have hp₁ : π.prod (γ.map first) = (π.prod γ).map (Prod.map id first) := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map π γ measurable_id measurable_first)
  rw [prior, hp₂, hp₁,
    Measure.map_map (measurable_first.comp hf₂) (measurable_embed.prodMap measurable_id),
    Measure.map_map hf₁ (measurable_id.prodMap measurable_first)]
  congr 1
  funext p
  simp [Function.comp_apply, F₂, F₁, first_add, first_smul]

theorem weight_embed (a : ℝ) (z : E[2]) (x : E[1]) :
    Channel.quadraticWeight a z (embed x) =
      Real.exp (-(z 1)^2/2) * Channel.quadraticWeight a (first z) x := by
  unfold Channel.quadraticWeight
  have hs : ‖z-a • embed x‖^2 = (z 1)^2+‖first z-a • x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_two, add_comm]
  rw [hs, ← Real.exp_add]
  congr 1
  ring

theorem normalizer_embed (π : Measure (E[1])) (a : ℝ) (z : E[2]) :
    Channel.quadraticNormalizer (prior π) a z =
      Real.exp (-(z 1)^2/2) * Channel.quadraticNormalizer π a (first z) := by
  unfold Channel.quadraticNormalizer prior
  rw [integral_map measurable_embed.aemeasurable (by unfold Channel.quadraticWeight; fun_prop)]
  simp_rw [weight_embed]
  rw [integral_const_mul]

/-- Exact posterior identity on all spatial test points, with no positive
prior density assumption; the Gaussian coordinate cancels its own weight. -/
theorem posterior_embed (π : Measure (E[1])) [IsProbabilityMeasure π] (u : ℝ) (z : E[2]) :
    Channel.posterior (prior π) u z = (Channel.posterior π u (first z)).map embed := by
  let a := Real.exp u
  change Channel.quadraticTilt (prior π) a z = (Channel.quadraticTilt π a (first z)).map embed
  rw [Channel.quadraticTilt_eq_withDensity, Channel.quadraticTilt_eq_withDensity]
  ext s hs
  rw [Measure.map_apply measurable_embed hs, withDensity_apply _ hs,
    withDensity_apply _ (measurable_embed hs),
    ← lintegral_indicator hs, ← lintegral_indicator (measurable_embed hs), prior,
    lintegral_map (Measurable.ennreal_ofReal (by unfold Channel.quadraticWeight; fun_prop) |>.indicator hs)
      measurable_embed]
  apply lintegral_congr_ae
  filter_upwards with x
  by_cases hx : embed x ∈ s
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ embed ⁻¹' s from hx),
      weight_embed]
    have hn := normalizer_embed π a z
    change Channel.quadraticNormalizer (π.map embed) a z = _ at hn
    rw [hn, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  · simp only [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (show x ∉ embed ⁻¹' s from hx)]

theorem posteriorMean_embed (π : Measure (E[1])) [IsProbabilityMeasure π] (u : ℝ) (z : E[2]) :
    Channel.posteriorMean (prior π) u z = embed (Channel.posteriorMean π u (first z)) := by
  rw [Channel.posteriorMean_eq_integral, Channel.posteriorMean_eq_integral,
    posterior_embed, integral_map measurable_embed.aemeasurable (by fun_prop)]
  simp_rw [← embed.map_smul]
  exact embed.integral_comp_comm _

/-- The exact padded score in physical coordinates. -/
theorem physicalScore_embed (π : Measure (E[1])) [IsProbabilityMeasure π] (u : ℝ) (z : E[2]) :
    Oracle.physicalScore (prior π) u z =
      pair (Oracle.physicalScore π u (first z)) (-(z 1)/Oracle.noiseVariance u) := by
  unfold Oracle.physicalScore
  rw [posteriorMean_embed, first_smul]
  ext i
  have hi : i = (0 : Fin 2) ∨ i = (1 : Fin 2) := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · simp
  · simp only [pair_one, PiLp.smul_apply, PiLp.sub_apply, embed_one, zero_sub, smul_eq_mul]
    rw [← Oracle.noiseScale_sq]
    field_simp [(Oracle.noiseScale_pos u).ne']

/-- Lift a caller-supplied raw score nonadaptively in its analytic coordinate. -/
def score (s : ℝ → E[1] → E[1]) (r : ℝ) (z : E[2]) : E[2] :=
  pair (s r (first z)) (-(z 1)/r)

theorem measurable_score {s : ℝ → E[1] → E[1]} (hs : Measurable (Function.uncurry s)) :
    Measurable (Function.uncurry (score s)) := by
  change Measurable (Function.uncurry pair ∘ fun p : ℝ × E[2] =>
    (s p.1 (first p.2), -(p.2 1)/p.1))
  apply measurable_pair.comp
  apply Measurable.prodMk
  · exact hs.comp (measurable_fst.prodMk (measurable_first.comp measurable_snd))
  · exact ((measurable_coordinate (1 : Fin 2)).comp measurable_snd).neg.div measurable_fst

theorem score_error_embed (π : Measure (E[1])) [IsProbabilityMeasure π]
    (s : ℝ → E[1] → E[1]) (u : ℝ) (z : E[2]) :
    ‖score s (Oracle.noiseVariance u) z - Oracle.physicalScore (prior π) u z‖ =
    ‖s (Oracle.noiseVariance u) (first z) - Oracle.physicalScore π u (first z)‖ := by
  unfold score
  rw [physicalScore_embed]
  have ht : ∀ (x y : E[1]) (b : ℝ), pair x b - pair y b = embed (x-y) := by
    intro x y b
    ext i
    fin_cases i <;> simp
  rw [ht, embed.norm_map]

end SqrtDiffusion.Digestion.Padding
