import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import SqrtDiffusion.Posterior.DyadicKLCore
import SqrtDiffusion.Tests.MixedTimeJeffreys
import SqrtDiffusion.Posterior.ChannelPosteriorKL

/-!
# The real Euler family as exponential tilts of the starting posterior

Specialization of the abstract core `DyadicKLCore` to the Gaussian channel (manuscript
`lem:dyadic-kl-certificate`, proof; notation of `docs/implementation/T5-dyadic-kl.md`, Section 2).

For a cache `m̂`, `W y = e^s y - m̂` (`Tests.cachedSignal`), `r̂ = z - m̂`, `H̃ y = r̂·W y`,
`Φ̃ = Tests.cachedMixedTimeExponent s z m̂ v_+`, the posterior at the real Euler point with parameter `θ` is
`ν_θ = ν_{s,z}.tilted(θ Φ̃ + γ_θ H̃)` exactly.
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- `∫ f dμ` is unchanged by adding a constant to the exponent of a tilt of a probability measure. -/
theorem tilted_add_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable (fun ω => Real.exp (f ω)) μ) (c : ℝ) :
    μ.tilted (fun ω => f ω + c) = μ.tilted f := by
  have h := tilted_tilted hf (fun _ => c)
  have : IsProbabilityMeasure (μ.tilted f) := isProbabilityMeasure_tilted hf
  rw [tilted_const] at h
  exact h.symm

/-- The cached mixed-time exponent differs from the Euler tilt exponent by a constant. -/
theorem channelEulerTiltExponent_eq_cached (s : ℝ) (z cache : EuclideanSpace ℝ ι) {v : ℝ}
    (hv : 0 < v) (y : EuclideanSpace ℝ ι) :
    channelEulerTiltExponent prior s (Real.log v) z
        (channelPosteriorPairDisplacement prior s (s + Real.log v) z (Tests.cachedEulerPoint z cache v)) y =
      Tests.cachedMixedTimeExponent s z cache v y +
        (⟪z - Channel.posteriorMean prior s z,
            channelPosteriorPairDisplacement prior s (s + Real.log v) z
              (Tests.cachedEulerPoint z cache v)⟫ +
          ‖channelPosteriorPairDisplacement prior s (s + Real.log v) z
              (Tests.cachedEulerPoint z cache v)‖ ^ 2 / 2) := by
  set u := s + Real.log v with hu
  set x := Tests.cachedEulerPoint z cache v with hx
  set Δ := channelPosteriorPairDisplacement prior s u z x with hΔ
  have heqPoint : channelEulerPoint prior s (u - s) z Δ = x := by
    dsimp [Δ, channelPosteriorPairDisplacement, channelEulerPoint]
    module
  have h := channelEuler_quadratic_difference prior s (u - s) z Δ y
  rw [heqPoint, show s + (u - s) = u by ring] at h
  have hc := Tests.cachedMixedTimeExponent_eq_quadratic s z cache y hv
  have hl : u - s = Real.log v := by rw [hu]; ring
  rw [hl] at h
  dsimp [u, x] at h hc
  linarith

theorem integrable_exp_of_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ}
    (c : ℝ) (h : Integrable (fun ω => Real.exp (f ω + c)) μ) :
    Integrable (fun ω => Real.exp (f ω)) μ := by
  refine (h.div_const (Real.exp c)).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.exp_add]
  field_simp

theorem integrable_exp_cachedMixedTimeExponent (s : ℝ) (z cache : EuclideanSpace ℝ ι) {v : ℝ}
    (hv : 0 < v) :
    Integrable (fun y => Real.exp (Tests.cachedMixedTimeExponent s z cache v y))
      (Channel.posterior prior s z) := by
  have hint := integrable_exp_channelEulerTiltExponent prior s (Real.log v) z
    (channelPosteriorPairDisplacement prior s (s + Real.log v) z (Tests.cachedEulerPoint z cache v))
  have hfun := funext (channelEulerTiltExponent_eq_cached prior s z cache hv)
  rw [hfun] at hint
  exact integrable_exp_of_add_const _ hint

/-- The posterior at the real Euler point from a cache is the tilt of the starting posterior by the
cached mixed-time exponent. -/
theorem posterior_cachedEuler_eq_tilted (s : ℝ) (z cache : EuclideanSpace ℝ ι) {v : ℝ} (hv : 0 < v) :
    Channel.posterior prior (s + Real.log v) (Tests.cachedEulerPoint z cache v) =
      (Channel.posterior prior s z).tilted (Tests.cachedMixedTimeExponent s z cache v) := by
  have h := posterior_pair_eq_tilted prior s (s + Real.log v) z (Tests.cachedEulerPoint z cache v)
  rw [show s + Real.log v - s = Real.log v by ring] at h
  rw [h]
  have hfun := funext (channelEulerTiltExponent_eq_cached prior s z cache hv)
  rw [hfun]
  exact tilted_add_const (Channel.posterior prior s z)
    (integrable_exp_cachedMixedTimeExponent prior s z cache hv) _


/-! ### The family `ν_θ` -/

section Family

variable (s : ℝ) (z mhat : EuclideanSpace ℝ ι) (vp : ℝ)

/-- `H̃ y = r̂·W y`, the linear statistic (`r̂ = z - m̂`, `W y = e^s y - m̂`). -/
def klH (y : EuclideanSpace ℝ ι) : ℝ := ⟪Tests.cachedResidual z mhat, Tests.cachedSignal s mhat y⟫

/-- `Φ̃ = (v_+-1) H̃ - (v_+²-1)/2 |W|²`. -/
def klPhi (y : EuclideanSpace ℝ ι) : ℝ := Tests.cachedMixedTimeExponent s z mhat vp y

/-- The exponent `θ Φ̃ + γ_θ H̃` of the real Euler point with parameter `θ`. -/
def klExponent (θ : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  θ * klPhi s z mhat vp y + klGamma vp θ * klH s z mhat y

/-- The posterior at the real Euler point with parameter `θ`, started from the cache `m̂`. -/
def klPosterior (θ : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  Channel.posterior prior (s + Real.log (klScale vp θ))
    (Tests.cachedEulerPoint z mhat (klScale vp θ))

/-- `KL(ν_0 ‖ ν_θ)` as a real number. -/
def klPhiEntropy (θ : ℝ) : ℝ :=
  (klDiv (Channel.posterior prior s z) (klPosterior prior s z mhat vp θ)).toReal

/-- `E_θ Φ̃ - E_0 Φ̃` (the manuscript's `g_θ = E_θΦ`). -/
def klG (θ : ℝ) : ℝ :=
  ∫ y, klPhi s z mhat vp y ∂klPosterior prior s z mhat vp θ -
    ∫ y, klPhi s z mhat vp y ∂Channel.posterior prior s z

/-- `E_θ H̃ - E_0 H̃` (the manuscript's `k_θ = E_θH`). -/
def klK (θ : ℝ) : ℝ :=
  ∫ y, klH s z mhat y ∂klPosterior prior s z mhat vp θ -
    ∫ y, klH s z mhat y ∂Channel.posterior prior s z

variable {s z mhat vp}

theorem klExponent_eq_cached (hvp : 1 ≤ vp) {θ : ℝ} (hθ : 0 ≤ θ) (y : EuclideanSpace ℝ ι) :
    klExponent s z mhat vp θ y = Tests.cachedMixedTimeExponent s z mhat (klScale vp θ) y := by
  have hsq := klScale_sq hvp hθ
  unfold klExponent klPhi klH klGamma Tests.cachedMixedTimeExponent
  have h2 : klScale vp θ ^ 2 - 1 = θ * (vp ^ 2 - 1) := by rw [hsq]; ring
  rw [h2]
  ring

theorem klPosterior_eq_tilted (hvp : 1 ≤ vp) {θ : ℝ} (hθ : 0 ≤ θ) :
    klPosterior prior s z mhat vp θ =
      (Channel.posterior prior s z).tilted (klExponent s z mhat vp θ) := by
  unfold klPosterior
  rw [posterior_cachedEuler_eq_tilted prior s z mhat (by linarith [one_le_klScale hvp hθ])]
  congr 1
  exact (funext (klExponent_eq_cached hvp hθ)).symm

theorem integrable_exp_klExponent (hvp : 1 ≤ vp) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun y => Real.exp (klExponent s z mhat vp θ y)) (Channel.posterior prior s z) := by
  have := integrable_exp_cachedMixedTimeExponent prior s z mhat
    (v := klScale vp θ) (by linarith [one_le_klScale hvp hθ])
  exact this.congr (Filter.Eventually.of_forall fun y => by dsimp only; rw [klExponent_eq_cached hvp hθ])

theorem isProbabilityMeasure_klPosterior (θ : ℝ) :
    IsProbabilityMeasure (klPosterior prior s z mhat vp θ) := by
  unfold klPosterior
  infer_instance

theorem klPosterior_zero : klPosterior prior s z mhat vp 0 = Channel.posterior prior s z := by
  unfold klPosterior
  rw [klScale_zero]
  simp [Tests.cachedEulerPoint]

theorem klPosterior_one (hvp : 1 ≤ vp) :
    klPosterior prior s z mhat vp 1 =
      Channel.posterior prior (s + Real.log vp) (Tests.cachedEulerPoint z mhat vp) := by
  unfold klPosterior
  rw [klScale_one hvp]

section Integrability

theorem integrable_klH (t : ℝ) (w : EuclideanSpace ℝ ι) :
    Integrable (klH s z mhat) (Channel.posterior prior t w) :=
  ((Tests.memLp_cachedSignal prior s t w mhat 2).integrable (by norm_num)).const_inner
    (Tests.cachedResidual z mhat)

theorem integrable_klPhi (t : ℝ) (w : EuclideanSpace ℝ ι) :
    Integrable (klPhi s z mhat vp) (Channel.posterior prior t w) :=
  Tests.integrable_cachedMixedTimeExponent prior s t vp z mhat w

theorem integrable_klWsq (t : ℝ) (w : EuclideanSpace ℝ ι) :
    Integrable (fun y => ‖Tests.cachedSignal s mhat y‖ ^ 2) (Channel.posterior prior t w) :=
  (Tests.memLp_cachedSignal prior s t w mhat 2).integrable_norm_pow'

end Integrability

end Family


/-! ### Interval inequalities -/

section Intervals

variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {vp : ℝ}

theorem klExponent_sub (α β : ℝ) (y : EuclideanSpace ℝ ι) :
    klExponent s z mhat vp β y - klExponent s z mhat vp α y =
      (β - α) * klPhi s z mhat vp y + (klGamma vp β - klGamma vp α) * klH s z mhat y := by
  unfold klExponent
  ring

theorem integrable_klExponent (t : ℝ) (w : EuclideanSpace ℝ ι) (θ : ℝ) :
    Integrable (klExponent s z mhat vp θ) (Channel.posterior prior t w) :=
  ((integrable_klPhi prior t w).const_mul θ).add ((integrable_klH prior t w).const_mul _)

theorem integrable_klExponent_sub (t : ℝ) (w : EuclideanSpace ℝ ι) (α β : ℝ) :
    Integrable (fun y => klExponent s z mhat vp β y - klExponent s z mhat vp α y)
      (Channel.posterior prior t w) :=
  (integrable_klExponent (vp := vp) prior t w β).sub (integrable_klExponent prior t w α)

theorem integral_klExponent_sub (t : ℝ) (w : EuclideanSpace ℝ ι) (α β : ℝ) :
    ∫ y, (klExponent s z mhat vp β y - klExponent s z mhat vp α y) ∂Channel.posterior prior t w =
      (β - α) * ∫ y, klPhi s z mhat vp y ∂Channel.posterior prior t w +
        (klGamma vp β - klGamma vp α) * ∫ y, klH s z mhat y ∂Channel.posterior prior t w := by
  simp_rw [klExponent_sub]
  rw [integral_add ((integrable_klPhi prior t w).const_mul _) ((integrable_klH prior t w).const_mul _),
    integral_const_mul, integral_const_mul]

/-- Lower interval inequality: `(β-α) g_α + (γ_β-γ_α) k_α ≤ φ_β - φ_α`. -/
theorem klEntropy_sub_ge (hvp : 1 ≤ vp) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (β - α) * klG prior s z mhat vp α + (klGamma vp β - klGamma vp α) * klK prior s z mhat vp α ≤
      klPhiEntropy prior s z mhat vp β - klPhiEntropy prior s z mhat vp α := by
  have hmain := klTilted_sub_ge (μ := Channel.posterior prior s z)
    (f := klExponent s z mhat vp α) (f' := klExponent s z mhat vp β)
    (integrable_klExponent prior s z α) (integrable_klExponent prior s z β)
    (integrable_exp_klExponent prior hvp hα) (integrable_exp_klExponent prior hvp hβ)
    (by
      rw [← klPosterior_eq_tilted prior hvp hα]
      unfold klPosterior
      exact integrable_klExponent_sub prior _ _ α β)
  rw [← klPosterior_eq_tilted prior hvp hα, ← klPosterior_eq_tilted prior hvp hβ] at hmain
  unfold klPosterior at hmain
  rw [integral_klExponent_sub prior, integral_klExponent_sub prior] at hmain
  unfold klPhiEntropy klG klK klPosterior
  linarith

/-- Upper interval inequality: `φ_β - φ_α ≤ (β-α) g_β + (γ_β-γ_α) k_β`. -/
theorem klEntropy_sub_le (hvp : 1 ≤ vp) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    klPhiEntropy prior s z mhat vp β - klPhiEntropy prior s z mhat vp α ≤
      (β - α) * klG prior s z mhat vp β + (klGamma vp β - klGamma vp α) * klK prior s z mhat vp β := by
  have hmain := klTilted_sub_le (μ := Channel.posterior prior s z)
    (f := klExponent s z mhat vp α) (f' := klExponent s z mhat vp β)
    (integrable_klExponent prior s z α) (integrable_klExponent prior s z β)
    (integrable_exp_klExponent prior hvp hα) (integrable_exp_klExponent prior hvp hβ)
    (by
      rw [← klPosterior_eq_tilted prior hvp hβ]
      unfold klPosterior
      exact integrable_klExponent_sub prior _ _ α β)
  rw [← klPosterior_eq_tilted prior hvp hα, ← klPosterior_eq_tilted prior hvp hβ] at hmain
  unfold klPosterior at hmain
  rw [integral_klExponent_sub prior, integral_klExponent_sub prior] at hmain
  unfold klPhiEntropy klG klK klPosterior
  linarith

end Intervals


/-! ### The interior term: `φ_θ ≤ θ φ_1 + γ_θ k_θ` -/

section Interior

/-- Jensen for the power `x ↦ x^θ`, `0 ≤ θ ≤ 1`: `E e^{θΦ} ≤ (E e^Φ)^θ`. -/
theorem integral_exp_mul_le_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Φ : Ω → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΦ : Integrable (fun ω => Real.exp (Φ ω)) μ)
    (hΦθ : Integrable (fun ω => Real.exp (θ * Φ ω)) μ) :
    ∫ ω, Real.exp (θ * Φ ω) ∂μ ≤ (∫ ω, Real.exp (Φ ω) ∂μ) ^ θ := by
  have h := ConcaveOn.le_map_integral (μ := μ) (s := Set.Ici (0 : ℝ)) (g := fun x : ℝ => x ^ θ)
    (f := fun ω => Real.exp (Φ ω)) (Real.concaveOn_rpow hθ0 hθ1)
    ((Real.continuous_rpow_const hθ0).continuousOn) isClosed_Ici
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) hΦ
    (by
      refine hΦθ.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Function.comp_apply]
      rw [← Real.exp_mul, mul_comm])
  have heq : (fun ω => (Real.exp (Φ ω)) ^ θ) = fun ω => Real.exp (θ * Φ ω) := by
    funext ω
    rw [← Real.exp_mul, mul_comm]
  simpa only [heq] using h

theorem integrable_exp_mul_of_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Φ : Ω → ℝ} {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hΦm : AEStronglyMeasurable Φ μ)
    (hΦ : Integrable (fun ω => Real.exp (Φ ω)) μ) :
    Integrable (fun ω => Real.exp (θ * Φ ω)) μ := by
  refine ((integrable_const (1 - θ)).add (hΦ.const_mul θ)).mono'
    (Real.continuous_exp.comp_aestronglyMeasurable (hΦm.const_mul θ)) ?_
  filter_upwards [] with ω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp only [Pi.add_apply]
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Φ ω))
    (sub_nonneg.mpr hθ1) hθ0 (by ring : 1 - θ + θ = 1)
  simpa only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] using h

variable {s : ℝ} {z mhat : EuclideanSpace ℝ ι} {vp : ℝ}

theorem klExponent_one (hvp : 1 ≤ vp) : klExponent s z mhat vp 1 = klPhi s z mhat vp := by
  funext y
  simp [klExponent, klGamma_one hvp]

theorem klEntropy_one (hvp : 1 ≤ vp) :
    klPhiEntropy prior s z mhat vp 1 =
      Real.log (∫ y, Real.exp (klPhi s z mhat vp y) ∂Channel.posterior prior s z) -
        ∫ y, klPhi s z mhat vp y ∂Channel.posterior prior s z := by
  unfold klPhiEntropy
  rw [klPosterior_eq_tilted prior hvp zero_le_one, klExponent_one hvp]
  exact toReal_klDiv_tilted _ (integrable_klPhi prior s z)
    (by simpa only [klExponent_one hvp] using integrable_exp_klExponent prior hvp (zero_le_one' ℝ))

theorem klEntropy_nonneg (θ : ℝ) : 0 ≤ klPhiEntropy prior s z mhat vp θ :=
  ENNReal.toReal_nonneg

/-- **Interior bound**: `φ_θ ≤ θ φ_1 + γ_θ k_θ` for `0 ≤ θ ≤ 1`. -/
theorem klEntropy_le_interior (hvp : 1 ≤ vp) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    klPhiEntropy prior s z mhat vp θ ≤
      θ * klPhiEntropy prior s z mhat vp 1 + klGamma vp θ * klK prior s z mhat vp θ := by
  have hexpΦ : Integrable (fun y => Real.exp (klPhi s z mhat vp y)) (Channel.posterior prior s z) := by
    simpa only [klExponent_one hvp] using integrable_exp_klExponent prior hvp (zero_le_one' ℝ)
  have hexpθ : Integrable (fun y => Real.exp (θ * klPhi s z mhat vp y)) (Channel.posterior prior s z) :=
    integrable_exp_mul_of_le_one hθ0 hθ1 (integrable_klPhi prior s z).aestronglyMeasurable hexpΦ
  have hmain := klTilted_sub_ge (μ := Channel.posterior prior s z)
    (f := klExponent s z mhat vp θ) (f' := fun y => θ * klPhi s z mhat vp y)
    (integrable_klExponent prior s z θ) ((integrable_klPhi prior s z).const_mul θ)
    (integrable_exp_klExponent prior hvp hθ0) hexpθ
    (by
      rw [← klPosterior_eq_tilted prior hvp hθ0]
      unfold klPosterior
      have := ((integrable_klH prior (s + Real.log (klScale vp θ))
        (Tests.cachedEulerPoint z mhat (klScale vp θ)) (s := s) (z := z) (mhat := mhat)).const_mul
          (-klGamma vp θ))
      refine this.congr (Filter.Eventually.of_forall fun y => ?_)
      simp only [klExponent]
      ring)
  rw [← klPosterior_eq_tilted prior hvp hθ0] at hmain
  have hint : ∫ y, ((fun y => θ * klPhi s z mhat vp y) y - klExponent s z mhat vp θ y)
      ∂klPosterior prior s z mhat vp θ =
      -klGamma vp θ * ∫ y, klH s z mhat y ∂klPosterior prior s z mhat vp θ := by
    unfold klPosterior
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [klExponent]
    ring
  have hint0 : ∫ y, ((fun y => θ * klPhi s z mhat vp y) y - klExponent s z mhat vp θ y)
      ∂Channel.posterior prior s z =
      -klGamma vp θ * ∫ y, klH s z mhat y ∂Channel.posterior prior s z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [klExponent]
    ring
  rw [hint, hint0, toReal_klDiv_tilted _ ((integrable_klPhi prior s z).const_mul θ) hexpθ] at hmain
  have hJ := integral_exp_mul_le_rpow hθ0 hθ1 hexpΦ hexpθ
  have hZ : 0 < ∫ y, Real.exp (θ * klPhi s z mhat vp y) ∂Channel.posterior prior s z :=
    integral_exp_pos hexpθ
  have hZ1 : 0 < ∫ y, Real.exp (klPhi s z mhat vp y) ∂Channel.posterior prior s z :=
    integral_exp_pos hexpΦ
  have hlog : Real.log (∫ y, Real.exp (θ * klPhi s z mhat vp y) ∂Channel.posterior prior s z) ≤
      θ * Real.log (∫ y, Real.exp (klPhi s z mhat vp y) ∂Channel.posterior prior s z) := by
    have := Real.log_le_log hZ hJ
    rwa [Real.log_rpow hZ1] at this
  rw [integral_const_mul] at hmain
  have h1 := klEntropy_one (prior := prior) (s := s) (z := z) (mhat := mhat) hvp
  unfold klK
  unfold klPhiEntropy at h1 ⊢
  nlinarith [hmain, hlog, h1]

end Interior

end SqrtDiffusion.Posterior
