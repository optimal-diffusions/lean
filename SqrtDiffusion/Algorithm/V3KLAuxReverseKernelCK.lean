import SqrtDiffusion.Diffusion.PosteriorResampling
import SqrtDiffusion.Oracle.LocalizationBridge

/-! # Strength-one posterior resampling: localization form and Chapman–Kolmogorov

The strength-one posterior resampling kernel over a step `δ` is the localization kernel at
precision `e^{2δ}-1`. Started from the channel law `q_s`, the pair law of the starting point
and the endpoint is an explicit Gaussian-channel pair law, and one further strength-one step
from the endpoint gives the pair law over the concatenated step (Chapman–Kolmogorov).
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL.Aux

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- The strength-one noise coefficient `√(1-e^{-2δ})`. -/
def oneNoise (δ : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-δ) ^ 2)

theorem oneNoise_rot {δ : ℝ} (hδ : 0 ≤ δ) : Real.exp (-δ) ^ 2 + oneNoise δ ^ 2 = 1 := by
  have h1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h0 : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  rw [oneNoise, Real.sq_sqrt (by nlinarith)]
  ring

theorem oneNoise_pos {δ : ℝ} (hδ : 0 < δ) : 0 < oneNoise δ := by
  apply Real.sqrt_pos.mpr
  have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  nlinarith [Real.exp_pos (-δ)]

theorem queryScale_exp_two_mul_sub_one (δ : ℝ) :
    Oracle.queryScale (Real.exp (2 * δ) - 1) = Real.exp δ := by
  rw [Oracle.queryScale, show 1 + (Real.exp (2 * δ) - 1) = Real.exp δ ^ 2 by
    rw [sq, ← Real.exp_add]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos δ).le

omit [Fintype ι] in
/-- The strength-one posterior resampling step is the coupled query of the localization
coupling at precision `e^{2δ}-1`. -/
theorem posteriorResamplingValue_one_eq_coupledQuery (u δ : ℝ) (hδ : 0 ≤ δ) (z X g : E) :
    Diffusion.posteriorResamplingValue 1 u δ z X g =
      Oracle.coupledQuery u (Real.exp (2 * δ) - 1) z X g := by
  have he : Real.exp (2 * δ) = Real.exp δ ^ 2 := by rw [sq, ← Real.exp_add]; ring_nf
  have hinv : (Real.exp δ)⁻¹ = Real.exp (-δ) := (Real.exp_neg δ).symm
  have hprod : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
  have hc1 : Real.exp (-δ) * (Real.exp (2 * δ) - 1) = Real.exp δ - Real.exp (-δ) := by
    rw [he]
    linear_combination (Real.exp δ) * hprod
  have hnn : 0 ≤ Real.exp (2 * δ) - 1 := by
    have := Real.one_le_exp (by linarith : 0 ≤ 2 * δ)
    linarith
  have hc2 : Real.exp (-δ) * Real.sqrt (Real.exp (2 * δ) - 1) = oneNoise δ := by
    rw [oneNoise, ← Real.sqrt_sq (Real.exp_pos (-δ)).le, ← Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (Real.exp_pos (-δ)).le]
    congr 1
    rw [he]
    linear_combination (Real.exp (-δ) * Real.exp δ + 1) * hprod
  have hm : (-1 : ℝ) * δ = -δ := by ring
  rw [Diffusion.posteriorResamplingValue, Oracle.coupledQuery, Oracle.estimateQuery,
    queryScale_exp_two_mul_sub_one, hinv, hm, ← hc1,
    show Real.sqrt (1 - Real.exp (-δ) ^ 2) = oneNoise δ from rfl, ← hc2]
  module

/-- Kernel form of `posteriorResamplingValue_one_eq_coupledQuery`. -/
theorem posteriorResamplingKernel_one_eq_localizationKernel (prior : Measure E)
    [IsProbabilityMeasure prior] (u δ : ℝ) (hδ : 0 ≤ δ) :
    Diffusion.posteriorResamplingKernel prior 1 u δ =
      Oracle.localizationKernel prior u (Real.exp (2 * δ) - 1) := by
  ext1 z
  rw [Diffusion.posteriorResamplingKernel_apply, Oracle.localizationKernel_apply]
  congr 1
  funext p
  exact posteriorResamplingValue_one_eq_coupledQuery u δ hδ z p.1 p.2

/-- The explicit Gaussian-channel pair law of `(Z_s, Z_{s+δ})`. -/
def chanPair (prior : Measure E) (s δ : ℝ) : Measure (E × E) :=
  (prior.prod ((γ).prod γ)).map (fun p : E × (E × E) =>
    (Real.exp s • p.1 + p.2.1,
      Real.exp (s + δ) • p.1 + Real.exp (-δ) • p.2.1 + oneNoise δ • p.2.2))

theorem measurable_chanPairMap (s δ : ℝ) :
    Measurable (fun p : E × (E × E) =>
      (Real.exp s • p.1 + p.2.1,
        Real.exp (s + δ) • p.1 + Real.exp (-δ) • p.2.1 + oneNoise δ • p.2.2)) := by
  fun_prop

instance chanPair_isProbability (prior : Measure E) [IsProbabilityMeasure prior] (s δ : ℝ) :
    IsProbabilityMeasure (chanPair prior s δ) := by
  unfold chanPair
  infer_instance

theorem outputLaw_compProd_oneKernel (prior : Measure E) [IsProbabilityMeasure prior]
    (s δ : ℝ) (hδ : 0 ≤ δ) :
    Channel.outputLaw prior s ⊗ₘ Diffusion.posteriorResamplingKernel prior 1 s δ =
      chanPair prior s δ := by
  rw [posteriorResamplingKernel_one_eq_localizationKernel prior s δ hδ,
    Oracle.outputLaw_compProd_localizationKernel, Oracle.localizationCoupling_eq_map, chanPair]
  congr 1
  funext p
  refine Prod.ext rfl ?_
  change Oracle.coupledQuery s (Real.exp (2 * δ) - 1) (Real.exp s • p.1 + p.2.1) p.1 p.2.2 = _
  rw [← posteriorResamplingValue_one_eq_coupledQuery s δ hδ, Diffusion.posteriorResamplingValue,
    show (-1 : ℝ) * δ = -δ by ring, oneNoise]
  have hprod : Real.exp (-δ) * Real.exp δ = 1 := by rw [← Real.exp_add]; simp
  have hc : Real.exp (-δ) * Real.exp s + (Real.exp δ - Real.exp (-δ)) * Real.exp s =
      Real.exp (s + δ) := by
    rw [Real.exp_add]; ring
  have key : Real.exp (-δ) • (Real.exp s • p.1 + p.2.1) +
      (Real.exp δ - Real.exp (-δ)) • (Real.exp s • p.1) =
      (Real.exp (-δ) * Real.exp s + (Real.exp δ - Real.exp (-δ)) * Real.exp s) • p.1 +
        Real.exp (-δ) • p.2.1 := by module
  rw [key, hc]

/-- The observation and an untouched noise coordinate. -/
theorem observation_noise_product (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    (prior.prod ((γ).prod γ)).map (fun p : E × (E × E) =>
      (Real.exp u • p.1 + p.2.1, p.2.2)) = (Channel.outputLaw prior u).prod γ := by
  have hout : Channel.outputLaw prior u =
      (prior.prod γ).map (fun p : E × E => Real.exp u • p.1 + p.2) := by
    have h := congrArg (Measure.map Prod.fst) (Channel.posterior_disintegration prior u)
    rw [← Measure.fst, Measure.fst_compProd, Channel.jointLaw_eq_map,
      Measure.map_map measurable_fst (by fun_prop)] at h
    exact h
  have h := Measure.map_prod_map (prior.prod γ) γ
    (f := fun p : E × E => Real.exp u • p.1 + p.2) (g := id) (by fun_prop) measurable_id
  rw [Measure.map_id] at h
  rw [hout, ← Measure.prodAssoc_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  exact h.symm

/-- Bridge form: `Z_s = e^{-δ} Z_{s+δ} + √(1-e^{-2δ}) H` with `H` independent of `Z_{s+δ}`. -/
theorem chanPair_eq_bridge (prior : Measure E) [IsProbabilityMeasure prior]
    (s δ : ℝ) (hδ : 0 ≤ δ) :
    chanPair prior s δ = ((Channel.outputLaw prior (s + δ)).prod γ).map
      (fun p : E × E => (Real.exp (-δ) • p.1 + oneNoise δ • p.2, p.1)) := by
  set ρ := Real.exp (-δ)
  set σ := oneNoise δ
  have hrot : ρ ^ 2 + σ ^ 2 = 1 := oneNoise_rot hδ
  have hR : (prior.prod ((γ).prod γ)).map (Prod.map id (Oracle.gaussianBridgeRotation ρ σ)) =
      prior.prod ((γ).prod γ) :=
    ((MeasurePreserving.id prior).prod
      (Oracle.measurePreserving_gaussianBridgeRotation (ι := ι) ρ σ hrot)).map_eq
  have hscale : ρ * Real.exp (s + δ) = Real.exp s := by
    simp only [ρ]
    rw [← Real.exp_add]
    ring_nf
  rw [← observation_noise_product prior (s + δ),
    Measure.map_map (by fun_prop) (by fun_prop), chanPair]
  conv_lhs => rw [← hR]
  rw [Measure.map_map (measurable_chanPairMap s δ)
      (measurable_id.prodMap (Oracle.gaussianBridgeRotation ρ σ).continuous.measurable)]
  congr 1
  funext p
  apply Prod.ext
  · change Real.exp s • p.1 + (ρ • p.2.1 + σ • p.2.2) =
      ρ • (Real.exp (s + δ) • p.1 + p.2.1) + σ • p.2.2
    rw [← hscale]
    module
  · change Real.exp (s + δ) • p.1 + ρ • (ρ • p.2.1 + σ • p.2.2) + σ • (σ • p.2.1 - ρ • p.2.2) =
      Real.exp (s + δ) • p.1 + p.2.1
    have key : ρ • (ρ • p.2.1 + σ • p.2.2) + σ • (σ • p.2.1 - ρ • p.2.2) =
        (ρ ^ 2 + σ ^ 2) • p.2.1 := by module
    rw [add_assoc, key, hrot, one_smul]

/-- One further step from the second coordinate of a pair law. -/
def pairStep (π : Measure (E × E)) (κ : Kernel E E) : Measure (E × E) :=
  (π ⊗ₘ κ.comap Prod.snd measurable_snd).map (fun p => (p.1.1, p.2))

theorem pairStep_map_bridge (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Kernel E E) [IsMarkovKernel κ] (φ : E × E → E) (hφ : Measurable φ) :
    pairStep ((μ.prod γ).map (fun p => (φ p, p.1))) κ =
      ((μ ⊗ₘ κ).prod γ).map (fun q : (E × E) × E => (φ (q.1.1, q.2), q.1.2)) := by
  have hpm : Measurable (fun p : E × E => (φ p, p.1)) := hφ.prodMk measurable_fst
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun q : (E × E) × E => f (φ (q.1.1, q.2), q.1.2)) :=
    hf.comp ((hφ.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd)
  have hgm : Measurable (fun q : (E × E) × E => (φ (q.1.1, q.2), q.1.2)) := by fun_prop
  have h3 : Measurable (fun r : (E × E) × E => f (φ r.1, r.2)) :=
    hf.comp ((hφ.comp measurable_fst).prodMk measurable_snd)
  have h1 : Measurable (fun r : (E × E) × E => f (r.1.1, r.2)) :=
    hf.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable (fun r : E × E => ∫⁻ y, f (r.1, y) ∂(κ.comap Prod.snd measurable_snd) r) :=
    Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.snd measurable_snd)
      (f := fun r : (E × E) × E => f (r.1.1, r.2)) h1
  rw [pairStep, lintegral_map hf (measurable_fst.fst.prodMk measurable_snd),
    Measure.lintegral_compProd (f := fun r : (E × E) × E => f (r.1.1, r.2)) h1,
    lintegral_map h2 hpm]
  simp only [Kernel.comap_apply]
  rw [lintegral_prod _ ?ae1, lintegral_map hf hgm, lintegral_prod _ hg.aemeasurable,
    Measure.lintegral_compProd (f := fun r : E × E => ∫⁻ h, f (φ (r.1, h), r.2) ∂γ)
      (Measurable.lintegral_prod_right hg)]
  · apply lintegral_congr
    intro z
    exact lintegral_lintegral_swap (μ := γ) (ν := κ z) (f := fun h y => f (φ (z, h), y))
      (by
        exact ((hf.comp ((hφ.comp (measurable_const.prodMk measurable_fst)).prodMk
      measurable_snd))).aemeasurable)
  · exact (Measurable.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
      (f := fun r : (E × E) × E => f (φ r.1, r.2)) h3).aemeasurable

theorem map_prod_id' {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure δ) [SFinite μ] [SFinite ν] {f : α → β} (hf : Measurable f) :
    (μ.map f).prod ν = (μ.prod ν).map (Prod.map f id) := by
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]

theorem prod_map_id' {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    (μ : Measure δ) (ν : Measure α) [SFinite μ] [SFinite ν] {f : α → β} (hf : Measurable f) :
    μ.prod (ν.map f) = (μ.prod ν).map (Prod.map id f) := by
  rw [← Measure.map_prod_map _ _ measurable_id hf, Measure.map_id]

/-- Two independent strength-one noise steps combine into one. Coordinates `((g, h'), h)`. -/
theorem gaussian_two_step {ρ1 σ1 ρ2 σ2 σ12 : ℝ} (h1 : ρ1 ^ 2 + σ1 ^ 2 = 1)
    (h2 : ρ2 ^ 2 + σ2 ^ 2 = 1) (h12 : (ρ1 * ρ2) ^ 2 + σ12 ^ 2 = 1) (hσ : 0 < σ12) :
    (((γ).prod γ).prod γ).map (fun q : (E × E) × E =>
      (ρ1 • q.1.1 + σ1 • q.2, ρ2 • q.1.1 + σ2 • q.1.2)) =
    ((γ).prod γ).map (fun p : E × E => (p.1, (ρ1 * ρ2) • p.1 + σ12 • p.2)) := by
  have hA := measurePreserving_prodAssoc (γ) (γ) (γ)
  have hSw : MeasurePreserving (Prod.map (id : E → E) (Prod.swap : E × E → E × E))
      ((γ).prod ((γ).prod γ)) ((γ).prod ((γ).prod γ)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have hS := (MeasurePreserving.symm MeasurableEquiv.prodAssoc hA).comp (hSw.comp hA)
  have hR : MeasurePreserving (Prod.map (Oracle.gaussianBridgeRotation (ι := ι) ρ1 σ1) id)
      (((γ).prod γ).prod γ) (((γ).prod γ).prod γ) :=
    (Oracle.measurePreserving_gaussianBridgeRotation ρ1 σ1 h1).prod (MeasurePreserving.id _)
  have hmixrot : (ρ2 * σ1 / σ12) ^ 2 + (σ2 / σ12) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_pos hσ 2).ne']
    linear_combination ρ2 ^ 2 * h1 + h2 - h12
  have hmix : MeasurePreserving (fun z : E × E => (ρ2 * σ1 / σ12) • z.1 + (σ2 / σ12) • z.2)
      ((γ).prod γ) γ := Posterior.measurePreserving_gaussianMix _ _ hmixrot
  have hΦ := ((MeasurePreserving.id (γ)).prod hmix).comp hA
  have ha : σ12 * (ρ2 * σ1 / σ12) = ρ2 * σ1 := by field_simp
  have hb : σ12 * (σ2 / σ12) = σ2 := by field_simp
  calc
    _ = (((γ).prod γ).prod γ).map ((fun q : (E × E) × E =>
          (ρ1 • q.1.1 + σ1 • q.1.2, ρ2 • q.1.1 + σ2 • q.2)) ∘
          (MeasurableEquiv.prodAssoc.symm ∘ (Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc))) := by
      rfl
    _ = (((γ).prod γ).prod γ).map (fun q : (E × E) × E =>
          (ρ1 • q.1.1 + σ1 • q.1.2, ρ2 • q.1.1 + σ2 • q.2)) := by
      rw [← Measure.map_map (by fun_prop) hS.measurable, hS.map_eq]
    _ = (((γ).prod γ).prod γ).map ((fun q : (E × E) × E =>
          (ρ1 • q.1.1 + σ1 • q.1.2, ρ2 • q.1.1 + σ2 • q.2)) ∘
          Prod.map (Oracle.gaussianBridgeRotation (ι := ι) ρ1 σ1) id) := by
      rw [← Measure.map_map (by fun_prop) hR.measurable, hR.map_eq]
    _ = (((γ).prod γ).prod γ).map ((fun p : E × E => (p.1, (ρ1 * ρ2) • p.1 + σ12 • p.2)) ∘
          (Prod.map id (fun z : E × E => (ρ2 * σ1 / σ12) • z.1 + (σ2 / σ12) • z.2) ∘
            MeasurableEquiv.prodAssoc)) := by
      congr 1
      funext q
      simp only [Function.comp_apply, Prod.map_apply, id_eq,
        MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
      apply Prod.ext
      · change ρ1 • (ρ1 • q.1.1 + σ1 • q.1.2) + σ1 • (σ1 • q.1.1 - ρ1 • q.1.2) = q.1.1
        have key : ρ1 • (ρ1 • q.1.1 + σ1 • q.1.2) + σ1 • (σ1 • q.1.1 - ρ1 • q.1.2) =
            (ρ1 ^ 2 + σ1 ^ 2) • q.1.1 := by module
        rw [key, h1, one_smul]
      · change ρ2 • (ρ1 • q.1.1 + σ1 • q.1.2) + σ2 • q.2 =
          (ρ1 * ρ2) • q.1.1 + σ12 • ((ρ2 * σ1 / σ12) • q.1.2 + (σ2 / σ12) • q.2)
        rw [smul_add σ12, smul_smul σ12, smul_smul σ12, ha, hb]
        module
    _ = _ := by
      rw [← Measure.map_map (by fun_prop) hΦ.measurable, hΦ.map_eq]

/-- Chapman–Kolmogorov for strength-one posterior resampling from the channel law. -/
theorem pairStep_chanPair (prior : Measure E) [IsProbabilityMeasure prior]
    (s δ1 δ2 : ℝ) (h1 : 0 ≤ δ1) (h2 : 0 < δ2) :
    pairStep (chanPair prior s δ1) (Diffusion.posteriorResamplingKernel prior 1 (s + δ1) δ2) =
      chanPair prior s (δ1 + δ2) := by
  have hFt := measurable_chanPairMap (ι := ι) (s + δ1) δ2
  have hexp : Real.exp (-δ1) * Real.exp (-δ2) = Real.exp (-(δ1 + δ2)) := by
    rw [← Real.exp_add]; ring_nf
  have h12 : (Real.exp (-δ1) * Real.exp (-δ2)) ^ 2 + oneNoise (δ1 + δ2) ^ 2 = 1 := by
    rw [hexp]; exact oneNoise_rot (by linarith)
  have hG := gaussian_two_step (ι := ι) (oneNoise_rot h1) (oneNoise_rot h2.le) h12
    (oneNoise_pos (by linarith))
  have hscale : Real.exp (-δ1) * Real.exp (s + δ1) = Real.exp s := by
    rw [← Real.exp_add]; ring_nf
  have hA := measurePreserving_prodAssoc prior ((γ).prod γ) (γ)
  have hP : (prior.prod ((γ).prod γ)).prod γ =
      (prior.prod (((γ).prod γ).prod γ)).map MeasurableEquiv.prodAssoc.symm :=
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc hA).map_eq.symm
  have hOut : Measurable (fun p : E × (E × E) =>
      (Real.exp s • p.1 + p.2.1, Real.exp (s + (δ1 + δ2)) • p.1 + p.2.2)) := by fun_prop
  rw [chanPair_eq_bridge prior s δ1 h1,
    pairStep_map_bridge _ _ (fun p : E × E => Real.exp (-δ1) • p.1 + oneNoise δ1 • p.2)
      (by fun_prop),
    outputLaw_compProd_oneKernel prior (s + δ1) δ2 h2.le, chanPair]
  rw [map_prod_id' _ _ hFt,
    Measure.map_map (by fun_prop) (hFt.prodMap measurable_id), hP,
    Measure.map_map (by fun_prop) (by fun_prop)]
  calc
    _ = (prior.prod (((γ).prod γ).prod γ)).map ((fun p : E × (E × E) =>
          (Real.exp s • p.1 + p.2.1, Real.exp (s + (δ1 + δ2)) • p.1 + p.2.2)) ∘
          Prod.map id (fun q : (E × E) × E =>
            (Real.exp (-δ1) • q.1.1 + oneNoise δ1 • q.2,
              Real.exp (-δ2) • q.1.1 + oneNoise δ2 • q.1.2))) := by
      congr 1
      funext p
      simp only [Function.comp_apply, Prod.map_apply, id_eq, MeasurableEquiv.prodAssoc,
        MeasurableEquiv.coe_mk, MeasurableEquiv.symm_mk, Equiv.prodAssoc_symm_apply]
      apply Prod.ext
      · change Real.exp (-δ1) • (Real.exp (s + δ1) • p.1 + p.2.1.1) + oneNoise δ1 • p.2.2 =
          Real.exp s • p.1 + (Real.exp (-δ1) • p.2.1.1 + oneNoise δ1 • p.2.2)
        rw [← hscale]
        module
      · change Real.exp (s + δ1 + δ2) • p.1 + Real.exp (-δ2) • p.2.1.1 + oneNoise δ2 • p.2.1.2 =
          Real.exp (s + (δ1 + δ2)) • p.1 + (Real.exp (-δ2) • p.2.1.1 + oneNoise δ2 • p.2.1.2)
        rw [show s + δ1 + δ2 = s + (δ1 + δ2) by ring]
        module
    _ = (prior.prod (((γ).prod γ).map (fun p : E × E =>
          (p.1, (Real.exp (-δ1) * Real.exp (-δ2)) • p.1 + oneNoise (δ1 + δ2) • p.2)))).map
          (fun p : E × (E × E) =>
            (Real.exp s • p.1 + p.2.1, Real.exp (s + (δ1 + δ2)) • p.1 + p.2.2)) := by
      rw [← hG, ← Measure.map_map hOut (by fun_prop), prod_map_id' _ _ (by fun_prop)]
    _ = _ := by
      rw [prod_map_id' _ _ (by fun_prop), Measure.map_map hOut (by fun_prop)]
      congr 1
      funext p
      simp only [Function.comp_apply]
      rw [hexp]
      apply Prod.ext
      · rfl
      change Real.exp (s + (δ1 + δ2)) • p.1 +
          (Real.exp (-(δ1 + δ2)) • p.2.1 + oneNoise (δ1 + δ2) • p.2.2) =
        Real.exp (s + (δ1 + δ2)) • p.1 + Real.exp (-(δ1 + δ2)) • p.2.1 +
          oneNoise (δ1 + δ2) • p.2.2
      rw [add_assoc]

end SqrtDiffusion.Algorithm.V3KL.Aux
