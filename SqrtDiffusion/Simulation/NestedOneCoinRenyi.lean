import SqrtDiffusion.Simulation.NestedOneCoinConditionalDensity
import SqrtDiffusion.Simulation.NestedOneCoinRelativeTail
import SqrtDiffusion.Algorithm.Execution.CorrectorRetardedConditionalDensity
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
local instance (d m : ℕ) : StandardBorelSpace (SkeletonSeed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact StandardBorelSpace.prod
local instance (d : ℕ) (eta t : ℝ) (x : E d) : IsProbabilityMeasure (fallbackLaw d eta t x) := by
  unfold fallbackLaw
  infer_instance

/-- The literal one-coin output density expressed as a real function. -/
def realOutputDensity (d m : ℕ) (f : DriftFunction d) (eta t : ℝ) (x : E d) (y : E d) : ℝ :=
  (conditionalAcceptance d m f eta t x y).toReal + 1 -
    ∫ w, acceptWeight d m f eta t x w ∂skeletonLaw d m

/-- Centering is by the true unconditional clipping mean under the same Gaussian law. -/
theorem realOutputDensity_centered (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 ≤ t)
    (x : E d) (hU : Integrable (statistic d m f eta t x) (skeletonLaw d m))
    (hmean : (∫ w, statistic d m f eta t x w ∂skeletonLaw d m) = 1) :
    Integrable (conditionalClippingError d m f eta t x) (fallbackLaw d eta t x) ∧
    ∀ᵐ y ∂fallbackLaw d eta t x,
      realOutputDensity d m f eta t x y = conditionalStatistic d m f eta t x y +
        conditionalClippingError d m f eta t x y -
          ∫ z, conditionalClippingError d m f eta t x z ∂fallbackLaw d eta t x := by
  let μ := skeletonLaw d m
  let Y := proposal d m f eta t x
  let A := acceptWeight d m f eta t x
  let U := statistic d m f eta t x
  let F := fun w => A w - U w + 1/2
  have hY := proposal_preserving d m f hf eta heta t ht x
  have hmU := measurable_statistic d m f hf eta t x
  have hmA : Measurable A := measurable_const.min (measurable_const.max (hmU.sub_const (1/2)))
  have hA : Integrable A μ := by
    apply Integrable.of_bound hmA.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by
      change ‖acceptance (U w)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (acceptance_mem _).1]
      exact (acceptance_mem _).2
  have hF : Integrable F μ := (hA.sub hU).add (integrable_const _)
  have hCi := (hF.comp_snd_map_prodMk hY.measurable.aemeasurable).integral_condDistrib_map
    hY.measurable.aemeasurable measurable_id.aemeasurable
  rw [hY.map_eq] at hCi
  have hCmean : (∫ y, conditionalClippingError d m f eta t x y ∂fallbackLaw d eta t x) =
      (∫ w, A w ∂μ) - 1/2 := by
    change (∫ y, ∫ w, F w ∂condDistrib id Y μ y ∂fallbackLaw d eta t x) = _
    have hmF : Measurable F := (hmA.sub hmU).add_const _
    have hmap := hF.comp_snd_map_prodMk hY.measurable.aemeasurable
    have he := compProd_map_condDistrib (μ := μ) hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at he
    have hi := Measure.integral_compProd (show Integrable (fun p : E d × SkeletonSeed d m => F p.2)
      (fallbackLaw d eta t x ⊗ₘ condDistrib id Y μ) by rw [he]; exact hmap)
    rw [he,integral_map (f := fun p : E d × SkeletonSeed d m => F p.2)
      (hY.measurable.prodMk measurable_id).aemeasurable
      (hmF.comp measurable_snd).aestronglyMeasurable] at hi
    rw [← hi]
    change (∫ w, F w ∂μ) = _
    change (∫ w, (A-statistic d m f eta t x) w + (1/2:ℝ) ∂μ) = _
    rw [integral_add (hA.sub hU) (integrable_const _)]
    simp only [Pi.sub_apply]
    rw [integral_sub hA hU]
    simp only [integral_const,probReal_univ,one_smul]
    change (∫ w, A w ∂μ) - (∫ w, statistic d m f eta t x w ∂skeletonLaw d m) + 1/2 = _
    rw [hmean]
    ring
  refine ⟨hCi,?_⟩
  filter_upwards [conditionalAcceptance_centered_identity d m f hf eta t heta ht x hU] with y hy
  rw [hCmean]
  unfold realOutputDensity
  dsimp [A,μ] at *
  linarith
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
local instance (d m : ℕ) : StandardBorelSpace (SkeletonSeed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact StandardBorelSpace.prod
local instance (d : ℕ) (eta t : ℝ) (x : E d) : IsProbabilityMeasure (fallbackLaw d eta t x) := by
  unfold fallbackLaw
  infer_instance


/-- The one-coin Gaussian-relative density is the literal normalized real expression. -/
theorem outputLaw_real_density (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 < t)
    (x : E d) :
    outputLaw d m f eta t x = (fallbackLaw d eta t x).withDensity
      (fun y => ENNReal.ofReal (realOutputDensity d m f eta t x y)) := by
  let A := acceptWeight d m f eta t x
  have hmU := measurable_statistic d m f hf eta t x
  have hmA : Measurable A := measurable_const.min (measurable_const.max (hmU.sub_const (1/2)))
  have hAnon : ∀ w, 0 ≤ A w := fun w => (acceptance_mem _).1
  have hAle : ∀ w, A w ≤ 1 := fun w => (acceptance_mem _).2
  have hIA : Integrable A (skeletonLaw d m) := by
    apply Integrable.of_bound hmA.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hAnon w)]; exact hAle w
  have hLA : (∫⁻ w, ENNReal.ofReal (A w) ∂skeletonLaw d m) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : SkeletonSeed d m, (1:ℝ≥0∞) ∂skeletonLaw d m :=
        lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (hAle w)
      _ = 1 := by simp
  have hAint : ENNReal.ofReal (∫ w, A w ∂skeletonLaw d m) =
      ∫⁻ w, ENNReal.ofReal (A w) ∂skeletonLaw d m :=
    ofReal_integral_eq_lintegral_ofReal hIA (Eventually.of_forall hAnon)
  have hAmean : (∫ w, A w ∂skeletonLaw d m) ≤ 1 := ENNReal.ofReal_le_one.mp (by rw [hAint]; exact hLA)
  rw [outputLaw_conditional_density d m f hf eta t heta ht x,rejectionMass_eq d m f hf eta t x]
  congr 1
  funext y
  have hC : conditionalAcceptance d m f eta t x y ≤ 1 := by
    unfold conditionalAcceptance
    calc
      _ ≤ ∫⁻ _ : SkeletonSeed d m, (1:ℝ≥0∞) ∂condDistrib id (proposal d m f eta t x) (skeletonLaw d m) y :=
        lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (hAle w)
      _ = 1 := by simp
  have hCfin := ne_top_of_le_ne_top ENNReal.one_ne_top hC
  change conditionalAcceptance d m f eta t x y +
    (1-∫⁻ w, ENNReal.ofReal (A w) ∂skeletonLaw d m) = _
  rw [← hAint]
  unfold realOutputDensity
  rw [show (conditionalAcceptance d m f eta t x y).toReal + 1 -
      ∫ w, A w ∂skeletonLaw d m = (conditionalAcceptance d m f eta t x y).toReal +
      (1-∫ w, A w ∂skeletonLaw d m) by ring]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hAmean),
    ENNReal.ofReal_toReal hCfin]
  congr 1
  simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_sub (p := (1:ℝ)) (q := ∫ w, A w ∂skeletonLaw d m)
    (integral_nonneg hAnon)).symm
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The denominator for target-to-implemented chi-square is bounded below pointwise. -/
theorem realOutputDensity_ge_quarter (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) H) (y : E d) :
    1/4 ≤ realOutputDensity d m f eta t x y := by
  let A := acceptWeight d m f eta t x
  have hmU := measurable_statistic d m f hf eta t x
  have hmA : Measurable A := measurable_const.min (measurable_const.max (hmU.sub_const (1/2)))
  have hAnon : ∀ w, 0 ≤ A w := fun w => (acceptance_mem _).1
  have hAle : ∀ w, A w ≤ 1 := fun w => (acceptance_mem _).2
  have hIA : Integrable A (skeletonLaw d m) := by
    apply Integrable.of_bound hmA.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs,abs_of_nonneg (hAnon w)]; exact hAle w
  have hLA : (∫⁻ w, ENNReal.ofReal (A w) ∂skeletonLaw d m) ≤ 1 := by
    calc
      _ ≤ ∫⁻ _ : SkeletonSeed d m, (1:ℝ≥0∞) ∂skeletonLaw d m :=
        lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (hAle w)
      _ = 1 := by simp
  have hAint : ENNReal.ofReal (∫ w, A w ∂skeletonLaw d m) =
      ∫⁻ w, ENNReal.ofReal (A w) ∂skeletonLaw d m :=
    ofReal_integral_eq_lintegral_ofReal hIA (Eventually.of_forall hAnon)
  have hAmean : (∫ w, A w ∂skeletonLaw d m) ≤ 1 := ENNReal.ofReal_le_one.mp (by rw [hAint]; exact hLA)
  have hR := statistic_rejectionMass_ge d f hf eta H p β heta hp hβ hb hrp x m t ht
  rw [rejectionMass_eq d m f hf eta t x] at hR
  change ENNReal.ofReal (1/4:ℝ) ≤ 1-∫⁻ w, ENNReal.ofReal (A w) ∂skeletonLaw d m at hR
  rw [← hAint,← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 (integral_nonneg hAnon)] at hR
  have hreal : (1/4:ℝ) ≤ 1-∫ w, A w ∂skeletonLaw d m :=
    (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hAmean)).mp hR
  unfold realOutputDensity
  have hC := ENNReal.toReal_nonneg (a := conditionalAcceptance d m f eta t x y)
  dsimp [A] at hreal
  linarith
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

private theorem integral_centered_sq_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (e : Ω → ℝ)
    (he : Integrable e μ) (he2 : Integrable (fun y => (e y)^2) μ) :
    Integrable (fun y => (e y-∫ z, e z ∂μ)^2) μ ∧
    (∫ y, (e y-∫ z, e z ∂μ)^2 ∂μ) ≤ ∫ y, (e y)^2 ∂μ := by
  let c := ∫ z, e z ∂μ
  have hi : Integrable (fun y => (e y)^2 - 2*c*e y + c^2) μ :=
    (he2.sub (he.const_mul (2*c))).add (integrable_const _)
  have heq : (fun y => (e y-c)^2) = (fun y => (e y)^2 - 2*c*e y + c^2) := by
    funext y; ring
  refine ⟨by rw [heq]; exact hi,?_⟩
  change (∫ y, (e y-c)^2 ∂μ) ≤ _
  rw [heq]
  have hadd := integral_add (he2.sub (he.const_mul (2*c))) (integrable_const (c^2))
  simp only [Pi.sub_apply] at hadd
  rw [hadd,integral_sub he2 (he.const_mul (2*c)),integral_const_mul,integral_const]
  simp only [probReal_univ,one_smul]
  change (∫ y, (e y)^2 ∂μ) - 2*c*c+c^2 ≤ _
  nlinarith [sq_nonneg c]

/-- The exact centering removes the unconditional clipping mean without inflating its L2 budget. -/
theorem conditionalClippingError_centered_sq_le (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ)
    (ht : t ∈ Icc (0:ℝ) H) :
    Integrable (fun y => (conditionalClippingError d m f eta t x y -
      ∫ z, conditionalClippingError d m f eta t x z ∂fallbackLaw d eta t x)^2)
      (fallbackLaw d eta t x) ∧
    (∫ y, (conditionalClippingError d m f eta t x y -
      ∫ z, conditionalClippingError d m f eta t x z ∂fallbackLaw d eta t x)^2
        ∂fallbackLaw d eta t x) ≤ (2:ℝ)^(-p-2) := by
  let : IsProbabilityMeasure (fallbackLaw d eta t x) := by unfold fallbackLaw; infer_instance
  have hm := statistic_centered_memLp_of_rp d f hf eta H p β heta hp hβ hb hrp x m t ht
  have hi := (realOutputDensity_centered d m f hf eta t heta ht.1 x hm.2.2.1 hm.2.2.2).1
  have hs := conditionalClippingError_sq_integral_le d f hf eta H p β heta hp hβ hb hrp x m t ht
  have hc := integral_centered_sq_le (fallbackLaw d eta t x) _ hi hs.1
  exact ⟨hc.1,hc.2.trans hs.2⟩
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.OneCoin

private theorem integral_sq_le_of_eLpNorm_two_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : eLpNorm f 2 μ ≤ ENNReal.ofReal C) :
    Integrable (fun y => (f y)^2) μ ∧ (∫ y, (f y)^2 ∂μ) ≤ C^2 := by
  have hm : MemLp f 2 μ := hf.trans_lt ENNReal.ofReal_lt_top
  let F := hm.toLp f
  have hn : ‖F‖ ≤ C := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal hC)
  refine ⟨hm.integrable_sq,?_⟩
  calc
    _ = ∫ y, (F y)*(F y) ∂μ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hm] with y hy
      rw [hy]
      ring
    _ = ⟪F,F⟫ := rfl
    _ = ‖F‖^2 := real_inner_self_eq_norm_sq F
    _ ≤ C^2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The actual one-coin density error combines the literal infinite tail with centered clipping. -/
theorem realOutputDensity_error_sq (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hH : 0 < H) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (hs : (β/eta)^2*(eta*H)*2 ≤ 1/128)
    (x : E d) (m : ℕ) :
    ∃ (hg : Measurable (fun q : Icc (0:ℝ) (eta*H) × E d => eta⁻¹ • f (q.1.val/eta) q.2))
      (hgb : ∀ u ∈ Icc (0:ℝ) (eta*H), ∀ y, ‖eta⁻¹ • f (u/eta) y‖ ≤ β/eta),
    let F := fun y => driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
      (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y / heatDensity d (eta*H) (y-x)
    Integrable (fun y => (F y-realOutputDensity d m f eta H x y)^2) (fallbackLaw d eta H x) ∧
    (∫ y, (F y-realOutputDensity d m f eta H x y)^2 ∂fallbackLaw d eta H x) ≤
      2*((1/2:ℝ)^m)^2 + 2*(2:ℝ)^(-p-2) := by
  obtain ⟨hg,hgb,htail⟩ := signedDensity_relative_tail_scaled d f hf eta H β heta hH hβ hb hs x m
  refine ⟨hg,hgb,?_⟩
  dsimp only
  let G := fallbackLaw d eta H x
  let : IsProbabilityMeasure G := by dsimp [G]; unfold fallbackLaw; infer_instance
  let q := fun y => heatDensity d (eta*H) (y-x)
  let D := fun y => driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
    (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y
  let P := driftSignedEndpointPartial d (fun u z => eta⁻¹ • f (u/eta) z) (h := eta*H) x m
  let T := fun y => (D y-P y)/q y
  let C := conditionalClippingError d m f eta H x
  let E := fun y => C y-∫ z, C z ∂G
  let K := realOutputDensity d m f eta H x
  have hm := statistic_centered_memLp_of_rp d f hf eta H p β heta hp hβ hb hrp x m H ⟨hH.le,le_rfl⟩
  have hcenter := realOutputDensity_centered d m f hf eta H heta hH.le x hm.2.2.1 hm.2.2.2
  have hclip := conditionalClippingError_centered_sq_le d f hf eta H p β heta hp hβ hb hrp x m H ⟨hH.le,le_rfl⟩
  have hT : MemLp T 2 G := htail.trans_lt ENNReal.ofReal_lt_top
  have hTsq := integral_sq_le_of_eLpNorm_two_le G T ((1/2:ℝ)^m) (by positivity) htail
  have hEi : Integrable E G := hcenter.1.sub (integrable_const _)
  have hE : MemLp E 2 G := (memLp_two_iff_integrable_sq hEi.aestronglyMeasurable).mpr hclip.1
  have hac : G ≪ volume := by
    rw [show G = fallbackLaw d eta H x from rfl,fallbackLaw_eq_heat d eta H heta hH x]
    exact withDensity_absolutelyContinuous _ _
  have hpartial := hac.ae_eq (conditionalStatistic_eq_partial_ratio d m f eta H β heta hβ hf hb hs x H ⟨hH,le_rfl⟩)
  have he : (fun y => D y/q y-K y) =ᵐ[G] (fun y => T y-E y) := by
    filter_upwards [hcenter.2,hpartial] with y hcy hpy
    change K y = conditionalStatistic d m f eta H x y + C y - ∫ z, C z ∂G at hcy
    change conditionalStatistic d m f eta H x y = P y/q y at hpy
    rw [hcy,hpy]
    dsimp [T,E]
    rw [sub_div]
    ring
  have herror := (hT.sub hE).integrable_sq
  have he2 : (fun y => (D y/q y-K y)^2) =ᵐ[G] (fun y => (T y-E y)^2) :=
    he.fun_comp (fun z => z^2)
  refine ⟨herror.congr he2.symm,?_⟩
  change (∫ y, (D y/q y-K y)^2 ∂G) ≤ _
  rw [integral_congr_ae he2]
  calc
    _ ≤ ∫ y, 2*(T y)^2+2*(E y)^2 ∂G :=
      integral_mono herror ((hTsq.1.const_mul 2).add (hclip.1.const_mul 2))
        (fun y => by change (T y-E y)^2 ≤ _; nlinarith [sq_nonneg (T y+E y)])
    _ = 2*(∫ y, (T y)^2 ∂G)+2*(∫ y, (E y)^2 ∂G) := by
      rw [integral_add (hTsq.1.const_mul 2) (hclip.1.const_mul 2),integral_const_mul,integral_const_mul]
    _ ≤ _ := by linarith [hTsq.2,hclip.2]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

/-- The target-to-implemented chi-square integrand has its actual output denominator. -/
theorem realOutputDensity_target_chi_integral (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hH : 0 < H) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (hs : (β/eta)^2*(eta*H)*2 ≤ 1/128)
    (x : E d) (m : ℕ) :
    ∃ (hg : Measurable (fun q : Icc (0:ℝ) (eta*H) × E d => eta⁻¹ • f (q.1.val/eta) q.2))
      (hgb : ∀ u ∈ Icc (0:ℝ) (eta*H), ∀ y, ‖eta⁻¹ • f (u/eta) y‖ ≤ β/eta),
    let F := fun y => driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
      (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y / heatDensity d (eta*H) (y-x)
    Integrable (fun y => (F y-realOutputDensity d m f eta H x y)^2 / realOutputDensity d m f eta H x y) (fallbackLaw d eta H x) ∧
    (∫ y, (F y-realOutputDensity d m f eta H x y)^2 / realOutputDensity d m f eta H x y ∂fallbackLaw d eta H x) ≤
      8*((1/2:ℝ)^m)^2 + 8*(2:ℝ)^(-p-2) := by
  obtain ⟨hg,hgb,hi,he⟩ := realOutputDensity_error_sq d f hf eta H p β heta hH hp hβ hb hrp hs x m
  refine ⟨hg,hgb,?_⟩
  dsimp only
  let F := fun y => driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
    (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y / heatDensity d (eta*H) (y-x)
  let K := realOutputDensity d m f eta H x
  let G := fallbackLaw d eta H x
  change Integrable (fun y => (F y-K y)^2) G at hi
  have hK : ∀ y, 1/4 ≤ K y := realOutputDensity_ge_quarter d f hf eta H p β heta hp hβ hb hrp x m H ⟨hH.le,le_rfl⟩
  have hmK : Measurable K :=
    ((measurable_conditionalAcceptance d m f hf eta H x).ennreal_toReal.add_const 1).sub_const _
  have hbound (y : E d) : (F y-K y)^2/K y ≤ 4*(F y-K y)^2 := by
    apply (div_le_iff₀ (by linarith [hK y] : 0 < K y)).mpr
    nlinarith [sq_nonneg (F y-K y),mul_nonneg (sq_nonneg (F y-K y)) (sub_nonneg.mpr (hK y))]
  have hint : Integrable (fun y => (F y-K y)^2/K y) G := by
    apply (hi.const_mul 4).mono' (by
      have hh := hi.aestronglyMeasurable.mul hmK.inv.aestronglyMeasurable
      change AEStronglyMeasurable (fun y => (F y-K y)^2*(K y)⁻¹) G at hh
      simpa only [div_eq_mul_inv] using hh)
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith [hK y]))]
      exact hbound y
  refine ⟨hint,?_⟩
  calc
    _ ≤ ∫ y, 4*(F y-K y)^2 ∂G := integral_mono hint (hi.const_mul 4) hbound
    _ = 4*(∫ y, (F y-K y)^2 ∂G) := integral_const_mul _ _
    _ ≤ _ := by dsimp [F,K,G] at *; linarith
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

private theorem rn_square_log_le_weighted_error {Ω : Type*} [MeasurableSpace Ω]
    (G P Q : Measure Ω) [IsProbabilityMeasure G] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (F K : Ω → ℝ) (hFm : Measurable F) (hKm : Measurable K)
    (hFn : ∀ᵐ y ∂G, 0 ≤ F y) (hKp : ∀ y, 0 < K y)
    (hFi : Integrable F G) (hKi : Integrable K G)
    (hFmass : (∫ y, F y ∂G) = 1) (hKmass : (∫ y, K y ∂G) = 1)
    (hP : P = G.withDensity (fun y => ENNReal.ofReal (F y)))
    (hQ : Q = G.withDensity (fun y => ENNReal.ofReal (K y)))
    (herror : Integrable (fun y => (F y-K y)^2/K y) G) :
    P ≪ Q ∧ Integrable (fun y => ((P.rnDeriv Q y).toReal)^2) Q ∧
    Real.log (∫ y, ((P.rnDeriv Q y).toReal)^2 ∂Q) ≤ ∫ y, (F y-K y)^2/K y ∂G := by
  have hPG : P ≪ G := by rw [hP]; exact withDensity_absolutelyContinuous _ _
  have hGQ : G ≪ Q := by
    rw [hQ]
    exact withDensity_absolutelyContinuous' hKm.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hKp y)).ne')
  have hQG : Q ≪ G := by rw [hQ]; exact withDensity_absolutelyContinuous _ _
  have hRN := Measure.rnDeriv_withDensity_right_of_absolutelyContinuous hPG
    hKm.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun y => (ENNReal.ofReal_pos.mpr (hKp y)).ne')
    (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  rw [← hQ] at hRN
  have hRNG : P.rnDeriv G =ᵐ[G] fun y => ENNReal.ofReal (F y) := by
    rw [hP]; exact Measure.rnDeriv_withDensity G hFm.ennreal_ofReal
  have hratio : (fun y => (P.rnDeriv Q y).toReal) =ᵐ[G] fun y => F y/K y := by
    filter_upwards [hRN,hRNG,hFn] with y hy hgy hfy
    rw [hy,hgy,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_ofReal (hKp y).le,
      ENNReal.toReal_ofReal hfy]
    ring
  have hratioQ := hQG.ae_eq hratio
  have halg (y : Ω) : (F y)^2/K y = (F y-K y)^2/K y + 2*F y-K y := by
    field_simp [(hKp y).ne']; ring
  have hF2 : Integrable (fun y => (F y)^2/K y) G := by
    have hh := (herror.add (hFi.const_mul 2)).sub hKi
    exact hh.congr (Eventually.of_forall fun y => (halg y).symm)
  have hiRatio : Integrable (fun y => (F y/K y)^2) Q := by
    rw [hQ,integrable_withDensity_iff hKm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply hF2.congr
    exact Eventually.of_forall fun y => by
      change (F y)^2/K y = (F y/K y)^2*(ENNReal.ofReal (K y)).toReal
      rw [ENNReal.toReal_ofReal (hKp y).le]
      field_simp [(hKp y).ne']
  have heRN : (fun y => ((P.rnDeriv Q y).toReal)^2) =ᵐ[Q] fun y => (F y/K y)^2 :=
    hratioQ.fun_comp (fun z => z^2)
  have hiRN := hiRatio.congr heRN.symm
  have heq : (∫ y, ((P.rnDeriv Q y).toReal)^2 ∂Q) =
      1 + ∫ y, (F y-K y)^2/K y ∂G := by
    rw [integral_congr_ae heRN,hQ,
      integral_withDensity_eq_integral_toReal_smul hKm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hh : (fun y => (ENNReal.ofReal (K y)).toReal • (F y/K y)^2) =
        (fun y => (F y-K y)^2/K y + 2*F y-K y) := by
      funext y
      rw [ENNReal.toReal_ofReal (hKp y).le,smul_eq_mul]
      rw [← halg y]
      field_simp [(hKp y).ne']
    rw [hh]
    have hsub := integral_sub (herror.add (hFi.const_mul 2)) hKi
    simp only [Pi.add_apply] at hsub
    rw [hsub,integral_add herror (hFi.const_mul 2),integral_const_mul,hFmass,hKmass]
    ring
  refine ⟨hPG.trans hGQ,hiRN,?_⟩
  rw [heq]
  have hn : 0 ≤ ∫ y, (F y-K y)^2/K y ∂G :=
    integral_nonneg fun y => div_nonneg (sq_nonneg _) (hKp y).le
  have hh := Real.log_le_sub_one_of_pos (by linarith : 0 < 1+∫ y, (F y-K y)^2/K y ∂G)
  linarith
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
local instance (d m : ℕ) : StandardBorelSpace (SkeletonSeed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact StandardBorelSpace.prod
local instance (d : ℕ) (eta t : ℝ) (x : E d) : IsProbabilityMeasure (fallbackLaw d eta t x) := by
  unfold fallbackLaw
  infer_instance


/-- Finite order-two Renyi control in the target-to-implemented direction, for an identified signed target. -/
theorem signedDensity_to_output_renyi_bound (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hH : 0 < H) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (hs : (β/eta)^2*(eta*H)*2 ≤ 1/128)
    (x : E d) (m : ℕ)
    (hg : Measurable (fun q : Icc (0:ℝ) (eta*H) × E d => eta⁻¹ • f (q.1.val/eta) q.2))
    (hgb : ∀ u ∈ Icc (0:ℝ) (eta*H), ∀ y, ‖eta⁻¹ • f (u/eta) y‖ ≤ β/eta)
    (P : Measure (E d)) [IsProbabilityMeasure P]
    (hpositive : ∀ᵐ y ∂(volume : Measure (E d)), 0 ≤
      driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
        (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y)
    (hmass : (∫ y, driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
        (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y) = 1)
    (hTarget : P = (volume : Measure (E d)).withDensity (fun y => ENNReal.ofReal
      (driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
        (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x y))) :
    P ≪ outputLaw d m f eta H x ∧
    Integrable (fun y => ((P.rnDeriv (outputLaw d m f eta H x) y).toReal)^2)
      (outputLaw d m f eta H x) ∧
    Real.log (∫ y, ((P.rnDeriv (outputLaw d m f eta H x) y).toReal)^2
      ∂outputLaw d m f eta H x) ≤ 8*((1/2:ℝ)^m)^2+8*(2:ℝ)^(-p-2) := by
  let ρ := driftSignedEndpointDensity d (fun u z => eta⁻¹ • f (u/eta) z)
    (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x
  let q := fun y => heatDensity d (eta*H) (y-x)
  let F := fun y => ρ y/q y
  let G := fallbackLaw d eta H x
  let K := realOutputDensity d m f eta H x
  let Q := outputLaw d m f eta H x
  let : IsProbabilityMeasure G := by dsimp [G]; unfold fallbackLaw; infer_instance
  let : IsProbabilityMeasure Q := isProbabilityMeasure_outputLaw d m f hf eta H x
  have hρm : Measurable ρ := (Lp.stronglyMeasurable
    (driftSignedEndpointSeries d (fun u z => eta⁻¹ • f (u/eta) z)
      (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x)).measurable
  have hρi : Integrable ρ volume := integrable_driftSignedEndpointDensity d _
    (mul_pos heta hH) (div_nonneg hβ heta.le) hg hgb x
  have hqm : Measurable q := (measurable_heatDensity d).comp
    (measurable_const.prodMk (measurable_id.sub measurable_const))
  have hqp (y : E d) : 0 < q y := heatDensity_pos d (mul_pos heta hH) _
  have hFm : Measurable F := hρm.div hqm
  have hKm : Measurable K :=
    ((measurable_conditionalAcceptance d m f hf eta H x).ennreal_toReal.add_const 1).sub_const _
  have hKlow : ∀ y, 1/4 ≤ K y := realOutputDensity_ge_quarter d f hf eta H p β heta hp hβ hb hrp x m H ⟨hH.le,le_rfl⟩
  have hKp (y : E d) : 0 < K y := by linarith [hKlow y]
  have hGheat := fallbackLaw_eq_heat d eta H heta hH x
  have hac : G ≪ volume := by rw [show G = fallbackLaw d eta H x from rfl,hGheat]; exact withDensity_absolutelyContinuous _ _
  have hFn : ∀ᵐ y ∂G, 0 ≤ F y := by
    filter_upwards [hac.ae_le hpositive] with y hy
    exact div_nonneg hy (hqp y).le
  have hcancel (y : E d) : F y*q y = ρ y := div_mul_cancel₀ _ (hqp y).ne'
  have hFi : Integrable F G := by
    rw [show G = fallbackLaw d eta H x from rfl,fallback_integrable_heat d eta H heta hH x F]
    exact hρi.congr (Eventually.of_forall fun y => (hcancel y).symm)
  have hFmass : (∫ y, F y ∂G) = 1 := by
    rw [show G = fallbackLaw d eta H x from rfl,fallback_integral_heat_scaled d eta H heta hH x F]
    exact (integral_congr_ae (Eventually.of_forall hcancel)).trans hmass
  have hPG : P = G.withDensity (fun y => ENNReal.ofReal (F y)) := by
    rw [hTarget,show G = fallbackLaw d eta H x from rfl,hGheat,← withDensity_mul volume hqm.ennreal_ofReal hFm.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards [hpositive] with y hy
    change ENNReal.ofReal (ρ y) = ENNReal.ofReal (q y)*ENNReal.ofReal (F y)
    rw [← ENNReal.ofReal_mul (hqp y).le]
    congr 1
    exact (mul_comm (q y) (F y)).trans (hcancel y) |>.symm
  have hQG : Q = G.withDensity (fun y => ENNReal.ofReal (K y)) := outputLaw_real_density d m f hf eta H heta hH x
  have hKi : Integrable K G := by
    apply Integrable.of_bound hKm.aestronglyMeasurable 2
    exact Eventually.of_forall fun y => by
      have hC : conditionalAcceptance d m f eta H x y ≤ 1 := by
        unfold conditionalAcceptance
        calc
          _ ≤ ∫⁻ _ : SkeletonSeed d m, (1:ℝ≥0∞) ∂condDistrib id (proposal d m f eta H x) (skeletonLaw d m) y :=
            lintegral_mono fun w => ENNReal.ofReal_le_one.mpr (acceptance_mem _).2
          _ = 1 := by simp
      have hCreal : (conditionalAcceptance d m f eta H x y).toReal ≤ 1 :=
        (ENNReal.toReal_mono ENNReal.one_ne_top hC).trans_eq (by simp)
      have hA : 0 ≤ (∫ w, acceptance (statistic d m f eta H x w) ∂skeletonLaw d m) :=
        integral_nonneg (fun w => (acceptance_mem (statistic d m f eta H x w)).1)
      rw [Real.norm_eq_abs,abs_of_pos (hKp y)]
      dsimp [K,realOutputDensity]
      change (conditionalAcceptance d m f eta H x y).toReal+1-
        (∫ w, acceptance (statistic d m f eta H x w) ∂skeletonLaw d m) ≤ 2
      linarith
  have hKmass : (∫ y, K y ∂G) = 1 := by
    have hh : (∫ _ : E d, (1:ℝ) ∂Q) = 1 := by simp
    rw [hQG,integral_withDensity_eq_integral_toReal_smul hKm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hh
    simpa only [ENNReal.toReal_ofReal (hKp _).le,smul_eq_mul,mul_one] using hh
  obtain ⟨hg',hgb',herror,hbound⟩ := realOutputDensity_target_chi_integral d f hf eta H p β heta hH hp hβ hb hrp hs x m
  have hr := rn_square_log_le_weighted_error G P Q F K hFm hKm hFn hKp hFi hKi hFmass hKmass hPG hQG herror
  exact ⟨hr.1,hr.2.1,hr.2.2.trans hbound⟩
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Simulation.OneCoin
variable {d : ℕ} {L : Type*} [MeasurableSpace L]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : L → EuclideanSpace ℝ (Fin d)) (stored : L → CorrectorStored J (Fin d))
variable (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
variable (hscore : Measurable (Function.uncurry score))
variable (μ : Measure L) [IsProbabilityMeasure μ]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "H" => correctorClock eta h
local notation "Q" => auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local instance : IsProbabilityMeasure Q := isProbabilityMeasure_auxiliaryTilt hJ s h eta R z m stored score heta hh hR hz hm hp hscore μ
local notation "κ" => condDistrib (Prod.snd : L × VectorPath 0 H (Fin d) → VectorPath 0 H (Fin d)) Prod.fst Q
local notation "D" => stateDrift hJ s h eta R z m stored score

set_option maxHeartbeats 800000 in
/-- Actual retained-label endpoint versus the implemented one-coin output, in target-to-output direction.
The logarithm is the finite order-two Renyi expression; its RN square is genuinely integrable. -/
theorem conditionalEndpoint_oneCoin_renyi_bound (hH : 0 < H) (p : ℝ) (horder : 2 ≤ p)
    (hrp : R^2*H/eta*p ≤ 1/50) (hsmall : (R/eta)^2*(eta*H)*2 ≤ 1/128) (M : ℕ) :
    ∀ᵐ label ∂μ,
    let t : Icc (0:ℝ) H := ⟨H,⟨hH.le,le_rfl⟩⟩
    let P := (κ label).map (fun path => Real.sqrt (2*eta) • path t)
    let K := outputLaw d M (D label) eta H 0
    P ≪ K ∧ Integrable (fun y => ((P.rnDeriv K y).toReal)^2) K ∧
      Real.log (∫ y, ((P.rnDeriv K y).toReal)^2 ∂K) ≤
        8*((1/2:ℝ)^M)^2+8*(2:ℝ)^(-p-2) := by
  filter_upwards [signedStateDensity_properties hJ s h eta R z m stored score
    heta hh hR hz hm hp hscore μ hsmall] with label hlabel
  let t : Icc (0:ℝ) H := ⟨H,⟨hH.le,le_rfl⟩⟩
  let P := (κ label).map (fun path => Real.sqrt (2*eta) • path t)
  have hEval : Measurable (fun path : VectorPath 0 H (Fin d) => path t) := ContinuousMap.measurable_eval t
  have hPmeas := hEval.const_smul (Real.sqrt (2*eta))
  change Measurable (fun path : VectorPath 0 H (Fin d) => Real.sqrt (2*eta) • path t) at hPmeas
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hPmeas.aemeasurable).mpr inferInstance
  have hD : Measurable (Function.uncurry (D label)) :=
    (measurable_stateDrift hJ s h eta R z m stored score hz hm hp hscore).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hDb : ∀ u ∈ Icc (0:ℝ) H, ∀ y, ‖D label u y‖ ≤ R :=
    fun u _ y => norm_stateDrift_le hJ s h eta R z m stored score heta hR label u y
  have hρ := hlabel t hH
  exact signedDensity_to_output_renyi_bound d (D label) hD eta H p R heta hH horder hR
    hDb hrp hsmall 0 M
    ((measurable_normalizedDrift hJ s h eta R z m stored score hz hm hp hscore label).comp
      (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd))
    (fun u _ y => norm_normalizedDrift_le hJ s h eta R z m stored score heta hR label u y)
    P hρ.2.2.1 hρ.2.1 hρ.2.2.2.symm
end SqrtDiffusion.Algorithm.Execution.CorrectorV3
