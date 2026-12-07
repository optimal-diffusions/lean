import SqrtDiffusion.Simulation.NestedOneCoinSignedTruncation
import SqrtDiffusion.Simulation.NestedOneCoinClipping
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

def conditionalStatistic (d m : ℕ) (f : DriftFunction d) (eta t : ℝ) (x : E d) (y : E d) : ℝ :=
  ∫ w, statistic d m f eta t x w ∂condDistrib id (proposal d m f eta t x) (skeletonLaw d m) y

theorem conditionalStatistic_integrable (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 ≤ t)
    (x : E d) (hU : Integrable (statistic d m f eta t x) (skeletonLaw d m)) :
    Integrable (conditionalStatistic d m f eta t x) (fallbackLaw d eta t x) := by
  let Y := proposal d m f eta t x
  let U := statistic d m f eta t x
  have hY := proposal_preserving d m f hf eta heta t ht x
  have hUm := measurable_statistic d m f hf eta t x
  have hJ : Integrable (fun p : E d × SkeletonSeed d m => U p.2)
      ((skeletonLaw d m).map (fun w => (Y w,w))) := by
    apply (integrable_map_measure (hUm.comp measurable_snd).aestronglyMeasurable
      (hY.measurable.prodMk measurable_id).aemeasurable).mpr
    exact hU
  have h := hJ.integral_condDistrib_map hY.measurable.aemeasurable measurable_id.aemeasurable
  rw [hY.map_eq] at h
  exact h

theorem conditionalStatistic_tested (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 ≤ t)
    (x : E d) (φ : E d → ℝ) (hφ : Measurable φ)
    (hφU : Integrable (fun w => φ (proposal d m f eta t x w) * statistic d m f eta t x w)
      (skeletonLaw d m)) :
    (∫ y, φ y * conditionalStatistic d m f eta t x y ∂fallbackLaw d eta t x) =
      ∫ w, φ (proposal d m f eta t x w) * statistic d m f eta t x w ∂skeletonLaw d m := by
  let Y := proposal d m f eta t x
  let U := statistic d m f eta t x
  let F : E d × SkeletonSeed d m → ℝ := fun p => φ p.1 * U p.2
  have hY := proposal_preserving d m f hf eta heta t ht x
  have hF : Measurable F := (hφ.comp measurable_fst).mul
    ((measurable_statistic d m f hf eta t x).comp measurable_snd)
  have hmap : Integrable F ((skeletonLaw d m).map (fun w => (Y w,w))) :=
    (integrable_map_measure hF.aestronglyMeasurable
      (hY.measurable.prodMk measurable_id).aemeasurable).mpr hφU
  have he := compProd_map_condDistrib (μ := skeletonLaw d m)
    hY.measurable.aemeasurable measurable_id.aemeasurable
  rw [hY.map_eq] at he
  have hi := Measure.integral_compProd (show Integrable F
    (fallbackLaw d eta t x ⊗ₘ condDistrib id Y (skeletonLaw d m)) by rw [he]; exact hmap)
  rw [he, integral_map (hY.measurable.prodMk measurable_id).aemeasurable hF.aestronglyMeasurable] at hi
  simpa only [F,U,Y,conditionalStatistic,integral_const_mul,id_eq] using hi.symm

theorem conditionalStatistic_norm_le (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 ≤ t)
    (x : E d) (hU : Integrable (statistic d m f eta t x) (skeletonLaw d m))
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    eLpNorm (conditionalStatistic d m f eta t x) p (fallbackLaw d eta t x) ≤
      eLpNorm (statistic d m f eta t x) p (skeletonLaw d m) := by
  have hY := proposal_preserving d m f hf eta heta t ht x
  have hC := conditionalStatistic_integrable d m f hf eta t heta ht x hU
  have he := condExp_ae_eq_integral_condDistrib_id hY.measurable hU
  have hn := eLpNorm_comp_measurePreserving hC.aestronglyMeasurable hY (p := p)
  calc
    _ = eLpNorm (fun w => conditionalStatistic d m f eta t x
        (proposal d m f eta t x w)) p (skeletonLaw d m) := hn.symm
    _ = _ := (eLpNorm_congr_ae he).symm
    _ ≤ _ := eLpNorm_condExp_le_eLpNorm _ hp

theorem fallbackLaw_eq_heat (d : ℕ) (eta t : ℝ) (heta : 0 < eta) (ht : 0 < t) (x : E d) :
    fallbackLaw d eta t x = (volume : Measure (E d)).withDensity
      (fun y => ENNReal.ofReal (heatDensity d (eta*t) (y-x))) := by
  simpa only [fallbackLaw,heatDensity,Oracle.affineGaussianDensity,sub_zero,mul_assoc] using
    Oracle.gaussian_affine_eq_withDensity (Real.sqrt (2*eta*t))
      (Real.sqrt_pos.mpr (by positivity)) x

theorem fallback_integrable_heat (d : ℕ) (eta t : ℝ) (heta : 0 < eta) (ht : 0 < t)
    (x : E d) (g : E d → ℝ) :
    Integrable g (fallbackLaw d eta t x) ↔
      Integrable (fun y => g y * heatDensity d (eta*t) (y-x)) volume := by
  rw [fallbackLaw_eq_heat d eta t heta ht x]
  have hρ : Measurable (fun y : E d => ENNReal.ofReal (heatDensity d (eta*t) (y-x))) :=
    ((measurable_heatDensity d).comp (measurable_const.prodMk
      (measurable_id.sub measurable_const))).ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hρ
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (heatDensity_pos d (mul_pos heta ht) _).le,smul_eq_mul,mul_comm]

theorem fallback_integral_heat_scaled (d : ℕ) (eta t : ℝ) (heta : 0 < eta) (ht : 0 < t)
    (x : E d) (g : E d → ℝ) :
    (∫ y, g y ∂fallbackLaw d eta t x) = ∫ y, g y * heatDensity d (eta*t) (y-x) := by
  have he : fallbackLaw d eta t x = fallbackLaw d 1 (eta*t) x := by
    simp only [fallbackLaw,mul_one,mul_assoc]
  rw [he]
  exact fallback_integral_heat d (eta*t) (mul_pos heta ht) x g

/-- The conditional mean is the literal signed partial divided by the true Gaussian density. -/
theorem conditionalStatistic_eq_partial_ratio (d m : ℕ) (f : DriftFunction d)
    (eta H β : ℝ) (heta : 0 < eta) (hβ : 0 ≤ β)
    (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Icc (0:ℝ) H, ∀ z, ‖f u z‖ ≤ β)
    (hs : (β/eta)^2*(eta*H)*2 ≤ 1/128) (x : E d) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) H) :
    ∀ᵐ y ∂(volume : Measure (E d)), conditionalStatistic d m f eta t x y =
      driftSignedEndpointPartial d (fun u z => eta⁻¹ • f (u/eta) z)
        (h := eta*t) x m y / heatDensity d (eta*t) (y-x) := by
  let D := driftSignedEndpointPartial d (fun u z => eta⁻¹ • f (u/eta) z) (h := eta*t) x m
  let C := conditionalStatistic d m f eta t x
  let q := fun y => heatDensity d (eta*t) (y-x)
  have h1 := statistic_finite_signed_identity d f eta H β heta hβ hf hb hs x m t ht
    (fun _ => 1) measurable_const 1 (fun _ => by simp)
  have hU : Integrable (statistic d m f eta t x) (skeletonLaw d m) := by simpa using h1.1
  have hD : Integrable D volume := by simpa [D] using h1.2.1
  have hC := conditionalStatistic_integrable d m f hf eta t heta ht.1.le x hU
  have hCq : Integrable (fun y => C y * q y) volume :=
    (fallback_integrable_heat d eta t heta ht.1 x C).mp hC
  have he : (fun y => C y * q y) =ᵐ[volume] D := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hCq hD
    intro S hS _
    let φ : E d → ℝ := S.indicator (fun _ => 1)
    have hφ : Measurable φ := measurable_const.indicator hS
    have hφb : ∀ y, |φ y| ≤ 1 := fun y => by
      by_cases hy : y ∈ S <;> simp [φ,hy]
    have hid := statistic_finite_signed_identity d f eta H β heta hβ hf hb hs x m t ht φ hφ 1 hφb
    have htest := conditionalStatistic_tested d m f hf eta t heta ht.1.le x φ hφ hid.1
    rw [fallback_integral_heat_scaled d eta t heta ht.1 x] at htest
    rw [hid.2.2] at htest
    have hleft : (fun y => φ y * C y * q y) = S.indicator (fun y => C y*q y) := by
      funext y; by_cases hy : y ∈ S <;> simp [φ,hy]
    have hright : (fun y => φ y * D y) = S.indicator D := by
      funext y; by_cases hy : y ∈ S <;> simp [φ,hy]
    change (∫ y, φ y * C y * q y) = ∫ y, φ y * D y at htest
    rw [hleft,hright,integral_indicator hS,integral_indicator hS] at htest
    exact htest
  filter_upwards [he] with y hy
  exact (eq_div_iff (ne_of_gt (heatDensity_pos d (mul_pos heta ht.1) _))).mpr hy

def conditionalClippingError (d m : ℕ) (f : DriftFunction d) (eta t : ℝ) (x : E d) (y : E d) : ℝ :=
  ∫ w, (acceptance (statistic d m f eta t x w) - statistic d m f eta t x w + 1/2)
    ∂condDistrib id (proposal d m f eta t x) (skeletonLaw d m) y

/-- Conditional averaging preserves the genuine shared-skeleton clipping budget. -/
theorem conditionalClippingError_sq_integral_le (d : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta H p β : ℝ)
    (heta : 0 < eta) (hp : 2 ≤ p) (hβ : 0 ≤ β)
    (hb : ∀ t ∈ Icc (0:ℝ) H, ∀ y, ‖f t y‖ ≤ β)
    (hrp : β^2*H/eta*p ≤ 1/50) (x : E d) (m : ℕ) (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) :
    Integrable (fun y => (conditionalClippingError d m f eta t x y)^2) (fallbackLaw d eta t x) ∧
    (∫ y, (conditionalClippingError d m f eta t x y)^2 ∂fallbackLaw d eta t x) ≤ (2:ℝ)^(-p-2) := by
  let U := statistic d m f eta t x
  let F := fun w => acceptance (U w) - U w + 1/2
  let C := conditionalClippingError d m f eta t x
  let Y := proposal d m f eta t x
  have hU : Measurable U := measurable_statistic d m f hf eta t x
  have hF : Measurable F := by
    exact ((measurable_const.min (measurable_const.max (hU.sub_const (1/2)))).sub hU).add_const (1/2)
  have hclip := statistic_clipping_error_integral d f hf eta H p β heta hp hβ hb hrp x m t ht
  have hF2 : MemLp F 2 (skeletonLaw d m) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hclip.1
  have hFi := hF2.integrable (by norm_num)
  have hY := proposal_preserving d m f hf eta heta t ht.1 x
  have hC : Integrable C (fallbackLaw d eta t x) := by
    have hj := hFi.comp_snd_map_prodMk hY.measurable.aemeasurable
    have h := hj.integral_condDistrib_map hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at h
    exact h
  have he := condExp_ae_eq_integral_condDistrib_id hY.measurable hFi
  have hLp : MemLp C 2 (fallbackLaw d eta t x) := by
    have h : MemLp (fun w => C (Y w)) 2 (skeletonLaw d m) :=
      (memLp_congr_ae he).mp (MemLp.condExp (m := MeasurableSpace.comap Y inferInstance) (by norm_num) hF2)
    rw [← hY.map_eq]
    exact (memLp_map_measure_iff (hY.map_eq.symm ▸ hC.aestronglyMeasurable) hY.aemeasurable).mpr h
  refine ⟨hLp.integrable_sq, ?_⟩
  have hj := integral_norm_condExp_rpow_le (μ := skeletonLaw d m)
    (m := MeasurableSpace.comap Y inferInstance) (p := 2) (by norm_num)
    (show Integrable (fun w => ‖F w‖^(2:ℝ)) (skeletonLaw d m) by
      simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hclip.1)
  have he2 : (fun w => ‖(skeletonLaw d m)[F | MeasurableSpace.comap Y inferInstance] w‖^(2:ℝ)) =ᵐ[skeletonLaw d m]
      fun w => (C (Y w))^2 := by
    filter_upwards [he] with w hw
    rw [hw]
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,C,conditionalClippingError,F,U,Y]
  rw [integral_congr_ae he2] at hj
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hj
  have hm := integral_map hY.aemeasurable
    (hY.map_eq.symm ▸ hLp.integrable_sq.aestronglyMeasurable)
  rw [hY.map_eq] at hm
  exact hm.trans_le (hj.trans hclip.2)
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

def conditionalAcceptance (d m : ℕ) (f : DriftFunction d) (eta t : ℝ) (x : E d) (y : E d) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (acceptWeight d m f eta t x w)
    ∂condDistrib id (proposal d m f eta t x) (skeletonLaw d m) y

theorem measurable_conditionalAcceptance (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (x : E d) :
    Measurable (conditionalAcceptance d m f eta t x) := by
  have hU := measurable_statistic d m f hf eta t x
  have hA : Measurable (fun w => ENNReal.ofReal (acceptWeight d m f eta t x w)) :=
    (measurable_const.min (measurable_const.max (hU.sub_const (1/2)))).ennreal_ofReal
  exact (hA.comp measurable_snd).lintegral_kernel_prod_right'

theorem accepted_proposal_withDensity (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 ≤ t) (x : E d) :
    ((skeletonLaw d m).withDensity (fun w => ENNReal.ofReal (acceptWeight d m f eta t x w))).map
      (proposal d m f eta t x) =
      (fallbackLaw d eta t x).withDensity (conditionalAcceptance d m f eta t x) := by
  let Y := proposal d m f eta t x
  let A := fun w => ENNReal.ofReal (acceptWeight d m f eta t x w)
  let κ := condDistrib id Y (skeletonLaw d m)
  have hY := proposal_preserving d m f hf eta heta t ht x
  have hU := measurable_statistic d m f hf eta t x
  have hA : Measurable A :=
    (measurable_const.min (measurable_const.max (hU.sub_const (1/2)))).ennreal_ofReal
  have he := compProd_map_condDistrib (μ := skeletonLaw d m)
    hY.measurable.aemeasurable measurable_id.aemeasurable
  rw [hY.map_eq] at he
  ext S hS
  rw [Measure.map_apply hY.measurable hS,withDensity_apply _ (hY.measurable hS),withDensity_apply _ hS]
  have hi := Measure.setLIntegral_compProd (μ := fallbackLaw d eta t x) (κ := κ)
    (hA.comp measurable_snd) hS MeasurableSet.univ
  rw [he] at hi
  simp only [Measure.restrict_univ] at hi
  rw [← lintegral_indicator (hS.prod MeasurableSet.univ),
    lintegral_map ((hA.comp measurable_snd).indicator (hS.prod MeasurableSet.univ))
      (hY.measurable.prodMk measurable_id)] at hi
  have hh : (fun w : SkeletonSeed d m => (S ×ˢ (univ : Set (SkeletonSeed d m))).indicator
      (fun p : E d × SkeletonSeed d m => A p.2) (Y w,id w)) = (Y ⁻¹' S).indicator A := by
    funext w; by_cases hw : Y w ∈ S <;> simp [hw]
  change (∫⁻ w : SkeletonSeed d m, (S ×ˢ (univ : Set (SkeletonSeed d m))).indicator
    (fun p : E d × SkeletonSeed d m => A p.2) (Y w,id w) ∂skeletonLaw d m) = _ at hi
  rw [hh,lintegral_indicator (hY.measurable hS)] at hi
  exact hi

theorem conditionalAcceptance_real_eq (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (x : E d) (y : E d) :
    (conditionalAcceptance d m f eta t x y).toReal =
      ∫ w, acceptWeight d m f eta t x w
        ∂condDistrib id (proposal d m f eta t x) (skeletonLaw d m) y := by
  have hU := measurable_statistic d m f hf eta t x
  have hA : Measurable (acceptWeight d m f eta t x) :=
    measurable_const.min (measurable_const.max (hU.sub_const (1/2)))
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun w => (acceptance_mem (statistic d m f eta t x w)).1)
    hA.aestronglyMeasurable).symm

theorem conditionalAcceptance_centered_identity (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 ≤ t)
    (x : E d) (hU : Integrable (statistic d m f eta t x) (skeletonLaw d m)) :
    ∀ᵐ y ∂fallbackLaw d eta t x,
      (conditionalAcceptance d m f eta t x y).toReal - conditionalStatistic d m f eta t x y + 1/2 =
        conditionalClippingError d m f eta t x y := by
  have hY := proposal_preserving d m f hf eta heta t ht x
  have h := (hU.comp_snd_map_prodMk hY.measurable.aemeasurable).condDistrib_ae_map
    hY.measurable.aemeasurable measurable_id.aemeasurable
  rw [hY.map_eq] at h
  filter_upwards [h] with y hy
  have hmU := measurable_statistic d m f hf eta t x
  have hmA : Measurable (acceptWeight d m f eta t x) :=
    measurable_const.min (measurable_const.max (hmU.sub_const (1/2)))
  have hA : Integrable (acceptWeight d m f eta t x)
      (condDistrib id (proposal d m f eta t x) (skeletonLaw d m) y) := by
    apply Integrable.of_bound hmA.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by
      change ‖acceptance (statistic d m f eta t x w)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (acceptance_mem _).1]
      exact (acceptance_mem _).2
  rw [conditionalAcceptance_real_eq d m f hf eta t x y]
  unfold conditionalStatistic conditionalClippingError
  have hA' : Integrable (fun w => acceptance (statistic d m f eta t x w))
      (condDistrib id (proposal d m f eta t x) (skeletonLaw d m) y) := hA
  have hadd := integral_add (hA'.sub hy) (integrable_const (1/2:ℝ))
  simp only [Pi.sub_apply] at hadd
  rw [hadd,integral_sub hA' hy]
  simp only [integral_const,probReal_univ,one_smul]
  rfl

/-- The true output has a Gaussian-relative density, including its independent fallback mass. -/
theorem outputLaw_conditional_density (d m : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (eta t : ℝ) (heta : 0 < eta) (ht : 0 < t) (x : E d) :
    outputLaw d m f eta t x = (fallbackLaw d eta t x).withDensity
      (fun y => conditionalAcceptance d m f eta t x y +
        ∫⁻ w, 1-ENNReal.ofReal (acceptWeight d m f eta t x w) ∂skeletonLaw d m) := by
  rw [outputLaw_mixture d m f hf eta t ht x,
    accepted_proposal_withDensity d m f hf eta t heta ht.le x]
  simpa only [Pi.add_def,withDensity_const] using
    (withDensity_add_left (μ := fallbackLaw d eta t x)
      (measurable_conditionalAcceptance d m f hf eta t x)
      (fun _ => ∫⁻ w, 1-ENNReal.ofReal (acceptWeight d m f eta t x w) ∂skeletonLaw d m)).symm
end SqrtDiffusion.Simulation.OneCoin
