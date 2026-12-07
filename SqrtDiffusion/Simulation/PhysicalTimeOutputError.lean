import SqrtDiffusion.Simulation.PhysicalTimeOutputDensity
import SqrtDiffusion.Simulation.PhysicalTimeTargetRelativeTail

/-! Conditional clipping and centering, on the original physical sampler seed.
Proofs adapt the checked conditional-Jensen and centering arguments in
NestedOneCoinConditionalDensity and NestedOneCoinRenyi. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

local instance (d m : ℕ) : StandardBorelSpace (Seed d m) := by
  let : StandardBorelSpace (Fin m → StepSeed d) :=
    @StandardBorelSpace.pi_countable (Fin m) inferInstance (fun _ => StepSeed d)
      (fun _ => inferInstance) (fun _ => inferInstance)
  let : StandardBorelSpace (GaussianCoinSeed × E d) := StandardBorelSpace.prod
  let : StandardBorelSpace (E d × GaussianCoinSeed × E d) := StandardBorelSpace.prod
  exact StandardBorelSpace.prod

def conditionalSeedClippingError (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (y : E d) : ℝ :=
  ∫ w, (acceptance (seedStatistic d m f eta alpha t gamma w) -
    seedStatistic d m f eta alpha t gamma w + 1/2)
    ∂condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y

/-- Conditional averaging preserves the actual clipping-square budget. -/
theorem conditionalSeedClippingError_sq_integral_le (d m : ℕ)
    (f : ℝ → E d → E d) (hf : Measurable (Function.uncurry f))
    (beta p : ℝ) (hb : 0 ≤ beta) (hp : 2 ≤ p) (hfb : ∀ u z, ‖f u z‖ ≤ beta)
    {eta alpha H : ℝ} (heta : 0 < eta) (halpha : 0 ≤ alpha)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) H) (gamma : ℝ → E d) (hg : Measurable gamma)
    (hsmall : momentFactor eta H beta p ≤ 1/5) :
    Integrable (fun y => (conditionalSeedClippingError d m f eta alpha t gamma y)^2)
      (referenceLaw d eta alpha gamma 0 t (gamma 0)) ∧
    (∫ y, (conditionalSeedClippingError d m f eta alpha t gamma y)^2
      ∂referenceLaw d eta alpha gamma 0 t (gamma 0)) ≤ (2:ℝ)^(-p-2) := by
  let U := seedStatistic d m f eta alpha t gamma
  let F := fun w => acceptance (U w) - U w + 1/2
  let C := conditionalSeedClippingError d m f eta alpha t gamma
  let Y := proposalEndpoint d m f eta alpha t gamma
  have hU : Measurable U := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hF : Measurable F := by
    exact ((measurable_const.min (measurable_const.max (hU.sub_const (1/2)))).sub hU).add_const (1/2)
  have hclip := seedStatistic_clipping_error_integral d m f hf beta p hb hp hfb heta halpha t ht gamma hg hsmall
  have hF2 : MemLp F 2 (seedLaw d m) :=
    (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mpr hclip.1
  have hFi := hF2.integrable (by norm_num)
  have hY := proposalEndpoint_preserving d m f hf heta halpha t ht.1 gamma hg
  have hC : Integrable C (referenceLaw d eta alpha gamma 0 t (gamma 0)) := by
    have hj := hFi.comp_snd_map_prodMk hY.measurable.aemeasurable
    have h := hj.integral_condDistrib_map hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at h
    exact h
  have he := condExp_ae_eq_integral_condDistrib_id hY.measurable hFi
  have hLp : MemLp C 2 (referenceLaw d eta alpha gamma 0 t (gamma 0)) := by
    have h : MemLp (fun w => C (Y w)) 2 (seedLaw d m) :=
      (memLp_congr_ae he).mp (MemLp.condExp (m := MeasurableSpace.comap Y inferInstance) (by norm_num) hF2)
    rw [← hY.map_eq]
    exact (memLp_map_measure_iff (hY.map_eq.symm ▸ hC.aestronglyMeasurable) hY.aemeasurable).mpr h
  refine ⟨hLp.integrable_sq, ?_⟩
  have hj := integral_norm_condExp_rpow_le (μ := seedLaw d m)
    (m := MeasurableSpace.comap Y inferInstance) (p := 2) (by norm_num)
    (show Integrable (fun w => ‖F w‖^(2:ℝ)) (seedLaw d m) by
      simpa only [Real.rpow_two,Real.norm_eq_abs,sq_abs] using hclip.1)
  have he2 : (fun w => ‖(seedLaw d m)[F | MeasurableSpace.comap Y inferInstance] w‖^(2:ℝ)) =ᵐ[seedLaw d m]
      fun w => (C (Y w))^2 := by
    filter_upwards [he] with w hw
    rw [hw]
    simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,C,conditionalSeedClippingError,F,U,Y]
  rw [integral_congr_ae he2] at hj
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at hj
  have hm := integral_map hY.aemeasurable
    (hY.map_eq.symm ▸ hLp.integrable_sq.aestronglyMeasurable)
  rw [hY.map_eq] at hm
  exact hm.trans_le (hj.trans hclip.2)

/-- The conditional acceptance and actual statistic differ by the literal clipping error. -/
theorem conditionalSeedAcceptance_centered_identity (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hU : Integrable (seedStatistic d m f eta alpha t gamma) (seedLaw d m)) :
    ∀ᵐ y ∂referenceLaw d eta alpha gamma 0 t (gamma 0),
      (conditionalSeedAcceptance d m f eta alpha t gamma y).toReal -
        conditionalSeedStatistic d m f eta alpha t gamma y + 1/2 =
          conditionalSeedClippingError d m f eta alpha t gamma y := by
  have hY := proposalEndpoint_preserving d m f hf heta halpha t ht gamma hg
  have h := (hU.comp_snd_map_prodMk hY.measurable.aemeasurable).condDistrib_ae_map
    hY.measurable.aemeasurable measurable_id.aemeasurable
  rw [hY.map_eq] at h
  filter_upwards [h] with y hy
  have hmU := measurable_seedStatistic d m f hf eta alpha t gamma hg
  have hmA : Measurable (seedAcceptWeight d m f eta alpha t gamma) :=
    measurable_const.min (measurable_const.max (hmU.sub_const (1/2)))
  have hA : Integrable (seedAcceptWeight d m f eta alpha t gamma)
      (condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y) := by
    apply Integrable.of_bound hmA.aestronglyMeasurable 1
    exact Eventually.of_forall fun w => by
      change ‖acceptance (seedStatistic d m f eta alpha t gamma w)‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (acceptance_mem _).1]
      exact (acceptance_mem _).2
  rw [conditionalSeedAcceptance_real_eq d m f hf eta alpha t gamma hg y]
  unfold conditionalSeedStatistic conditionalSeedClippingError
  have hA' : Integrable (fun w => acceptance (seedStatistic d m f eta alpha t gamma w))
      (condDistrib id (proposalEndpoint d m f eta alpha t gamma) (seedLaw d m) y) := hA
  have hadd := integral_add (hA'.sub hy) (integrable_const (1/2:ℝ))
  simp only [Pi.sub_apply] at hadd
  rw [hadd,integral_sub hA' hy]
  simp only [integral_const,probReal_univ,one_smul]
  rfl

def realOutputDensity (d m : ℕ) (f : ℝ → E d → E d) (eta alpha t : ℝ)
    (gamma : ℝ → E d) (y : E d) : ℝ :=
  (conditionalSeedAcceptance d m f eta alpha t gamma y).toReal + 1 -
    ∫ w, seedAcceptWeight d m f eta alpha t gamma w ∂seedLaw d m

/-- Exact centering by the unconditional clipping mean under the same reference law. -/
theorem realOutputDensity_centered (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha t : ℝ)
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (ht : 0 ≤ t)
    (gamma : ℝ → E d) (hg : Measurable gamma)
    (hU : Integrable (seedStatistic d m f eta alpha t gamma) (seedLaw d m))
    (hmean : (∫ w, seedStatistic d m f eta alpha t gamma w ∂seedLaw d m) = 1) :
    Integrable (conditionalSeedClippingError d m f eta alpha t gamma)
      (referenceLaw d eta alpha gamma 0 t (gamma 0)) ∧
    ∀ᵐ y ∂referenceLaw d eta alpha gamma 0 t (gamma 0),
      realOutputDensity d m f eta alpha t gamma y =
        conditionalSeedStatistic d m f eta alpha t gamma y +
        conditionalSeedClippingError d m f eta alpha t gamma y -
          ∫ z, conditionalSeedClippingError d m f eta alpha t gamma z
            ∂referenceLaw d eta alpha gamma 0 t (gamma 0) := by
  let μ := seedLaw d m
  let Y := proposalEndpoint d m f eta alpha t gamma
  let A := seedAcceptWeight d m f eta alpha t gamma
  let U := seedStatistic d m f eta alpha t gamma
  let F := fun w => A w - U w + 1/2
  have hY := proposalEndpoint_preserving d m f hf heta halpha t ht gamma hg
  have hmU := measurable_seedStatistic d m f hf eta alpha t gamma hg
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
  have hCmean : (∫ y, conditionalSeedClippingError d m f eta alpha t gamma y ∂referenceLaw d eta alpha gamma 0 t (gamma 0)) =
      (∫ w, A w ∂μ) - 1/2 := by
    change (∫ y, ∫ w, F w ∂condDistrib id Y μ y ∂referenceLaw d eta alpha gamma 0 t (gamma 0)) = _
    have hmF : Measurable F := (hmA.sub hmU).add_const _
    have hmap := hF.comp_snd_map_prodMk hY.measurable.aemeasurable
    have he := compProd_map_condDistrib (μ := μ) hY.measurable.aemeasurable measurable_id.aemeasurable
    rw [hY.map_eq] at he
    have hi := Measure.integral_compProd (show Integrable (fun p : E d × Seed d m => F p.2)
      (referenceLaw d eta alpha gamma 0 t (gamma 0) ⊗ₘ condDistrib id Y μ) by rw [he]; exact hmap)
    rw [he,integral_map (f := fun p : E d × Seed d m => F p.2)
      (hY.measurable.prodMk measurable_id).aemeasurable
      (hmF.comp measurable_snd).aestronglyMeasurable] at hi
    rw [← hi]
    change (∫ w, F w ∂μ) = _
    change (∫ w, (A-seedStatistic d m f eta alpha t gamma) w + (1/2:ℝ) ∂μ) = _
    rw [integral_add (hA.sub hU) (integrable_const _)]
    simp only [Pi.sub_apply]
    rw [integral_sub hA hU]
    simp only [integral_const,probReal_univ,one_smul]
    change (∫ w, A w ∂μ) - (∫ w, seedStatistic d m f eta alpha t gamma w ∂seedLaw d m) + 1/2 = _
    rw [hmean]
    ring
  refine ⟨hCi,?_⟩
  filter_upwards [conditionalSeedAcceptance_centered_identity d m f hf eta alpha t heta halpha ht gamma hg hU] with y hy
  rw [hCmean]
  unfold realOutputDensity
  dsimp [A,μ] at *
  linarith

end SqrtDiffusion.Simulation.PhysicalTime
