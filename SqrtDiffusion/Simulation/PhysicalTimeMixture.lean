import SqrtDiffusion.Simulation.PhysicalTimeRandomMoments
import SqrtDiffusion.Simulation.NestedOneCoinMixture

/-! Literal physical-time one-coin mixture: joint output-law decomposition. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin
attribute [local instance] Classical.propDecidable

private theorem outputLaw_mixture_skeleton
    (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha h : ℝ) (hh : 0 < h)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    let A : SkeletonSeed d m → ℝ := fun w =>
      acceptance (skeleton d f eta alpha gamma w.2 h (List.ofFn w.1)).2.1
    let Y : SkeletonSeed d m → E d := fun w =>
      (skeleton d f eta alpha gamma w.2 h (List.ofFn w.1)).1
    outputLaw d m f eta alpha h gamma =
      ((skeletonLaw d m).withDensity (fun w => ENNReal.ofReal (A w))).map Y +
      (∫⁻ w, 1 - ENNReal.ofReal (A w) ∂skeletonLaw d m) •
        marginalLaw d eta alpha gamma h := by
  dsimp only
  let A : SkeletonSeed d m → ℝ := fun w =>
    acceptance (skeleton d f eta alpha gamma w.2 h (List.ofFn w.1)).2.1
  let Y : SkeletonSeed d m → E d := fun w =>
    (skeleton d f eta alpha gamma w.2 h (List.ofFn w.1)).1
  let F : E d → E d := fun g => gamma h + Real.sqrt (variance eta alpha h) • g
  have hF : Measurable F := by fun_prop
  have hr := measurable_skeleton_pair f hf eta alpha gamma hg m
    (fun _ : SkeletonSeed d m => h) Prod.snd Prod.fst
    measurable_const measurable_snd measurable_fst
  have hY : Measurable Y := hr.fst
  have hA : Measurable A :=
    measurable_const.min (measurable_const.max (hr.snd.sub_const (1/2)))
  have hA0 (w) : 0 ≤ A w := (OneCoin.acceptance_mem _).1
  have hA1 (w) : A w ≤ 1 := (OneCoin.acceptance_mem _).2
  let choose : Seed d m → E d := fun q =>
    if gaussianCoin q.2.2.1 ≤ A (q.1,q.2.1) then Y (q.1,q.2.1) else F q.2.2.2
  have hchoose : Measurable choose :=
    Measurable.ite (measurableSet_le
      (measurable_gaussianCoin.comp measurable_snd.snd.fst)
      (hA.comp (measurable_fst.prodMk measurable_snd.fst)))
      (hY.comp (measurable_fst.prodMk measurable_snd.fst))
      (hF.comp measurable_snd.snd.snd)
  have heq : outputLaw d m f eta alpha h gamma = (seedLaw d m).map choose := by
    apply Measure.map_congr
    filter_upwards [OneCoin.execute_valid_ae d m hh] with q hq
    rw [execute_output_eq]
    simp only [hq, true_and]
    rfl
  rw [heq]
  have hassoc : seedLaw d m = ((skeletonLaw d m).prod
      (gaussianCoinLaw.prod (stdGaussian (E d)))).map MeasurableEquiv.prodAssoc := by
    exact (Measure.prodAssoc_prod ..).symm
  rw [hassoc, Measure.map_map hchoose MeasurableEquiv.prodAssoc.measurable]
  ext s hs
  rw [Measure.map_apply (hchoose.comp MeasurableEquiv.prodAssoc.measurable) hs,
    Measure.prod_apply ((hchoose.comp MeasurableEquiv.prodAssoc.measurable) hs)]
  have H : (fun w : SkeletonSeed d m => (gaussianCoinLaw.prod (stdGaussian (E d)))
      (Prod.mk w ⁻¹' ((choose ∘ MeasurableEquiv.prodAssoc) ⁻¹' s))) =
      fun w => (if Y w ∈ s then ENNReal.ofReal (A w) else 0) +
        (1 - ENNReal.ofReal (A w)) * (stdGaussian (E d)) (F ⁻¹' s) := by
    funext w
    exact OneCoin.coinFallback_section d (A w) (hA0 w) (hA1 w) (Y w) F hF s hs
  have hB : Measurable (fun w : SkeletonSeed d m =>
      (1 : ℝ≥0∞) - ENNReal.ofReal (A w)) := measurable_const.sub hA.ennreal_ofReal
  rw [H, lintegral_add_left]
  · rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hY hs, withDensity_apply _ (hY hs),
      ← lintegral_indicator (hY hs), lintegral_mul_const _ hB]
    congr 1
    change _ = _ * ((stdGaussian (E d)).map F) s
    rw [Measure.map_apply hF hs]
  · exact Measurable.ite (hY hs) hA.ennreal_ofReal measurable_const

/-- Actual physical output, expressed on its original full seed space.
The acceptance weight and endpoint both use the same literal skeleton.
The fallback is the independently allocated reference Gaussian coordinate. -/
theorem outputLaw_mixture
    (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta alpha h : ℝ) (hh : 0 < h)
    (gamma : ℝ → E d) (hg : Measurable gamma) :
    outputLaw d m f eta alpha h gamma =
      ((seedLaw d m).withDensity (fun q => ENNReal.ofReal
        (acceptance (seedStatistic d m f eta alpha h gamma q)))).map
          (proposalEndpoint d m f eta alpha h gamma) +
      (∫⁻ q, 1 - ENNReal.ofReal
        (acceptance (seedStatistic d m f eta alpha h gamma q)) ∂seedLaw d m) •
          referenceLaw d eta alpha gamma 0 h (gamma 0) := by
  let drop : Seed d m → SkeletonSeed d m := fun q => (q.1,q.2.1)
  let A : SkeletonSeed d m → ℝ := fun w =>
    acceptance (skeleton d f eta alpha gamma w.2 h (List.ofFn w.1)).2.1
  let Y : SkeletonSeed d m → E d := fun w =>
    (skeleton d f eta alpha gamma w.2 h (List.ofFn w.1)).1
  have hdrop : MeasurePreserving drop (seedLaw d m) (skeletonLaw d m) := by
    exact (MeasurePreserving.id
      (Measure.pi fun _ : Fin m => gaussianCoinLaw.prod (stdGaussian (E d)))).prod
        (measurePreserving_fst (μ := stdGaussian (E d))
          (ν := gaussianCoinLaw.prod (stdGaussian (E d))))
  have hr := measurable_skeleton_pair f hf eta alpha gamma hg m
    (fun _ : SkeletonSeed d m => h) Prod.snd Prod.fst
    measurable_const measurable_snd measurable_fst
  have hY : Measurable Y := hr.fst
  have hA : Measurable A :=
    measurable_const.min (measurable_const.max (hr.snd.sub_const (1/2)))
  have hw :
      ((seedLaw d m).withDensity (fun q => ENNReal.ofReal (A (drop q)))).map
          (fun q => Y (drop q)) =
        ((skeletonLaw d m).withDensity (fun w => ENNReal.ofReal (A w))).map Y := by
    have hYdrop : Measurable (fun q : Seed d m => Y (drop q)) := hY.comp hdrop.measurable
    ext s hs
    rw [Measure.map_apply hYdrop hs,
      Measure.map_apply hY hs,
      withDensity_apply _ (hYdrop hs),
      withDensity_apply _ (hY hs)]
    exact hdrop.setLIntegral_comp_preimage (hY hs) hA.ennreal_ofReal
  have hB : Measurable (fun w : SkeletonSeed d m =>
      (1 : ℝ≥0∞) - ENNReal.ofReal (A w)) := measurable_const.sub hA.ennreal_ofReal
  have hm := hdrop.lintegral_comp hB
  have hmix := outputLaw_mixture_skeleton d m f hf eta alpha h hh gamma hg
  change outputLaw d m f eta alpha h gamma =
    ((skeletonLaw d m).withDensity (fun w => ENNReal.ofReal (A w))).map Y +
    (∫⁻ w, 1 - ENNReal.ofReal (A w) ∂skeletonLaw d m) •
      marginalLaw d eta alpha gamma h at hmix
  change outputLaw d m f eta alpha h gamma =
    ((seedLaw d m).withDensity (fun q => ENNReal.ofReal (A (drop q)))).map
      (fun q => Y (drop q)) +
    (∫⁻ q, 1 - ENNReal.ofReal (A (drop q)) ∂seedLaw d m) •
      referenceLaw d eta alpha gamma 0 h (gamma 0)
  rw [hw, hm, referenceLaw_initial_eq_marginalLaw]
  exact hmix

/-- Separate zero-horizon edge: every raw seed returns gamma(0), including
invalid/repeated-time seeds and the empty depth-zero skeleton. -/
theorem outputLaw_zero_horizon
    (d m : ℕ) (f : ℝ → E d → E d) (eta alpha : ℝ) (gamma : ℝ → E d) :
    outputLaw d m f eta alpha 0 gamma = Measure.dirac (gamma 0) := by
  unfold outputLaw
  simp only [execute_endpoint_zero]
  simp

end SqrtDiffusion.Simulation.PhysicalTime
