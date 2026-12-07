import SqrtDiffusion.Simulation.NestedOneCoinRecord

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
attribute [local instance] Classical.propDecidable

theorem gaussianCoin_le_mass (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    gaussianCoinLaw {c | gaussianCoin c ≤ a} = ENNReal.ofReal a := by
  have H := congrArg (fun μ : Measure ℝ => μ (Iic a)) gaussianCoin_law
  rw [Measure.map_apply measurable_gaussianCoin measurableSet_Iic,
    uniformCoin_Iic a ha0 ha1] at H
  exact H

/-- The independent fallback Gaussian is retained, rather than a fixed failure point. -/
theorem coinFallback_section (d : ℕ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (y : E d) (fallback : E d → E d) (hf : Measurable fallback)
    (s : Set (E d)) (hs : MeasurableSet s) :
    (gaussianCoinLaw.prod (stdGaussian (E d)))
      {q | (if gaussianCoin q.1 ≤ a then y else fallback q.2) ∈ s} =
      (if y ∈ s then ENNReal.ofReal a else 0) +
        (1 - ENNReal.ofReal a) * (stdGaussian (E d)) (fallback ⁻¹' s) := by
  have hc : MeasurableSet {c : GaussianCoinSeed | gaussianCoin c ≤ a} :=
    measurableSet_le measurable_gaussianCoin measurable_const
  have hm : Measurable (fun q : GaussianCoinSeed × E d =>
      if gaussianCoin q.1 ≤ a then y else fallback q.2) :=
    Measurable.ite (hc.preimage measurable_fst) measurable_const (hf.comp measurable_snd)
  change (gaussianCoinLaw.prod (stdGaussian (E d)))
    ((fun q : GaussianCoinSeed × E d => if gaussianCoin q.1 ≤ a then y else fallback q.2) ⁻¹' s) = _
  rw [Measure.prod_apply (hm hs)]
  have hsection : (fun c => (stdGaussian (E d))
      (Prod.mk c ⁻¹' ((fun q : GaussianCoinSeed × E d => if gaussianCoin q.1 ≤ a then y else fallback q.2) ⁻¹' s))) =
      fun c => if gaussianCoin c ≤ a then (if y ∈ s then 1 else 0)
        else (stdGaussian (E d)) (fallback ⁻¹' s) := by
    funext c
    split_ifs with h hy
    · have H : Prod.mk c ⁻¹' ((fun q : GaussianCoinSeed × E d => if gaussianCoin q.1 ≤ a then y else fallback q.2) ⁻¹' s) = univ := by
        ext v
        simp [h,hy]
      rw [H, measure_univ]
    · have H : Prod.mk c ⁻¹' ((fun q : GaussianCoinSeed × E d => if gaussianCoin q.1 ≤ a then y else fallback q.2) ⁻¹' s) = ∅ := by
        ext v
        simp [h,hy]
      rw [H, measure_empty]
    · congr 1
      ext v
      simp [h]
  rw [hsection]
  change (∫⁻ c, ({c : GaussianCoinSeed | gaussianCoin c ≤ a}.piecewise
    (fun _ => if y ∈ s then (1 : ℝ≥0∞) else 0)
    (fun _ => (stdGaussian (E d)) (fallback ⁻¹' s))) c ∂gaussianCoinLaw) = _
  rw [lintegral_piecewise hc]
  simp only [lintegral_const, Measure.restrict_apply_univ]
  rw [gaussianCoin_le_mass a ha0 ha1, measure_compl hc (measure_ne_top _ _),
    measure_univ, gaussianCoin_le_mass a ha0 ha1]
  split_ifs <;> simp [mul_comm]
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin
attribute [local instance] Classical.propDecidable

abbrev SkeletonSeed (d m : ℕ) := (Fin m → StepSeed d) × E d

def skeletonLaw (d m : ℕ) : Measure (SkeletonSeed d m) :=
  (Measure.pi fun _ : Fin m => gaussianCoinLaw.prod (stdGaussian (E d))).prod (stdGaussian (E d))

instance (d m : ℕ) : IsProbabilityMeasure (skeletonLaw d m) := by
  unfold skeletonLaw
  infer_instance

def proposal (d m : ℕ) (f : ℝ → E d → E d) (eta h : ℝ) (x : E d)
    (w : SkeletonSeed d m) : E d := (skeleton d f eta x w.2 h (List.ofFn w.1)).1

def acceptWeight (d m : ℕ) (f : ℝ → E d → E d) (eta h : ℝ) (x : E d)
    (w : SkeletonSeed d m) : ℝ := acceptance (skeleton d f eta x w.2 h (List.ofFn w.1)).2.1

def fallbackLaw (d : ℕ) (eta h : ℝ) (x : E d) : Measure (E d) :=
  (stdGaussian (E d)).map (fun g => x + Real.sqrt (2*eta*h) • g)

/-- Exact weighted proposal plus the independent Gaussian rejection mass.
No Gaussian marginal or moment hypothesis for the shared skeleton is assumed. -/
theorem outputLaw_mixture (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta h : ℝ) (hh : 0 < h) (x : E d) :
    outputLaw d m f eta h x =
      ((skeletonLaw d m).withDensity (fun w => ENNReal.ofReal (acceptWeight d m f eta h x w))).map
        (proposal d m f eta h x) +
      (∫⁻ w, 1 - ENNReal.ofReal (acceptWeight d m f eta h x w) ∂skeletonLaw d m) •
        fallbackLaw d eta h x := by
  let A := acceptWeight d m f eta h x
  let Y := proposal d m f eta h x
  let F : E d → E d := fun g => x + Real.sqrt (2*eta*h) • g
  have hF : Measurable F := by fun_prop
  have hr := measurable_skeleton_pair f hf eta m (fun _ : SkeletonSeed d m => h)
    (fun _ => x) Prod.snd Prod.fst measurable_const measurable_const measurable_snd measurable_fst
  have hY : Measurable Y := hr.fst
  have hA : Measurable A := measurable_const.min (measurable_const.max (hr.snd.sub_const (1/2)))
  have hA0 (w) : 0 ≤ A w := (acceptance_mem _).1
  have hA1 (w) : A w ≤ 1 := (acceptance_mem _).2
  let choose : Seed d m → E d := fun q =>
    if gaussianCoin q.2.2.1 ≤ A (q.1,q.2.1) then Y (q.1,q.2.1) else F q.2.2.2
  have hchoose : Measurable choose :=
    Measurable.ite (measurableSet_le (measurable_gaussianCoin.comp measurable_snd.snd.fst)
      (hA.comp (measurable_fst.prodMk measurable_snd.fst)))
      (hY.comp (measurable_fst.prodMk measurable_snd.fst)) (hF.comp measurable_snd.snd.snd)
  have heq : outputLaw d m f eta h x = (seedLaw d m).map choose := by
    apply Measure.map_congr
    filter_upwards [execute_valid_ae d m hh] with q hq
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
    exact coinFallback_section d (A w) (hA0 w) (hA1 w) (Y w) F hF s hs
  have hB : Measurable (fun w : SkeletonSeed d m => (1 : ℝ≥0∞) - ENNReal.ofReal (A w)) :=
    measurable_const.sub hA.ennreal_ofReal
  rw [H, lintegral_add_left]
  · rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hY hs, withDensity_apply _ (hY hs),
      ← lintegral_indicator (hY hs), lintegral_mul_const _ hB]
    congr 1
    change _ = _ * ((stdGaussian (E d)).map F) s
    rw [Measure.map_apply hF hs]
  · exact Measurable.ite (hY hs) hA.ennreal_ofReal measurable_const
end SqrtDiffusion.Simulation.OneCoin
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.OneCoin

theorem rejectionMass_eq (d m : ℕ) (f : ℝ → E d → E d)
    (hf : Measurable (Function.uncurry f)) (eta h : ℝ) (x : E d) :
    (∫⁻ w, 1 - ENNReal.ofReal (acceptWeight d m f eta h x w) ∂skeletonLaw d m) =
      1 - ∫⁻ w, ENNReal.ofReal (acceptWeight d m f eta h x w) ∂skeletonLaw d m := by
  have hr := measurable_skeleton_pair f hf eta m (fun _ : SkeletonSeed d m => h)
    (fun _ => x) Prod.snd Prod.fst measurable_const measurable_const measurable_snd measurable_fst
  have hA : Measurable (fun w => ENNReal.ofReal (acceptWeight d m f eta h x w)) :=
    (measurable_const.min (measurable_const.max (hr.snd.sub_const (1/2)))).ennreal_ofReal
  have hb (w : SkeletonSeed d m) : ENNReal.ofReal (acceptWeight d m f eta h x w) ≤ 1 := by
    exact ENNReal.ofReal_le_one.mpr (acceptance_mem _).2
  have hfin : (∫⁻ w, ENNReal.ofReal (acceptWeight d m f eta h x w) ∂skeletonLaw d m) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := 1) (by simp)
    calc
      _ ≤ ∫⁻ _ : SkeletonSeed d m, (1 : ℝ≥0∞) ∂skeletonLaw d m := lintegral_mono hb
      _ = 1 := by simp
  rw [lintegral_sub hA hfin (Filter.Eventually.of_forall hb)]
  simp
end SqrtDiffusion.Simulation.OneCoin
