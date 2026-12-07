import SqrtDiffusion.Simulation.GaussianBridgeDensityTransport

/-! Product-density transport with an almost-everywhere section law.
This small adaptation of `map_sequential_withDensity` permits the section
identity only on the proved intermediate measure. In particular it makes no
density assertion for null exceptional sections of a total sampler. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

lemma map_sequential_withDensity_ae
    {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) (ν : Measure B) (ξ : Measure X) (η : Measure Y)
    [SFinite ν] [SFinite η]
    (f : A → X) (g : X → B → Y) (p : X → ℝ≥0∞) (q : X → Y → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable (fun z : X × B => g z.1 z.2))
    (hp : Measurable p) (hq : Measurable (fun z : X × Y => q z.1 z.2))
    (hfmap : μ.map f = ξ.withDensity p)
    (hgmap : ∀ᵐ x ∂ξ.withDensity p, ν.map (g x) = η.withDensity (q x)) :
    (μ.prod ν).map (fun z => (f z.1, g (f z.1) z.2)) =
      (ξ.prod η).withDensity (fun z => p z.1 * q z.1 z.2) := by
  have hwhole : Measurable (fun z : A × B => (f z.1, g (f z.1) z.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp ((hf.comp measurable_fst).prodMk measurable_snd))
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hwhole,
    lintegral_prod (fun z : A × B => F (f z.1, g (f z.1) z.2))
      (by exact (hF.comp hwhole).aemeasurable)]
  have hI₀ : Measurable (fun x => ∫⁻ b, F (x, g x b) ∂ν) :=
    (show Measurable (Function.uncurry (fun x b => F (x, g x b))) from
      hF.comp (measurable_fst.prodMk hg)).lintegral_prod_right
  rw [← lintegral_map hI₀ hf, hfmap]
  have hinner :
      (∫⁻ x, ∫⁻ b, F (x, g x b) ∂ν ∂ξ.withDensity p) =
        ∫⁻ x, ∫⁻ y, q x y * F (x,y) ∂η ∂ξ.withDensity p := by
    apply lintegral_congr_ae
    filter_upwards [hgmap] with x hx
    rw [← lintegral_map (show Measurable (fun y => F (x,y)) from
        hF.comp (measurable_const.prodMk measurable_id))
      (show Measurable (g x) from hg.comp (measurable_const.prodMk measurable_id)), hx,
      lintegral_withDensity_eq_lintegral_mul _
        (show Measurable (q x) from hq.comp (measurable_const.prodMk measurable_id))
        (show Measurable (fun y => F (x,y)) from hF.comp (measurable_const.prodMk measurable_id))]
    rfl
  rw [hinner]
  have hI : Measurable (fun x => ∫⁻ y, q x y * F (x,y) ∂η) :=
    (hq.mul hF).lintegral_prod_right
  rw [lintegral_withDensity_eq_lintegral_mul _ hp hI,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z : X × Y => p z.1 * q z.1 z.2) from
        (hp.comp measurable_fst).mul hq) hF]
  simp only [Pi.mul_apply]
  rw [lintegral_prod (fun z : X × Y => p z.1 * q z.1 z.2 * F z)
      (by exact (((hp.comp measurable_fst).mul hq).mul hF).aemeasurable)]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul'' _ (show AEMeasurable (fun y => q x y * F (x,y)) η from
    ((hq.comp (measurable_const.prodMk measurable_id)).mul
      (hF.comp (measurable_const.prodMk measurable_id))).aemeasurable)]
  apply lintegral_congr
  intro y
  exact (mul_assoc _ _ _).symm

end SqrtDiffusion.Simulation
