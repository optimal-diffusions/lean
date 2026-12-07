import SqrtDiffusion.Simulation.GaussianBridgeLaw

/-! Product-density transport for a finite measurable conditional sampler.
The hypotheses describe two already proved pushforward identities; this lemma
is used inductively, not as a source-facing bridge-law assumption. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

lemma map_sequential_withDensity
    {A B X Y : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure A) (ν : Measure B) (ξ : Measure X) (η : Measure Y)
    [SFinite ν] [SFinite η]
    (f : A → X) (g : X → B → Y) (p : X → ℝ≥0∞) (q : X → Y → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable (fun z : X × B => g z.1 z.2))
    (hp : Measurable p) (hq : Measurable (fun z : X × Y => q z.1 z.2))
    (hfmap : μ.map f = ξ.withDensity p)
    (hgmap : ∀ x, ν.map (g x) = η.withDensity (q x)) :
    (μ.prod ν).map (fun z => (f z.1, g (f z.1) z.2)) =
      (ξ.prod η).withDensity (fun z => p z.1 * q z.1 z.2) := by
  have hwhole : Measurable (fun z : A × B => (f z.1, g (f z.1) z.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp ((hf.comp measurable_fst).prodMk measurable_snd))
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF hwhole,
    lintegral_prod (fun z : A × B => F (f z.1, g (f z.1) z.2))
      (by exact (hF.comp hwhole).aemeasurable)]
  have hinner (a : A) :
      (∫⁻ b, F (f a, g (f a) b) ∂ν) =
        ∫⁻ y, q (f a) y * F (f a, y) ∂η := by
    rw [← lintegral_map (show Measurable (fun y => F (f a,y)) from
        hF.comp (measurable_const.prodMk measurable_id))
      (show Measurable (g (f a)) from hg.comp (measurable_const.prodMk measurable_id)), hgmap,
      lintegral_withDensity_eq_lintegral_mul _
        (show Measurable (q (f a)) from hq.comp (measurable_const.prodMk measurable_id))
        (show Measurable (fun y => F (f a,y)) from hF.comp (measurable_const.prodMk measurable_id))]
    rfl
  simp_rw [hinner]
  have hI : Measurable (fun x => ∫⁻ y, q x y * F (x,y) ∂η) :=
    (hq.mul hF).lintegral_prod_right
  rw [← lintegral_map hI hf, hfmap,
    lintegral_withDensity_eq_lintegral_mul _ hp hI,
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

/-- Reassemble a head and a tail without a Jacobian factor. -/
lemma map_finCons_withDensity {E : Type*} [MeasureSpace E]
    [SigmaFinite (volume : Measure E)] (n : ℕ)
    (f : E × (Fin n → E) → ℝ≥0∞) (hf : Measurable f) :
    ((volume : Measure (E × (Fin n → E))).withDensity f).map
        (fun p => Fin.cons p.1 p.2) =
      (volume : Measure (Fin (n+1) → E)).withDensity (fun z => f (z 0, Fin.tail z)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => E) 0).symm
  have he : (volume : Measure (E × (Fin n → E))).map e = volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => E) 0).symm.map_eq
  have hefun : (fun p : E × (Fin n → E) => Fin.cons p.1 p.2) = e := by
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
      Fin.consEquiv, Equiv.coe_fn_mk]
  rw [hefun]
  rw [Channel.map_withDensity_equiv _ e f hf, he]
  congr 1

end SqrtDiffusion.Simulation
