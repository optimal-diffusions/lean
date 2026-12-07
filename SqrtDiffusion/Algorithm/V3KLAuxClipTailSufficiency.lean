import SqrtDiffusion.Oracle.LocalizationBridge

/-! # Sufficiency of the later observation in the localization coupling

In the localization coupling, draw the data `X` together with the observation
`x` at time `u` and the coupled observation `Z` at time `u + log (queryScale a)`.
The conditional law of `X` given both observations is the posterior given `Z`
alone. This is stated as a disintegration of the triple law `((x, Z), X)`.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL.Aux

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-- The map from (observation, data) and fresh noise to `((x, Z), X)`. -/
def localizationTripleMap (u a : ℝ) (p : (E × E) × E) : (E × E) × E :=
  ((p.1.1, Oracle.coupledQuery u a p.1.1 p.1.2 p.2), p.1.2)

lemma measurable_localizationTripleMap (u a : ℝ) :
    Measurable (localizationTripleMap (ι := ι) u a) := by
  unfold localizationTripleMap Oracle.coupledQuery Oracle.estimateQuery
  fun_prop

/-- Joint law of the observation `x` at time `u`, the coupled observation `Z`, and the
data `X`. -/
def localizationTriple (prior : Measure E) (u a : ℝ) : Measure ((E × E) × E) :=
  ((Channel.jointLaw prior u).prod γ).map (localizationTripleMap u a)

instance localizationTriple_isProbability (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) : IsProbabilityMeasure (localizationTriple prior u a) := by
  unfold localizationTriple
  infer_instance

theorem localizationTriple_fst (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) :
    (localizationTriple prior u a).map Prod.fst = Oracle.localizationCoupling prior u a := by
  rw [localizationTriple, Measure.map_map measurable_fst (measurable_localizationTripleMap u a)]
  rfl

theorem localizationTriple_data (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) :
    (localizationTriple prior u a).map (fun q => (q.1.1, q.2)) = Channel.jointLaw prior u := by
  rw [localizationTriple, Measure.map_map (by fun_prop) (measurable_localizationTripleMap u a)]
  change ((Channel.jointLaw prior u).prod γ).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

lemma localizationTriple_eq_map (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) :
    localizationTriple prior u a = (prior.prod ((γ).prod γ)).map
      (fun p : E × (E × E) => ((Real.exp u • p.1 + p.2.1,
        Oracle.coupledQuery u a (Real.exp u • p.1 + p.2.1) p.1 p.2.2), p.1)) := by
  have hprod : (Channel.jointLaw prior u).prod γ = ((prior.prod γ).prod γ).map
      (fun p : (E × E) × E => ((Real.exp u • p.1.1 + p.1.2, p.1.1), p.2)) := by
    have h := Measure.map_prod_map (prior.prod γ) γ
      (f := fun p : E × E => (Real.exp u • p.1 + p.2, p.1)) (g := id)
      (by fun_prop) measurable_id
    rw [Measure.map_id, ← Channel.jointLaw_eq_map] at h
    convert h using 1
    apply congrArg (fun f : (E × E) × E → (E × E) × E => ((prior.prod γ).prod γ).map f)
    funext p
    rfl
  rw [localizationTriple, hprod,
    Measure.map_map (measurable_localizationTripleMap u a) (by fun_prop),
    ← Measure.prodAssoc_prod,
    Measure.map_map (by unfold Oracle.coupledQuery Oracle.estimateQuery; fun_prop) (by fun_prop)]
  rfl

/-- After the Gaussian bridge rotation, the coupled observation is a channel observation at
the later time and the bridge noise is an independent product factor. -/
lemma localizationTriple_eq_rotated (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) :
    localizationTriple prior u a = (prior.prod ((γ).prod γ)).map (fun p : E × (E × E) =>
      (((Oracle.queryScale a)⁻¹ • ((Real.exp (u + Real.log (Oracle.queryScale a)) • p.1 + p.2.1) +
          Real.sqrt a • p.2.2),
        Real.exp (u + Real.log (Oracle.queryScale a)) • p.1 + p.2.1), p.1)) := by
  set b := Oracle.queryScale a with hbdef
  let r := Oracle.gaussianBridgeRotation (ι := ι) b⁻¹ (Real.sqrt a * b⁻¹)
  have hbpos : 0 < b := Oracle.queryScale_pos ha
  have hbsq : b ^ 2 = 1 + a := Oracle.queryScale_sq ha
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hrot : b⁻¹ ^ 2 + (Real.sqrt a * b⁻¹) ^ 2 = 1 := by
    rw [mul_pow, hsa, inv_pow]
    field_simp [hbpos.ne']
    nlinarith [hbsq]
  have hprod : (prior.prod ((γ).prod γ)).map (Prod.map id r) = prior.prod ((γ).prod γ) :=
    ((MeasurePreserving.id prior).prod
      (Oracle.measurePreserving_gaussianBridgeRotation _ _ hrot)).map_eq
  have htime : Real.exp (u + Real.log b) = b * Real.exp u := by
    rw [Real.exp_add, Real.exp_log hbpos]
    ring
  rw [localizationTriple_eq_map]
  conv_rhs => rw [← hprod]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  obtain ⟨X, G0, g⟩ := p
  simp only [Function.comp_apply, Prod.map_apply, id_eq, r,
    Oracle.gaussianBridgeRotation_apply, Oracle.coupledQuery, Oracle.estimateQuery, htime]
  rw [← hbdef]
  have hb0 : b ≠ 0 := hbpos.ne'
  refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> match_scalars <;>
    first | ring1 | (field_simp; done) | (field_simp; linarith [hbsq, hsa])

/-- Integration against the triple law: first the later observation, then the bridge noise,
then the posterior at the later time. -/
theorem lintegral_localizationTriple (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) (F : (E × E) × E → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ q, F q ∂localizationTriple prior u a =
      ∫⁻ Z, ∫⁻ w, ∫⁻ X, F (((Oracle.queryScale a)⁻¹ • (Z + Real.sqrt a • w), Z), X)
        ∂Channel.posterior prior (u + Real.log (Oracle.queryScale a)) Z ∂γ
        ∂Channel.outputLaw prior (u + Real.log (Oracle.queryScale a)) := by
  set u' := u + Real.log (Oracle.queryScale a)
  set b := Oracle.queryScale a
  let h : E × E → ℝ≥0∞ := fun q => ∫⁻ w, F ((b⁻¹ • (q.1 + Real.sqrt a • w), q.1), q.2) ∂γ
  have hFw : Measurable (fun p : (E × E) × E => F ((b⁻¹ • (p.1.1 + Real.sqrt a • p.2), p.1.1), p.1.2)) :=
    hF.comp (by fun_prop)
  have hh : Measurable h := hFw.lintegral_prod_right'
  have hrot := localizationTriple_eq_rotated prior u a ha
  rw [hrot, lintegral_map hF (by fun_prop), ← Measure.prodAssoc_prod, lintegral_map_equiv]
  rw [lintegral_prod]
  swap
  · exact (hF.comp (by fun_prop)).aemeasurable
  simp only [MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk, Equiv.prodAssoc_apply]
  calc
    _ = ∫⁻ q, h q ∂Channel.jointLaw prior u' := by
      rw [Channel.jointLaw_eq_map, lintegral_map hh (by fun_prop)]
    _ = ∫⁻ Z, ∫⁻ X, h (Z, X) ∂Channel.posterior prior u' Z ∂Channel.outputLaw prior u' := by
      rw [← Channel.posterior_disintegration, Measure.lintegral_compProd hh]
    _ = _ := by
      apply lintegral_congr
      intro Z
      show ∫⁻ X, ∫⁻ w, F ((b⁻¹ • (Z + Real.sqrt a • w), Z), X) ∂γ
        ∂Channel.posterior prior u' Z = _
      have hm : Measurable (fun p : E × E => F ((b⁻¹ • (Z + Real.sqrt a • p.2), Z), p.1)) :=
        hF.comp (by fun_prop)
      exact lintegral_lintegral_swap
        (f := fun X w => F ((b⁻¹ • (Z + Real.sqrt a • w), Z), X)) hm.aemeasurable

/-- The data kernel that ignores the earlier observation. -/
def laterPosteriorKernel (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    Kernel (E × E) E :=
  (Channel.posterior prior u).comap Prod.snd measurable_snd

instance laterPosteriorKernel_isMarkov (prior : Measure E) [IsProbabilityMeasure prior] (u : ℝ) :
    IsMarkovKernel (laterPosteriorKernel prior u) := by
  unfold laterPosteriorKernel
  infer_instance

/-- **Sufficiency.** Given both observations `(x, Z)`, the data has the posterior law
given the coupled observation `Z` alone, at the later time `u + log (queryScale a)`. -/
theorem localizationTriple_eq_compProd (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) :
    localizationTriple prior u a = Oracle.localizationCoupling prior u a ⊗ₘ
      laterPosteriorKernel prior (u + Real.log (Oracle.queryScale a)) := by
  apply Measure.ext_of_lintegral
  intro F hF
  set u' := u + Real.log (Oracle.queryScale a)
  have hK : Measurable (fun p : E × E => ∫⁻ X, F (p, X) ∂laterPosteriorKernel prior u' p) :=
    Measurable.lintegral_kernel_prod_right' (κ := laterPosteriorKernel prior u') hF
  have h1 := lintegral_localizationTriple prior u a ha F hF
  have h2 := lintegral_localizationTriple prior u a ha
    (fun q => ∫⁻ X, F (q.1, X) ∂laterPosteriorKernel prior u' q.1) (hK.comp measurable_fst)
  beta_reduce at h2
  rw [Measure.lintegral_compProd hF, ← localizationTriple_fst, lintegral_map hK measurable_fst,
    h1, h2]
  apply lintegral_congr; intro Z
  apply lintegral_congr; intro w
  simp only [laterPosteriorKernel, Kernel.comap_apply, lintegral_const, measure_univ, mul_one]
  rfl

end SqrtDiffusion.Algorithm.V3KL.Aux
