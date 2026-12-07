import SqrtDiffusion.Oracle.GaussianQueryLaw
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Actual Gaussian-channel localization coupling

The posterior stays a law of the original data. Fresh Gaussian noise is an
actual product factor, and the two observations retain their joint coupling.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SqrtDiffusion.Oracle

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

def coupledQuery (u a : ℝ) (x y g : E) : E := estimateQuery a x (Real.exp u • y) g

def localizationPair (u a : ℝ) (p : (E × E) × E) : E × E :=
  (p.1.1, coupledQuery u a p.1.1 p.1.2 p.2)

lemma measurable_localizationPair (u a : ℝ) : Measurable (localizationPair (ι := ι) u a) := by
  unfold localizationPair coupledQuery estimateQuery
  fun_prop

def localizationCoupling (prior : Measure E) (u a : ℝ) : Measure (E × E) :=
  ((Channel.jointLaw prior u).prod γ).map (localizationPair u a)

lemma localizationCoupling_eq_posterior_disintegration (prior : Measure E)
    [IsProbabilityMeasure prior] (u a : ℝ) :
    localizationCoupling prior u a =
      ((Channel.outputLaw prior u ⊗ₘ Channel.posterior prior u).prod γ).map (localizationPair u a) := by
  rw [Channel.posterior_disintegration]
  rfl

instance localizationCoupling_isProbability (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) : IsProbabilityMeasure (localizationCoupling prior u a) := by
  unfold localizationCoupling
  infer_instance

lemma localizationCoupling_eq_map (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) :
    localizationCoupling prior u a = (prior.prod ((γ).prod γ)).map
      (fun p : E × (E × E) => (Real.exp u • p.1 + p.2.1,
        coupledQuery u a (Real.exp u • p.1 + p.2.1) p.1 p.2.2)) := by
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
  rw [localizationCoupling, hprod,
    Measure.map_map (measurable_localizationPair u a) (by fun_prop),
    ← Measure.prodAssoc_prod,
    Measure.map_map (by unfold coupledQuery estimateQuery; fun_prop) (by fun_prop)]
  rfl

theorem localizationCoupling_first_marginal (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) : (localizationCoupling prior u a).map Prod.fst = Channel.outputLaw prior u := by
  rw [localizationCoupling, Measure.map_map measurable_fst (measurable_localizationPair u a)]
  change ((Channel.jointLaw prior u).prod γ).map (Prod.fst ∘ Prod.fst) = _
  rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
    Channel.jointLaw_eq_map, Measure.map_map measurable_fst (by fun_prop)]
  rfl

theorem localizationCoupling_second_marginal (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (ha : 0 < a) :
    (localizationCoupling prior u a).map Prod.snd = Channel.outputLaw prior (u + Real.log (queryScale a)) := by
  let mix : E × E → E := fun p => (queryScale a)⁻¹ • p.1 +
    (Real.sqrt a * (queryScale a)⁻¹) • p.2
  have hrotation : ((queryScale a)⁻¹) ^ 2 + (Real.sqrt a * (queryScale a)⁻¹) ^ 2 = 1 := by
    rw [mul_pow, Real.sq_sqrt ha.le, inv_pow]
    field_simp [(queryScale_pos ha).ne']
    rw [queryScale_sq ha]
  have hmix : MeasurePreserving mix ((γ).prod γ) γ :=
    Posterior.measurePreserving_gaussianMix _ _ hrotation
  have hmixprod : (prior.prod ((γ).prod γ)).map (Prod.map id mix) = prior.prod γ :=
    ((MeasurePreserving.id prior).prod hmix).map_eq
  have htime : Real.exp (u + Real.log (queryScale a)) = queryScale a * Real.exp u := by
    rw [Real.exp_add, Real.exp_log (queryScale_pos ha)]
    ring
  have hb : (queryScale a)⁻¹ * (1 + a) = queryScale a := by
    rw [← queryScale_sq ha]
    field_simp
  rw [localizationCoupling_eq_map prior u a, Measure.map_map measurable_snd
    (by unfold coupledQuery estimateQuery; fun_prop)]
  calc
    _ = ((prior.prod ((γ).prod γ)).map (Prod.map id mix)).map
        (fun p : E × E => Real.exp (u + Real.log (queryScale a)) • p.1 + p.2) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      funext p
      change coupledQuery u a (Real.exp u • p.1 + p.2.1) p.1 p.2.2 =
        Real.exp (u + Real.log (queryScale a)) • p.1 + mix p.2
      rw [htime]
      unfold coupledQuery estimateQuery
      dsimp [mix]
      simp only [smul_add, smul_smul]
      have hcoeff : (queryScale a)⁻¹ * Real.exp u +
          (queryScale a)⁻¹ * Real.exp u * a = queryScale a * Real.exp u := by
        nlinarith [congrArg (fun t : ℝ => t * Real.exp u) hb]
      module_nf
      rw [hcoeff]
    _ = _ := by rw [hmixprod]; rfl

def coupledTriple (u a : ℝ) (p : E × (E × E)) : E :=
  coupledQuery u a p.1 p.2.1 p.2.2

lemma measurable_coupledTriple (u a : ℝ) : Measurable (coupledTriple (ι := ι) u a) := by
  unfold coupledTriple coupledQuery estimateQuery
  fun_prop

def localizationKernel (prior : Measure E) [IsProbabilityMeasure prior] (u a : ℝ) : Kernel E E :=
  (Kernel.id.prod ((Channel.posterior prior u).prod (Kernel.const E γ))).map (coupledTriple u a)

instance localizationKernel_isMarkov (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) : IsMarkovKernel (localizationKernel prior u a) :=
  Kernel.IsMarkovKernel.map _ (measurable_coupledTriple u a)

theorem localizationKernel_apply (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) (x : E) :
    localizationKernel prior u a x = ((Channel.posterior prior u x).prod γ).map
      (fun p => coupledQuery u a x p.1 p.2) := by
  rw [localizationKernel, Kernel.map_apply _ (measurable_coupledTriple u a)]
  simp only [Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  rw [Measure.dirac_prod, Measure.map_map (measurable_coupledTriple u a) measurable_prodMk_left]
  rfl

theorem outputLaw_compProd_localizationKernel (prior : Measure E) [IsProbabilityMeasure prior]
    (u a : ℝ) :
    Channel.outputLaw prior u ⊗ₘ localizationKernel prior u a = localizationCoupling prior u a := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hcomp : Measurable (fun p : (E × E) × E => f (localizationPair u a p)) :=
    hf.comp (measurable_localizationPair u a)
  rw [Measure.lintegral_compProd hf, localizationCoupling_eq_posterior_disintegration,
    lintegral_map hf (measurable_localizationPair u a), lintegral_prod _ hcomp.aemeasurable,
    Measure.lintegral_compProd hcomp.lintegral_prod_right]
  apply lintegral_congr
  intro x
  have hfx : Measurable (fun z : E => f (x, z)) :=
    hf.comp (show Measurable (fun z : E => (x, z)) from measurable_const.prodMk measurable_id)
  rw [localizationKernel_apply, lintegral_map hfx
    (by unfold coupledQuery estimateQuery; fun_prop), lintegral_prod]
  · rfl
  · exact (hf.comp (show Measurable (fun p : E × E => (x, coupledQuery u a x p.1 p.2)) from by
      unfold coupledQuery estimateQuery; fun_prop)).aemeasurable

end SqrtDiffusion.Oracle
