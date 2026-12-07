import SqrtDiffusion.Simulation.PhysicalTimeClockTransport
import SqrtDiffusion.Simulation.DriftForwardOperator
import SqrtDiffusion.Simulation.PhysicalTimeWeightBounds

/-!
# Genuine physical-time forward integrability

This repeats the established one-factor/spatial/time Fubini proof pattern with
the already proved physical damping/variance inequality. It proves no residual
iteration, series identification, or sampler accuracy theorem.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open OneCoin

lemma damping_div_sqrt_variance_le {eta alpha delta : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (hdelta : 0 < delta) :
    damping alpha delta / Real.sqrt (variance eta alpha delta) ≤
      1 / Real.sqrt (2*eta*delta) := by
  have hV := variance_pos heta halpha hdelta
  have hW : 0 < 2*eta*delta := by positivity
  have hsq : (damping alpha delta / Real.sqrt (variance eta alpha delta))^2 ≤
      (1 / Real.sqrt (2*eta*delta))^2 := by
    rw [div_pow,div_pow,Real.sq_sqrt hV.le,Real.sq_sqrt hW.le,one_pow]
    exact damping_sq_div_variance_le heta halpha hdelta
  have hleft : 0 ≤ damping alpha delta / Real.sqrt (variance eta alpha delta) :=
    div_nonneg (damping_pos alpha delta).le (Real.sqrt_nonneg _)
  have hright : 0 ≤ 1 / Real.sqrt (2*eta*delta) := by positivity
  nlinarith

/-- Integrability of the original physical derivative, with the uniform
physical-gap estimate rather than a transformed-horizon supremum. -/
theorem integrable_referenceForwardFactor_bound (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z : E d) :
    Integrable (referenceForwardFactor d eta alpha gamma s t v z) volume ∧
      (∫ y, |referenceForwardFactor d eta alpha gamma s t v z y|) ≤
        ‖v‖ / Real.sqrt (2*eta*(t-s)) := by
  have hdelta := elapsedClock_pos heta halpha hst
  let G := heatForwardFactor d (elapsedClock eta alpha s t) v (toReduced d alpha gamma s z)
  have hg := integrable_heatForwardFactor_bound d hdelta v (toReduced d alpha gamma s z)
  have he (y) : referenceForwardFactor d eta alpha gamma s t v z y =
      Real.exp (alpha*s) * (physicalJacobian d alpha t * G (toReduced d alpha gamma t y)) := by
    rw [referenceForwardFactor_eq_transported_heat d heta halpha hst]
    ring
  have hi := (integrable_toReduced d alpha gamma t hg.1).const_mul (Real.exp (alpha*s))
  refine ⟨hi.congr (Eventually.of_forall fun y => (he y).symm),?_⟩
  have hs : Real.sqrt (variance eta alpha (t-s)) =
      Real.exp (-alpha*t) * Real.sqrt (2*elapsedClock eta alpha s t) := by
    rw [variance_eq_clock,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hd : damping alpha (t-s) = Real.exp (-alpha*t) * Real.exp (alpha*s) := by
    rw [damping,← Real.exp_add]
    congr 1
    ring
  have hc : Real.exp (alpha*s) / Real.sqrt (2*elapsedClock eta alpha s t) =
      damping alpha (t-s) / Real.sqrt (variance eta alpha (t-s)) := by
    rw [hs,hd]
    field_simp
  calc
    _ = Real.exp (alpha*s) * ∫ y, physicalJacobian d alpha t * |G (toReduced d alpha gamma t y)| := by
      simp_rw [he,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (physicalJacobian_pos d alpha t)]
      exact integral_const_mul _ _
    _ = Real.exp (alpha*s) * ∫ x, |G x| := by rw [integral_toReduced d alpha gamma t (fun x => |G x|)]
    _ ≤ Real.exp (alpha*s) * (‖v‖ / Real.sqrt (2*elapsedClock eta alpha s t)) :=
      mul_le_mul_of_nonneg_left hg.2 (Real.exp_pos _).le
    _ = ‖v‖ * (damping alpha (t-s) / Real.sqrt (variance eta alpha (t-s))) := by
      rw [← hc]
      ring
    _ ≤ ‖v‖ * (1 / Real.sqrt (2*eta*(t-s))) :=
      mul_le_mul_of_nonneg_left (damping_div_sqrt_variance_le heta halpha (sub_pos.mpr hst)) (norm_nonneg _)
    _ = _ := by ring

/-- Physical one-gap time singularity, zero at both singular endpoints. -/
def physicalForwardTimeWeight (eta s t u : ℝ) : ℝ :=
  (Ioo s t).indicator (fun u => (Real.sqrt (2*eta*(t-u)))⁻¹) u

lemma physicalForwardTimeWeight_nonneg (eta s t u : ℝ) : 0 ≤ physicalForwardTimeWeight eta s t u :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) _

lemma physicalForwardTimeWeight_eq {eta : ℝ} (heta : 0 < eta) (s t u : ℝ) :
    physicalForwardTimeWeight eta s t u =
      (Real.sqrt eta)⁻¹ * forwardHeatTimeWeight (t-s) (u-s) := by
  have hm : u-s ∈ Ioo 0 (t-s) ↔ u ∈ Ioo s t := by constructor <;> intro hu <;> constructor <;> linarith [hu.1,hu.2]
  by_cases hu : u ∈ Ioo s t
  · simp only [physicalForwardTimeWeight,forwardHeatTimeWeight,indicator_of_mem hu,indicator_of_mem (hm.mpr hu)]
    rw [show 2*eta*(t-u) = eta*(2*((t-s)-(u-s))) by ring,Real.sqrt_mul heta.le,mul_inv]
  · simp only [physicalForwardTimeWeight,forwardHeatTimeWeight,indicator_of_notMem hu,
      indicator_of_notMem (fun hx => hu (hm.mp hx)),mul_zero]

lemma integrable_physicalForwardTimeWeight {eta s t : ℝ} (heta : 0 < eta) (hst : s < t) :
    Integrable (physicalForwardTimeWeight eta s t) volume ∧
      (∫ u, physicalForwardTimeWeight eta s t u) = Real.sqrt (2*(t-s)/eta) := by
  have hi := (measurePreserving_add_right (volume : Measure ℝ) (-s)).integrable_comp_of_integrable
    (integrable_forwardHeatTimeWeight (sub_pos.mpr hst)).1
  have he : physicalForwardTimeWeight eta s t =
      fun u => (Real.sqrt eta)⁻¹ * forwardHeatTimeWeight (t-s) (u-s) :=
    funext (physicalForwardTimeWeight_eq heta s t)
  rw [he]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul]
  have hs := integral_add_right_eq_self (μ := (volume : Measure ℝ)) (forwardHeatTimeWeight (t-s)) (-s)
  simp only [← sub_eq_add_neg] at hs
  rw [hs,(integrable_forwardHeatTimeWeight (sub_pos.mpr hst)).2,Real.sqrt_div (by positivity)]
  ring

/-- The literal open-physical-time forward integral. -/
def physicalForwardOperator (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (f : ℝ → E d → E d) (p : ℝ → E d → ℝ) (s t : ℝ) (y : E d) : ℝ :=
  ∫ u in Ioo s t, ∫ z, p u z * referenceForwardFactor d eta alpha gamma u t (f u z) z y

/-- The positive-forward physical kernel, with the genuine open-time support. -/
def physicalForwardKernel (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (f : ℝ → E d → E d) (s t u : ℝ) (z y : E d) : ℝ :=
  if u ∈ Ioo s t then referenceForwardFactor d eta alpha gamma u t (f u z) z y else 0

lemma measurable_physicalForwardKernel (d : ℕ) (eta alpha : ℝ)
    {gamma : ℝ → E d} (hgamma : Measurable gamma)
    {f : ℝ → E d → E d} (hf : Measurable (Function.uncurry f)) (s t : ℝ) :
    Measurable (fun q : ℝ × (E d × E d) => physicalForwardKernel d eta alpha gamma f s t q.1 q.2.1 q.2.2) := by
  unfold physicalForwardKernel
  exact (measurable_referenceForwardFactor d eta alpha hgamma measurable_fst measurable_const
    (hf.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_snd.fst measurable_snd.snd).ite
    (measurableSet_Ioo.preimage measurable_fst) measurable_const

lemma integrable_physicalForwardKernel_bound (d : ℕ) {eta alpha beta s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hf : ∀ u ∈ Ioo s t, ∀ z, ‖f u z‖ ≤ beta) (u : ℝ) (z : E d) :
    Integrable (physicalForwardKernel d eta alpha gamma f s t u z) volume ∧
      (∫ y, |physicalForwardKernel d eta alpha gamma f s t u z y|) ≤
        beta*physicalForwardTimeWeight eta s t u := by
  by_cases hu : u ∈ Ioo s t
  · have he : physicalForwardKernel d eta alpha gamma f s t u z =
        referenceForwardFactor d eta alpha gamma u t (f u z) z := by funext y; simp [physicalForwardKernel,hu]
    rw [he]
    have hb := integrable_referenceForwardFactor_bound d heta halpha hu.2 gamma (f u z) z
    refine ⟨hb.1,hb.2.trans ?_⟩
    simpa only [physicalForwardTimeWeight,indicator_of_mem hu,div_eq_mul_inv] using
      div_le_div_of_nonneg_right (hf u hu z) (Real.sqrt_nonneg (2*eta*(t-u)))
  · have he : physicalForwardKernel d eta alpha gamma f s t u z = 0 := by funext y; simp [physicalForwardKernel,hu]
    rw [he]
    simp only [Pi.zero_apply,abs_zero,integral_zero,physicalForwardTimeWeight,indicator_of_notMem hu,mul_zero,le_refl,and_true]
    exact integrable_zero _ _ _

/-- Genuine spatial Fubini with the literal physical factor. -/
theorem integrable_physicalForward_spatial_bound (d : ℕ) {eta alpha beta s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (gamma : ℝ → E d) (f : ℝ → E d → E d)
    (hgamma : Measurable gamma) (hf : Measurable (Function.uncurry f))
    (hb : ∀ u ∈ Ioo s t, ∀ z, ‖f u z‖ ≤ beta) (u : ℝ)
    (p : E d → ℝ) (hp : Integrable p volume) :
    Integrable (fun q : E d × E d => p q.1 * physicalForwardKernel d eta alpha gamma f s t u q.1 q.2)
      (volume.prod volume) ∧
    (∫ q : E d × E d, |p q.1 * physicalForwardKernel d eta alpha gamma f s t u q.1 q.2|
      ∂(volume.prod volume)) ≤ (∫ z, |p z|)*(beta*physicalForwardTimeWeight eta s t u) := by
  let F := fun q : E d × E d => p q.1 * physicalForwardKernel d eta alpha gamma f s t u q.1 q.2
  have hK : Measurable (fun q : E d × E d => physicalForwardKernel d eta alpha gamma f s t u q.1 q.2) :=
    (measurable_physicalForwardKernel d eta alpha hgamma hf s t).comp
    (measurable_const.prodMk measurable_id)
  have hF : AEStronglyMeasurable F (volume.prod volume) := hp.aestronglyMeasurable.comp_fst.mul hK.aestronglyMeasurable
  have hsection (z : E d) : Integrable (fun y => F (z,y)) volume :=
    (integrable_physicalForwardKernel_bound d heta halpha gamma f hb u z).1.const_mul (p z)
  have hbound (z : E d) : (∫ y, ‖F (z,y)‖) ≤ |p z| *(beta*physicalForwardTimeWeight eta s t u) := by
    simp only [F,Real.norm_eq_abs,abs_mul,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integrable_physicalForwardKernel_bound d heta halpha gamma f hb u z).2 (abs_nonneg _)
  have hnorm : Integrable (fun z => ∫ y, ‖F (z,y)‖) volume := by
    refine (hp.abs.mul_const (beta*physicalForwardTimeWeight eta s t u)).mono'
      hF.norm.integral_prod_right' (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun y => norm_nonneg _)]
    exact hbound z
  have hi : Integrable F (volume.prod volume) :=
    (integrable_prod_iff hF).2 ⟨Eventually.of_forall hsection,hnorm⟩
  refine ⟨hi,?_⟩
  calc
    _ = ∫ z, ∫ y, ‖F (z,y)‖ := by simpa only [Real.norm_eq_abs] using integral_prod (fun q => ‖F q‖) hi.norm
    _ ≤ ∫ z, |p z| *(beta*physicalForwardTimeWeight eta s t u) := integral_mono hnorm (hp.abs.mul_const _) hbound
    _ = _ := integral_mul_const _ _

/-- Full absolute time/source/terminal integrability, before any forward
operator section is formed. The estimate is uniform in damping and guide. -/
theorem integrable_physicalForward_triple_bound (d : ℕ) {eta alpha beta M s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t) (hbeta : 0 ≤ beta) (_hM : 0 ≤ M)
    (gamma : ℝ → E d) (f : ℝ → E d → E d) (hgamma : Measurable gamma)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ u ∈ Ioo s t, ∀ z, ‖f u z‖ ≤ beta)
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p))
    (hpI : ∀ u ∈ Ioo s t, Integrable (p u) volume)
    (hpM : ∀ u ∈ Ioo s t, (∫ z, |p u z|) ≤ M) :
    Integrable (fun q : ℝ × (E d × E d) => p q.1 q.2.1 *
      physicalForwardKernel d eta alpha gamma f s t q.1 q.2.1 q.2.2)
      (volume.prod (volume.prod volume)) ∧
    (∫ q : ℝ × (E d × E d), |p q.1 q.2.1 *
      physicalForwardKernel d eta alpha gamma f s t q.1 q.2.1 q.2.2|
      ∂(volume.prod (volume.prod volume))) ≤ M*beta*Real.sqrt (2*(t-s)/eta) := by
  let F := fun q : ℝ × (E d × E d) => p q.1 q.2.1 * physicalForwardKernel d eta alpha gamma f s t q.1 q.2.1 q.2.2
  have hF : AEStronglyMeasurable F (volume.prod (volume.prod volume)) :=
    ((hp.comp (measurable_fst.prodMk measurable_snd.fst)).mul
      (measurable_physicalForwardKernel d eta alpha hgamma hf s t)).aestronglyMeasurable
  have hsection (u : ℝ) : Integrable (fun q : E d × E d => F (u,q)) (volume.prod volume) ∧
      (∫ q : E d × E d, ‖F (u,q)‖ ∂(volume.prod volume)) ≤ M*beta*physicalForwardTimeWeight eta s t u := by
    by_cases hu : u ∈ Ioo s t
    · have hs := integrable_physicalForward_spatial_bound d heta halpha gamma f hgamma hf hb u (p u) (hpI u hu)
      refine ⟨hs.1,?_⟩
      calc
        _ ≤ (∫ z, |p u z|)*(beta*physicalForwardTimeWeight eta s t u) := by simpa only [F,Real.norm_eq_abs] using hs.2
        _ ≤ M*(beta*physicalForwardTimeWeight eta s t u) := mul_le_mul_of_nonneg_right (hpM u hu)
          (mul_nonneg hbeta (physicalForwardTimeWeight_nonneg eta s t u))
        _ = _ := by ring
    · have he : (fun q : E d × E d => F (u,q)) = 0 := by
        funext q
        simp only [F,physicalForwardKernel,hu,ite_false,mul_zero,Pi.zero_apply]
      refine ⟨by rw [he]; exact integrable_zero _ _ _,?_⟩
      have hz (q : E d × E d) : F (u,q) = 0 := congrFun he q
      simp only [hz,norm_zero,integral_zero,physicalForwardTimeWeight,indicator_of_notMem hu,mul_zero,le_refl]
  have htime : Integrable (fun u => ∫ q : E d × E d, ‖F (u,q)‖ ∂(volume.prod volume)) volume := by
    refine ((integrable_physicalForwardTimeWeight heta hst).1.const_mul (M*beta)).mono'
      hF.norm.integral_prod_right' (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun q => norm_nonneg _)]
    exact (hsection u).2
  have hi : Integrable F (volume.prod (volume.prod volume)) :=
    (integrable_prod_iff hF).2 ⟨Eventually.of_forall fun u => (hsection u).1,htime⟩
  refine ⟨hi,?_⟩
  calc
    _ = ∫ u, ∫ q : E d × E d, ‖F (u,q)‖ ∂(volume.prod volume) := by
      simpa only [Real.norm_eq_abs] using integral_prod (fun q => ‖F q‖) hi.norm
    _ ≤ ∫ u, M*beta*physicalForwardTimeWeight eta s t u := integral_mono htime
      ((integrable_physicalForwardTimeWeight heta hst).1.const_mul _) (fun u => (hsection u).2)
    _ = _ := by rw [integral_const_mul,(integrable_physicalForwardTimeWeight heta hst).2]

/-- The literal iterated operator agrees with the product integral whenever
its genuine source section is integrable. -/
lemma physicalForwardOperator_eq_product (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → E d)
    (f : ℝ → E d → E d) (p : ℝ → E d → ℝ) (s t : ℝ) (y : E d)
    (hi : Integrable (fun q : ℝ × E d => p q.1 q.2 *
      physicalForwardKernel d eta alpha gamma f s t q.1 q.2 y) (volume.prod volume)) :
    physicalForwardOperator d eta alpha gamma f p s t y =
      ∫ q : ℝ × E d, p q.1 q.2 * physicalForwardKernel d eta alpha gamma f s t q.1 q.2 y
        ∂(volume.prod volume) := by
  rw [integral_prod _ hi,physicalForwardOperator,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    by_cases hu : u ∈ Ioo s t
    · simp only [indicator_of_mem hu,physicalForwardKernel,hu,ite_true]
    · simp only [indicator_of_notMem hu,physicalForwardKernel,hu,ite_false,mul_zero,integral_zero]

/-- The literal operator has a.e. source integrability, an L1 terminal output,
and the one-step physical q bound. No residual iteration occurs here. -/
theorem integrable_physicalForwardOperator_bound (d : ℕ) {eta alpha beta M s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t) (hbeta : 0 ≤ beta) (hM : 0 ≤ M)
    (gamma : ℝ → E d) (f : ℝ → E d → E d) (hgamma : Measurable gamma)
    (hf : Measurable (Function.uncurry f)) (hb : ∀ u ∈ Ioo s t, ∀ z, ‖f u z‖ ≤ beta)
    (p : ℝ → E d → ℝ) (hp : Measurable (Function.uncurry p))
    (hpI : ∀ u ∈ Ioo s t, Integrable (p u) volume)
    (hpM : ∀ u ∈ Ioo s t, (∫ z, |p u z|) ≤ M) :
    (∀ᵐ y ∂volume, Integrable (fun q : ℝ × E d => p q.1 q.2 *
      physicalForwardKernel d eta alpha gamma f s t q.1 q.2 y) (volume.prod volume)) ∧
    Integrable (physicalForwardOperator d eta alpha gamma f p s t) volume ∧
    (∫ y, |physicalForwardOperator d eta alpha gamma f p s t y|) ≤ M*beta*Real.sqrt (2*(t-s)/eta) := by
  let F := fun q : ℝ × (E d × E d) => p q.1 q.2.1 * physicalForwardKernel d eta alpha gamma f s t q.1 q.2.1 q.2.2
  let G := fun q : (ℝ × E d) × E d => p q.1.1 q.1.2 * physicalForwardKernel d eta alpha gamma f s t q.1.1 q.1.2 q.2
  have hfull := integrable_physicalForward_triple_bound d heta halpha hst hbeta hM gamma f hgamma hf hb p hp hpI hpM
  have hassoc := measurePreserving_prodAssoc (volume : Measure ℝ) (volume : Measure (E d)) (volume : Measure (E d))
  have hG : Integrable G ((volume.prod volume).prod volume) := hassoc.integrable_comp_of_integrable hfull.1
  have he : physicalForwardOperator d eta alpha gamma f p s t =ᵐ[volume]
      (fun y => ∫ q : ℝ × E d, G (q,y) ∂(volume.prod volume)) := by
    filter_upwards [hG.prod_left_ae] with y hy
    exact physicalForwardOperator_eq_product d eta alpha gamma f p s t y hy
  have houtput : Integrable (physicalForwardOperator d eta alpha gamma f p s t) volume :=
    hG.integral_prod_right.congr he.symm
  have hnorm : Integrable (fun y => ∫ q : ℝ × E d, |G (q,y)| ∂(volume.prod volume)) volume := by
    simpa only [Real.norm_eq_abs] using hG.integral_norm_prod_right
  refine ⟨hG.prod_left_ae,houtput,?_⟩
  calc
    _ ≤ ∫ y, ∫ q : ℝ × E d, |G (q,y)| ∂(volume.prod volume) := by
      refine integral_mono_ae houtput.abs hnorm ?_
      filter_upwards [he] with y hy
      rw [hy]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun q : ℝ × E d => G (q,y))
    _ = ∫ q : (ℝ × E d) × E d, |G q| ∂((volume.prod volume).prod volume) := (integral_prod_symm _ hG.abs).symm
    _ = ∫ q : ℝ × (E d × E d), |F q| ∂(volume.prod (volume.prod volume)) := hassoc.integral_comp' (fun q => |F q|)
    _ ≤ _ := hfull.2

end SqrtDiffusion.Simulation.PhysicalTime
