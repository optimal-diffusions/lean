import SqrtDiffusion.Algorithm.V3GeneralReduction
import SqrtDiffusion.Simulation.PhysicalTimeReferenceDensity
import SqrtDiffusion.Simulation.DriftForwardGaussian

/-!
# Exact deterministic clock and affine transport to physical time

This module only changes coordinates in existing integrals. It does not
construct a target law, impose a smallness condition, or identify a target with
a parametrix series. The undamped branch is included in every clock identity.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal RealInnerProductSpace
namespace SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Algorithm.Execution
open OneCoin

/-- Physical position to the existing reduced Brownian coordinate. -/
def toReduced (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d) (t : ℝ) (y : E d) : E d :=
  Real.exp (alpha*t) • (y-gamma t)

/-- The inverse affine coordinate map. -/
def fromReduced (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d) (t : ℝ) (x : E d) : E d :=
  gamma t + Real.exp (-alpha*t) • x

/-- The spatial Jacobian of the inverse physical affine map. -/
def physicalJacobian (d : ℕ) (alpha t : ℝ) : ℝ := Real.exp (alpha*t)^d

lemma physicalJacobian_pos (d : ℕ) (alpha t : ℝ) : 0 < physicalJacobian d alpha t :=
  pow_pos (Real.exp_pos _) _

lemma exp_neg_mul_exp (a : ℝ) : Real.exp (-a) * Real.exp a = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

@[simp] lemma toReduced_fromReduced (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (t : ℝ) (x : E d) : toReduced d alpha gamma t (fromReduced d alpha gamma t x) = x := by
  simp only [toReduced,fromReduced,add_sub_cancel_left,smul_smul]
  rw [show Real.exp (alpha*t) * Real.exp (-alpha*t) = 1 by
    rw [← Real.exp_add, show alpha*t + -alpha*t = 0 by ring,Real.exp_zero]]
  exact one_smul _ _

@[simp] lemma fromReduced_toReduced (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (t : ℝ) (x : E d) : fromReduced d alpha gamma t (toReduced d alpha gamma t x) = x := by
  simp only [toReduced,fromReduced,smul_smul]
  rw [show Real.exp (-alpha*t) * Real.exp (alpha*t) = 1 by
    rw [← Real.exp_add, show -alpha*t + alpha*t = 0 by ring,Real.exp_zero]]
  simp

lemma strictMono_bdClock {alpha : ℝ} (halpha : 0 ≤ alpha) : StrictMono (bdClock alpha) := by
  rcases halpha.eq_or_lt with h | h
  · subst h
    intro x y hxy
    simpa only [bdClock_zero_damping] using hxy
  · intro x y hxy
    simpa only [bdClock_pos_damping h] using correctorClock_strictMono h hxy

/-- The exact time derivative, including alpha = 0. -/
lemma hasDerivAt_bdClock (alpha t : ℝ) :
    HasDerivAt (bdClock alpha) (Real.exp (2*alpha*t)) t := by
  by_cases ha : alpha = 0
  · subst alpha
    have he : bdClock (0:ℝ) = id := funext bdClock_zero_damping
    rw [he]
    simpa using hasDerivAt_id t
  · have H := (((Real.hasDerivAt_exp (2*alpha*t)).comp t
      ((hasDerivAt_id t).const_mul (2*alpha))).sub_const 1).div_const (2*alpha)
    convert H using 1
    · funext u
      simp only [bdClock,ha,ite_false,correctorClock,Function.comp_apply,mul_assoc]
    · field_simp

/-- The source clock used by the existing unit-diffusivity forward equation. -/
def elapsedClock (eta alpha s u : ℝ) : ℝ := eta*(bdClock alpha u-bdClock alpha s)

def clockJacobian (eta alpha u : ℝ) : ℝ := eta*Real.exp (2*alpha*u)

lemma hasDerivAt_elapsedClock (eta alpha s u : ℝ) :
    HasDerivAt (elapsedClock eta alpha s) (clockJacobian eta alpha u) u := by
  exact ((hasDerivAt_bdClock alpha u).sub_const _).const_mul eta

lemma continuous_elapsedClock (eta alpha s : ℝ) : Continuous (elapsedClock eta alpha s) :=
  ((continuous_bdClock alpha).sub continuous_const).const_mul eta

@[simp] lemma elapsedClock_self (eta alpha s : ℝ) : elapsedClock eta alpha s s = 0 := by
  simp [elapsedClock]

lemma elapsedClock_pos {eta alpha s t : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (hst : s < t) : 0 < elapsedClock eta alpha s t :=
  mul_pos heta (sub_pos.mpr (strictMono_bdClock halpha hst))

/-- Exact time substitution, without a continuity premise on the integrand. -/
theorem elapsedClock_integral_substitution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {eta : ℝ} (heta : 0 < eta)
    (alpha s t : ℝ) (g : ℝ → F) :
    (∫ u in s..t, clockJacobian eta alpha u • g (elapsedClock eta alpha s u)) =
      ∫ v in 0..elapsedClock eta alpha s t, g v := by
  have H := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := g) (a := s) (b := t) (continuous_elapsedClock eta alpha s).continuousOn
    (fun u _ => hasDerivAt_elapsedClock eta alpha s u)
    (fun u _ => mul_nonneg heta.le (Real.exp_pos _).le)
  simpa only [Function.comp_apply,elapsedClock_self] using H

/-- Integrability is transported along with the time integral. -/
theorem elapsedClock_intervalIntegrable_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {eta : ℝ} (heta : 0 < eta)
    (alpha s t : ℝ) (g : ℝ → F) :
    IntervalIntegrable (fun u => clockJacobian eta alpha u • g (elapsedClock eta alpha s u))
        volume s t ↔ IntervalIntegrable g volume 0 (elapsedClock eta alpha s t) := by
  have H := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg
    (g := g) (a := s) (b := t) (continuous_elapsedClock eta alpha s).continuousOn
    (fun u _ => hasDerivAt_elapsedClock eta alpha s u)
    (fun u _ => mul_nonneg heta.le (Real.exp_pos _).le)
  simpa only [Function.comp_apply,elapsedClock_self] using H

/-- The variance in the literal physical Gaussian is exactly the transported
heat variance. No upper bound on the transformed horizon is used. -/
lemma variance_eq_clock (eta alpha s t : ℝ) :
    variance eta alpha (t-s) =
      Real.exp (-alpha*t)^2 * (2*elapsedClock eta alpha s t) := by
  by_cases ha : alpha = 0
  · subst alpha
    simp only [variance_alpha_zero,elapsedClock,bdClock_zero_damping,neg_zero,zero_mul,
      Real.exp_zero,one_pow,one_mul]
    ring
  · have hs : Real.exp (-2*alpha*(t-s)) =
        Real.exp (-2*alpha*t) * Real.exp (2*alpha*s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have ht : Real.exp (-alpha*t)^2 = Real.exp (-2*alpha*t) := by
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    simp only [variance,ha,ite_false,elapsedClock,bdClock,correctorClock,ht,hs]
    rw [show -2*alpha*t = -(2*alpha*t) by ring,Real.exp_neg]
    field_simp
    ring

lemma toReduced_sub_eq (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d)
    (s t : ℝ) (z y : E d) :
    toReduced d alpha gamma t y - toReduced d alpha gamma s z =
      Real.exp (alpha*t) • (y-referenceMean d alpha gamma s t z) := by
  have he : Real.exp (alpha*t) * damping alpha (t-s) = Real.exp (alpha*s) := by
    rw [damping,← Real.exp_add]
    congr 1
    ring
  simp only [toReduced,referenceMean,smul_sub,smul_add,smul_smul,he]
  module

lemma exp_neg_mul_inv (alpha t : ℝ) : (Real.exp (-alpha*t))⁻¹ = Real.exp (alpha*t) := by
  rw [← Real.exp_neg]
  congr 1
  ring

/-- Exact identification of the transported heat density with the literal
physical reference density. -/
theorem referenceDensity_eq_transported_heat (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (z y : E d) :
    referenceDensity d eta alpha gamma s t z y =
      physicalJacobian d alpha t * heatDensity d (elapsedClock eta alpha s t)
        (toReduced d alpha gamma t y-toReduced d alpha gamma s z) := by
  have hv := elapsedClock_pos heta halpha hst
  have hs : Real.sqrt (variance eta alpha (t-s)) =
      Real.exp (-alpha*t) * Real.sqrt (2*elapsedClock eta alpha s t) := by
    rw [variance_eq_clock,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have he : (Real.exp (-alpha*t))⁻¹ = Real.exp (alpha*t) := exp_neg_mul_inv alpha t
  simp only [referenceDensity,heatDensity,Oracle.affineGaussianDensity,hs,mul_inv_rev,
    mul_pow,Fintype.card_fin,sub_zero,toReduced_sub_eq,smul_smul,he,physicalJacobian]
  ring

/-- Exact identification of the transported forward factor. The exponential
at the source time is later cancelled by the reduced drift and time Jacobian. -/
theorem referenceForwardFactor_eq_transported_heat (d : ℕ) {eta alpha s t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hst : s < t)
    (gamma : ℝ → E d) (v z y : E d) :
    referenceForwardFactor d eta alpha gamma s t v z y =
      physicalJacobian d alpha t * Real.exp (alpha*s) *
        heatForwardFactor d (elapsedClock eta alpha s t) v
          (toReduced d alpha gamma s z) (toReduced d alpha gamma t y) := by
  have hd : damping alpha (t-s) = Real.exp (-alpha*t) * Real.exp (alpha*s) := by
    rw [damping,← Real.exp_add]
    congr 1
    ring
  rw [referenceForwardFactor,referenceDensity_eq_transported_heat d heta halpha hst,
    heatForwardFactor,toReduced_sub_eq,inner_smul_right,variance_eq_clock,hd]
  rw [show -alpha*t = -(alpha*t) by ring,Real.exp_neg]
  field_simp

/-- Affine substitution with the exact spatial Jacobian. -/
theorem integral_toReduced (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d) (t : ℝ)
    (g : E d → ℝ) :
    (∫ y, physicalJacobian d alpha t * g (toReduced d alpha gamma t y)) = ∫ x, g x := by
  rw [integral_const_mul]
  have hs := integral_add_right_eq_self (μ := (volume : Measure (E d)))
    (fun y => g (Real.exp (alpha*t) • y)) (-gamma t)
  simp only [← sub_eq_add_neg] at hs
  change physicalJacobian d alpha t * (∫ y, g (Real.exp (alpha*t) • (y-gamma t))) = _
  rw [hs,Measure.integral_comp_smul_of_nonneg volume g (Real.exp (alpha*t))
    (hR := (Real.exp_pos _).le)]
  simp only [smul_eq_mul,finrank_euclideanSpace,Fintype.card_fin,physicalJacobian]
  rw [← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (Real.exp_ne_zero _)),one_mul]

lemma integrable_toReduced (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d) (t : ℝ)
    {g : E d → ℝ} (hg : Integrable g volume) :
    Integrable (fun y => physicalJacobian d alpha t * g (toReduced d alpha gamma t y)) volume := by
  have hs := hg.comp_smul (Real.exp_ne_zero (alpha*t))
  have ht := (measurePreserving_add_right (volume : Measure (E d)) (-gamma t)).integrable_comp_of_integrable hs
  exact ht.const_mul _

lemma toReduced_quasiMeasurePreserving (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d) (t : ℝ) :
    Measure.QuasiMeasurePreserving (toReduced d alpha gamma t) (volume : Measure (E d)) volume := by
  exact (Measure.quasiMeasurePreserving_smul volume (Real.exp_ne_zero (alpha*t))).comp
    (measurePreserving_add_right (volume : Measure (E d)) (-gamma t)).quasiMeasurePreserving

/-- General affine density pushforward, reusing the same Haar Jacobian as the
existing Gaussian query theorem. -/
theorem map_withDensity_fromReduced (d : ℕ) (alpha : ℝ) (gamma : ℝ → E d) (t : ℝ)
    (g : E d → ℝ) (hg : Measurable g) :
    ((volume : Measure (E d)).withDensity (fun x => ENNReal.ofReal (g x))).map
        (fromReduced d alpha gamma t) =
      (volume : Measure (E d)).withDensity (fun y => ENNReal.ofReal
        (physicalJacobian d alpha t * g (toReduced d alpha gamma t y))) := by
  let a := Real.exp (-alpha*t)
  have ha : 0 < a := Real.exp_pos _
  let A := Oracle.gaussianAffineEquiv a ha (gamma t)
  have hvol : (volume : Measure (E d)).map A = ENNReal.ofReal (physicalJacobian d alpha t) • volume := by
    change (volume : Measure (E d)).map ((fun z => gamma t+z) ∘ fun x => a • x) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),Measure.map_addHaar_smul volume ha.ne']
    have hc : ENNReal.ofReal |(a^Module.finrank ℝ (E d))⁻¹| =
        ENNReal.ofReal (physicalJacobian d alpha t) := by
      rw [finrank_euclideanSpace,Fintype.card_fin,abs_of_pos (inv_pos.mpr (pow_pos ha _)),← inv_pow]
      simp only [a,exp_neg_mul_inv,physicalJacobian]
    rw [hc,Measure.map_smul _ (by fun_prop),Measure.IsAddLeftInvariant.map_add_left_eq_self]
  change ((volume : Measure (E d)).withDensity (fun x => ENNReal.ofReal (g x))).map A = _
  rw [Channel.map_withDensity_equiv _ _ _ hg.ennreal_ofReal,hvol,
    withDensity_smul_measure,← withDensity_smul]
  · congr 1
    funext y
    change ENNReal.ofReal (physicalJacobian d alpha t) *
      ENNReal.ofReal (g (a⁻¹ • (-gamma t+y))) = _
    rw [← ENNReal.ofReal_mul (physicalJacobian_pos d alpha t).le]
    congr 2
    simp only [a,exp_neg_mul_inv,toReduced]
    congr 1
    abel
  · exact hg.ennreal_ofReal.comp A.symm.measurable

end SqrtDiffusion.Simulation.PhysicalTime
