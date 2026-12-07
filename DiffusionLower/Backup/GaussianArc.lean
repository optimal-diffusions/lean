import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# The actual three-coordinate Gaussian arc of CCDR

Source: CCDR, arXiv:2602.01338v2, equations (13)--(15) and Appendix F,
`lem:ind-Gaussian`. Statement reviewed independently by `backup_reuse` and
released by the coordinator on 2026-10-17; see
`docs/lower/implementation/BACKUP-SOURCE-DEPENDENCIES.md`, Section 8.

The proof uses the characteristic-function method already used locally in
`SqrtDiffusion.Oracle.LocalizationBridge`; it does not assume any independence
conclusion, score regularity, or sampler accuracy.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace DiffusionLower.Backup

def arcTheta (r : ℝ) : ℝ := 2 * Real.pi * (1-r) / 3
def arcA (r : ℝ) : ℝ := (1+2*Real.cos (arcTheta r))/3
def arcB (r : ℝ) : ℝ := 2*Real.sin (arcTheta r)/Real.sqrt 3
def arcADot (r : ℝ) : ℝ := 4*Real.pi*Real.sin (arcTheta r)/9
def arcBDot (r : ℝ) : ℝ := -4*Real.pi*Real.cos (arcTheta r)/(3*Real.sqrt 3)
def arcVariance : ℝ := 8*Real.pi^2/27

theorem arcVariance_pos : 0 < arcVariance := by
  unfold arcVariance
  positivity

theorem arcVariance_le_three : arcVariance ≤ 3 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  unfold arcVariance
  nlinarith

theorem arc_coefficient_identities (r : ℝ) :
    arcA r ^ 2 + (1-arcA r)^2/2 + arcB r ^ 2/2 = 1 ∧
    arcA r * arcADot r - (1-arcA r)*arcADot r/2 + arcB r*arcBDot r/2 = 0 ∧
    3*arcADot r ^ 2/2 + arcBDot r ^ 2/2 = arcVariance := by
  have hs := Real.sin_sq_add_cos_sq (arcTheta r)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  unfold arcA arcB arcADot arcBDot arcVariance
  constructor
  · field_simp
    nlinarith
  constructor
  · field_simp
    rw [h3]
    ring
  · field_simp
    nlinarith [sq_nonneg Real.pi]

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def gaussianArc (r : ℝ) (p : E × (E × E)) : E :=
  arcA r • p.1 + (1-arcA r) • p.2.1 + arcB r • p.2.2

def gaussianArcVelocity (r : ℝ) (p : E × (E × E)) : E :=
  arcADot r • (p.1-p.2.1) + arcBDot r • p.2.2

@[fun_prop] theorem measurable_gaussianArc :
    Measurable (fun p : ℝ × (E × (E × E)) => gaussianArc p.1 p.2) := by
  unfold gaussianArc arcA arcB arcTheta
  fun_prop

@[fun_prop] theorem measurable_gaussianArcVelocity :
    Measurable (fun p : ℝ × (E × (E × E)) => gaussianArcVelocity p.1 p.2) := by
  unfold gaussianArcVelocity arcADot arcBDot arcTheta
  fun_prop

theorem gaussianArc_derivative (p : E × (E × E)) (r : ℝ) :
    HasDerivAt (fun t => gaussianArc t p) (gaussianArcVelocity r p) r := by
  have ht : HasDerivAt arcTheta (-(2*Real.pi/3)) r := by
    unfold arcTheta
    convert (((hasDerivAt_id r).const_sub 1).const_mul (2*Real.pi)).div_const 3 using 1
    · funext t; rfl
    · ring
  have ha : HasDerivAt arcA (arcADot r) r := by
    unfold arcA arcADot
    convert ((ht.cos.const_mul 2).const_add 1).div_const 3 using 1; ring
  have hb : HasDerivAt arcB (arcBDot r) r := by
    unfold arcB arcBDot
    convert (ht.sin.const_mul 2).div_const (Real.sqrt 3) using 1; ring
  convert ((ha.smul_const p.1).add ((ha.const_sub 1).smul_const p.2.1)).add
    (hb.smul_const p.2.2) using 1
  · funext t; rfl
  · simp only [gaussianArcVelocity, smul_sub, neg_smul]
    rfl

private def triplePair (a b c d e f : ℝ) : (E × (E × E)) →L[ℝ] (E × E) :=
  let x := ContinuousLinearMap.fst ℝ E (E × E)
  let y := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  let z := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))
  (a • x + b • y + c • z).prod (d • x + e • y + f • z)

private theorem triple_norm_identity (a b c d e f s t : ℝ)
    (h₁ : a^2+b^2+c^2=s^2) (h₂ : d^2+e^2+f^2=t^2)
    (h₃ : a*d+b*e+c*f=0) (L₀ L₁ : StrongDual ℝ E) :
    ‖a • L₀+d • L₁‖^2+‖b • L₀+e • L₁‖^2+‖c • L₀+f • L₁‖^2 =
    ‖s • L₀‖^2+‖t • L₁‖^2 := by
  let T := InnerProductSpace.toDual ℝ E
  let x := T.symm L₀
  let y := T.symm L₁
  have hx : T x = L₀ := T.apply_symm_apply L₀
  have hy : T y = L₁ := T.apply_symm_apply L₁
  have hmap (u v : ℝ) : T (u • x+v • y)=u • L₀+v • L₁ := by
    rw [map_add, map_smul, map_smul, hx, hy]
  rw [← hmap a d, ← hmap b e, ← hmap c f, ← hx, ← hy]
  simp only [← map_smul, T.norm_map, norm_add_sq_real,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination ‖x‖^2*h₁ + ‖y‖^2*h₂ + 2*inner ℝ x y*h₃

private theorem triplePair_gaussian (a b c d e f s t : ℝ)
    (h₁ : a^2+b^2+c^2=s^2) (h₂ : d^2+e^2+f^2=t^2)
    (h₃ : a*d+b*e+c*f=0) :
    ((stdGaussian E).prod ((stdGaussian E).prod (stdGaussian E))).map
      (triplePair a b c d e f) =
      ((stdGaussian E).map (fun x => s • x)).prod
        ((stdGaussian E).map (fun x => t • x)) := by
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  let diag : (E × E) →L[ℝ] (E × E) :=
    (s • ContinuousLinearMap.fst ℝ E E).prod (t • ContinuousLinearMap.snd ℝ E E)
  change _ = ((stdGaussian E).prod (stdGaussian E)).map diag
  apply Measure.ext_of_charFunDual
  funext L
  let L₀ := L.comp (.inl ℝ E E)
  let L₁ := L.comp (.inr ℝ E E)
  have he (u v : ℝ) (x : E) :
      L (u • x,v • x) = u * L (x,0) + v * L (0,x) := by
    rw [show (u • x,v • x) = u • (x,(0:E)) + v • ((0:E),x) by ext <;> simp,
      map_add, map_smul, map_smul]
    rfl
  have hx : (L.comp (triplePair a b c d e f)).comp (.inl ℝ E (E × E)) =
      a • L₀+d • L₁ := by
    ext x
    simpa [triplePair, L₀, L₁] using he a d x
  have hy : ((L.comp (triplePair a b c d e f)).comp (.inr ℝ E (E × E))).comp
      (.inl ℝ E E) = b • L₀+e • L₁ := by
    ext x
    simpa [triplePair, L₀, L₁] using he b e x
  have hz : ((L.comp (triplePair a b c d e f)).comp (.inr ℝ E (E × E))).comp
      (.inr ℝ E E) = c • L₀+f • L₁ := by
    ext x
    simpa [triplePair, L₀, L₁] using he c f x
  have hd₀ : (L.comp diag).comp (.inl ℝ E E) = s • L₀ := by
    ext x
    simpa [diag, L₀] using he s 0 x
  have hd₁ : (L.comp diag).comp (.inr ℝ E E) = t • L₁ := by
    ext x
    simpa [diag, L₁] using he 0 t x
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod, hx, hy, hz,
    charFunDual_map, charFunDual_prod, hd₀, hd₁]
  simp only [charFunDual_stdGaussian, ← Complex.exp_add]
  congr 1
  have hn := triple_norm_identity a b c d e f s t h₁ h₂ h₃ L₀ L₁
  have hr : -(‖a • L₀+d • L₁‖^2)/2 +
      (-(‖b • L₀+e • L₁‖^2)/2 + -(‖c • L₀+f • L₁‖^2)/2) =
      -(‖s • L₀‖^2)/2 + -(‖t • L₁‖^2)/2 := by linarith
  exact_mod_cast hr

/-- Isotropic Gaussian, represented by its actual affine standard seed. -/
def arcGaussian (h : E) (v : ℝ) : Measure E :=
  (stdGaussian E).map (fun g => h+Real.sqrt v • g)

instance arcGaussian_probability (h : E) (v : ℝ) : IsProbabilityMeasure (arcGaussian h v) := by
  unfold arcGaussian
  infer_instance

/-- The independent proposal and two auxiliary Gaussian draws of CCDR. -/
def arcTripleLaw (h : E) (v : ℝ) : Measure (E × (E × E)) :=
  (arcGaussian h v).prod ((arcGaussian h (v/2)).prod (arcGaussian 0 (v/2)))

instance arcTripleLaw_probability (h : E) (v : ℝ) : IsProbabilityMeasure (arcTripleLaw h v) := by
  unfold arcTripleLaw
  infer_instance

/-- The position and its velocity have their genuine product Gaussian law. -/
theorem gaussianArc_joint_law (h : E) {v : ℝ} (hv : 0 < v) (r : ℝ) :
    (arcTripleLaw h v).map (fun p => (gaussianArc r p,gaussianArcVelocity r p)) =
      (arcGaussian h v).prod (arcGaussian 0 (arcVariance*v)) := by
  let s := Real.sqrt v
  let t := Real.sqrt (v/2)
  let u := Real.sqrt (arcVariance*v)
  have hs : s^2=v := Real.sq_sqrt hv.le
  have ht : t^2=v/2 := Real.sq_sqrt (by positivity)
  have hu : u^2=arcVariance*v := Real.sq_sqrt (mul_nonneg arcVariance_pos.le hv.le)
  obtain ⟨h₁,h₂,h₃⟩ := arc_coefficient_identities r
  have hp₁ : (arcA r*s)^2+((1-arcA r)*t)^2+(arcB r*t)^2=s^2 := by
    calc
      _ = v*(arcA r^2+(1-arcA r)^2/2+arcB r^2/2) := by
        simp only [mul_pow, hs, ht]; ring
      _ = s^2 := by rw [h₁, mul_one, hs]
  have hp₂ : (arcADot r*s)^2+(-arcADot r*t)^2+(arcBDot r*t)^2=u^2 := by
    calc
      _ = v*(3*arcADot r^2/2+arcBDot r^2/2) := by
        simp only [mul_pow, neg_sq, hs, ht]; ring
      _ = u^2 := by rw [h₃, hu]; ring
  have hp₃ : (arcA r*s)*(arcADot r*s)+((1-arcA r)*t)*(-arcADot r*t)+
      (arcB r*t)*(arcBDot r*t)=0 := by
    calc
      _ = v*(arcA r*arcADot r-(1-arcA r)*arcADot r/2+arcB r*arcBDot r/2) := by
        calc
          _ = arcA r*arcADot r*s^2-(1-arcA r)*arcADot r*t^2+
              arcB r*arcBDot r*t^2 := by ring
          _ = _ := by rw [hs,ht]; ring
      _ = 0 := by rw [h₂,mul_zero]
  have hp := triplePair_gaussian (ι := ι) (arcA r*s) ((1-arcA r)*t) (arcB r*t)
    (arcADot r*s) (-arcADot r*t) (arcBDot r*t) s u hp₁ hp₂ hp₃
  have hmap := congrArg (fun m : Measure (E × E) => m.map (fun p => (h+p.1,p.2))) hp
  rw [Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)] at hmap
  unfold arcTripleLaw arcGaussian
  rw [Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  convert hmap using 1
  · congr 1
    funext p
    apply Prod.ext <;>
      simp [gaussianArc, gaussianArcVelocity, triplePair, s,t,
        smul_add, smul_sub, smul_smul] <;> module
  · congr 1
    funext p
    simp only [Function.comp_apply,zero_add]
    rfl

omit [Fintype ι] in
theorem gaussianArc_endpoints (p : E × (E × E)) :
    gaussianArc 0 p = p.2.1+p.2.2 ∧ gaussianArc 1 p = p.1 := by
  have hθ : arcTheta 0 = Real.pi-Real.pi/3 := by unfold arcTheta; ring
  have ha : arcA 0 = 0 := by
    simp only [arcA,hθ,Real.cos_pi_sub,Real.cos_pi_div_three]
    norm_num
  have hb : arcB 0 = 1 := by
    rw [arcB,hθ,Real.sin_pi_sub,Real.sin_pi_div_three]
    have h3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
  constructor
  · simp [gaussianArc,ha,hb]
  · norm_num [gaussianArc,arcA,arcB,arcTheta]

end DiffusionLower.Backup
