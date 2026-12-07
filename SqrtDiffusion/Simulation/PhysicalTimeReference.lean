import SqrtDiffusion.Simulation.NestedOneCoinRecord
import SqrtDiffusion.Simulation.GaussianBridgeLaw

/-!
# Exact damped Gaussian reference in physical time

This module formalizes the reference transition from the frozen source,
SHA256 491b4e56d0f62094942dc4a07a10b4c915a9d2d5e3ca0523de46ac04bc41248f,
lines 2633–2664. It makes no discretization or accuracy claim.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace SqrtDiffusion.Simulation.PhysicalTime

/-- Physical-time variance, with the undamped branch evaluated directly. -/
def variance (eta alpha t : ℝ) : ℝ :=
  if alpha = 0 then 2 * eta * t else eta * (1 - Real.exp (-2 * alpha * t)) / alpha

/-- Damping over an elapsed physical time. -/
def damping (alpha t : ℝ) : ℝ := Real.exp (-alpha * t)

/-- Reference mean between absolute physical times. -/
def referenceMean (d : ℕ) (alpha : ℝ) (gamma : ℝ → OneCoin.E d)
    (s t : ℝ) (z : OneCoin.E d) : OneCoin.E d :=
  gamma t + damping alpha (t-s) • (z-gamma s)

/-- One actual standard-normal reference draw. -/
def referenceDraw (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → OneCoin.E d)
    (s t : ℝ) (z g : OneCoin.E d) : OneCoin.E d :=
  referenceMean d alpha gamma s t z + Real.sqrt (variance eta alpha (t-s)) • g

/-- The reference endpoint law is the pushforward of an actual standard Gaussian. -/
def referenceLaw (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → OneCoin.E d)
    (s t : ℝ) (z : OneCoin.E d) : Measure (OneCoin.E d) :=
  (stdGaussian (OneCoin.E d)).map (referenceDraw d eta alpha gamma s t z)

@[simp] lemma variance_alpha_zero (eta t : ℝ) : variance eta 0 t = 2 * eta * t := by
  simp [variance]

@[simp] lemma variance_zero (eta alpha : ℝ) : variance eta alpha 0 = 0 := by
  simp [variance]

@[simp] lemma damping_zero (alpha : ℝ) : damping alpha 0 = 1 := by
  simp [damping]

@[simp] lemma damping_alpha_zero (t : ℝ) : damping 0 t = 1 := by
  simp [damping]

lemma damping_pos (alpha t : ℝ) : 0 < damping alpha t := Real.exp_pos _

lemma damping_add (alpha u v : ℝ) :
    damping alpha (u+v) = damping alpha u * damping alpha v := by
  simp only [damping, mul_add, Real.exp_add]

lemma damping_sq (alpha t : ℝ) :
    damping alpha t ^ 2 = Real.exp (-2 * alpha * t) := by
  simp only [damping, pow_two, ← Real.exp_add]
  congr 1
  ring

lemma variance_add (eta alpha u v : ℝ) :
    variance eta alpha (u+v) =
      damping alpha v ^ 2 * variance eta alpha u + variance eta alpha v := by
  by_cases ha : alpha = 0
  · subst alpha
    simp only [variance_alpha_zero, damping_alpha_zero, one_pow, one_mul]
    ring
  · simp only [variance, ite_eq_right ha, damping_sq]
    rw [show -2 * alpha * (u+v) = -2 * alpha * u + -2 * alpha * v by ring,
      Real.exp_add]
    ring

lemma variance_nonneg {eta alpha t : ℝ} (heta : 0 ≤ eta)
    (halpha : 0 ≤ alpha) (ht : 0 ≤ t) : 0 ≤ variance eta alpha t := by
  by_cases ha : alpha = 0
  · simp only [ha, variance_alpha_zero]
    positivity
  · rw [variance, ite_eq_right ha]
    apply div_nonneg (mul_nonneg heta _) halpha
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))

lemma variance_pos {eta alpha t : ℝ} (heta : 0 < eta)
    (halpha : 0 ≤ alpha) (ht : 0 < t) : 0 < variance eta alpha t := by
  by_cases ha : alpha = 0
  · simp only [ha, variance_alpha_zero]
    positivity
  · have hap : 0 < alpha := lt_of_le_of_ne halpha (Ne.symm ha)
    rw [variance, ite_eq_right ha]
    apply div_pos (mul_pos heta _) hap
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))

lemma continuous_variance (eta alpha : ℝ) : Continuous (variance eta alpha) := by
  unfold variance
  by_cases ha : alpha = 0
  · simp only [ite_eq_left ha]
    fun_prop
  · simp only [ite_eq_right ha]
    fun_prop

lemma measurable_variance (eta alpha : ℝ) : Measurable (variance eta alpha) :=
  (continuous_variance eta alpha).measurable

lemma continuous_damping (alpha : ℝ) : Continuous (damping alpha) := by
  unfold damping
  fun_prop

lemma measurable_damping (alpha : ℝ) : Measurable (damping alpha) :=
  (continuous_damping alpha).measurable

@[simp] lemma referenceMean_self (d : ℕ) (alpha : ℝ) (gamma : ℝ → OneCoin.E d)
    (s : ℝ) (z : OneCoin.E d) : referenceMean d alpha gamma s s z = z := by
  simp [referenceMean]

@[simp] lemma referenceDraw_self (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (s : ℝ) (z g : OneCoin.E d) :
    referenceDraw d eta alpha gamma s s z g = z := by
  simp [referenceDraw]

lemma referenceMean_comp (d : ℕ) (alpha : ℝ) (gamma : ℝ → OneCoin.E d)
    (s u t : ℝ) (z : OneCoin.E d) :
    referenceMean d alpha gamma u t (referenceMean d alpha gamma s u z) =
      referenceMean d alpha gamma s t z := by
  have hd : damping alpha (t-s) = damping alpha (t-u) * damping alpha (u-s) := by
    rw [show t-s = (t-u)+(u-s) by ring, damping_add]
  simp only [referenceMean, add_sub_cancel_left, smul_smul, hd]

section Measurability
variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_referenceMean (d : ℕ) (alpha : ℝ) {gamma : ℝ → OneCoin.E d}
    (hgamma : Measurable gamma) {s t : Ω → ℝ} {z : Ω → OneCoin.E d}
    (hs : Measurable s) (ht : Measurable t) (hz : Measurable z) :
    Measurable (fun w => referenceMean d alpha gamma (s w) (t w) (z w)) := by
  exact (hgamma.comp ht).add (((measurable_damping alpha).comp (ht.sub hs)).smul
    (hz.sub (hgamma.comp hs)))

lemma measurable_referenceDraw (d : ℕ) (eta alpha : ℝ) {gamma : ℝ → OneCoin.E d}
    (hgamma : Measurable gamma) {s t : Ω → ℝ} {z g : Ω → OneCoin.E d}
    (hs : Measurable s) (ht : Measurable t) (hz : Measurable z) (hg : Measurable g) :
    Measurable (fun w => referenceDraw d eta alpha gamma (s w) (t w) (z w) (g w)) := by
  exact (measurable_referenceMean d alpha hgamma hs ht hz).add
    ((((measurable_variance eta alpha).comp (ht.sub hs)).sqrt).smul hg)

end Measurability

lemma continuous_referenceDraw_noise (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (s t : ℝ) (z : OneCoin.E d) :
    Continuous (referenceDraw d eta alpha gamma s t z) := by
  unfold referenceDraw
  fun_prop

lemma referenceDraw_preserving (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (s t : ℝ) (z : OneCoin.E d) :
    MeasurePreserving (referenceDraw d eta alpha gamma s t z)
      (stdGaussian (OneCoin.E d)) (referenceLaw d eta alpha gamma s t z) :=
  ⟨(continuous_referenceDraw_noise d eta alpha gamma s t z).measurable, rfl⟩

/-- Continuous guide and input maps give a continuous reference mean. -/
lemma continuous_referenceMean {Ω : Type*} [TopologicalSpace Ω] (d : ℕ) (alpha : ℝ)
    {gamma : ℝ → OneCoin.E d} (hgamma : Continuous gamma)
    {s t : Ω → ℝ} {z : Ω → OneCoin.E d}
    (hs : Continuous s) (ht : Continuous t) (hz : Continuous z) :
    Continuous (fun w => referenceMean d alpha gamma (s w) (t w) (z w)) := by
  exact (hgamma.comp ht).add (((continuous_damping alpha).comp (ht.sub hs)).smul
    (hz.sub (hgamma.comp hs)))

/-- Continuous guide and input maps give a continuous reference draw. -/
lemma continuous_referenceDraw {Ω : Type*} [TopologicalSpace Ω] (d : ℕ) (eta alpha : ℝ)
    {gamma : ℝ → OneCoin.E d} (hgamma : Continuous gamma)
    {s t : Ω → ℝ} {z g : Ω → OneCoin.E d}
    (hs : Continuous s) (ht : Continuous t) (hz : Continuous z) (hg : Continuous g) :
    Continuous (fun w => referenceDraw d eta alpha gamma (s w) (t w) (z w) (g w)) := by
  exact (continuous_referenceMean d alpha hgamma hs ht hz).add
    ((((continuous_variance eta alpha).comp (ht.sub hs)).sqrt).smul hg)

@[simp] lemma referenceLaw_self (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (s : ℝ) (z : OneCoin.E d) :
    referenceLaw d eta alpha gamma s s z = Measure.dirac z := by
  unfold referenceLaw
  have he : referenceDraw d eta alpha gamma s s z = fun _ => z := by
    funext g
    exact referenceDraw_self d eta alpha gamma s z g
  rw [he]
  simp

/-- The exact affine composition of two reference draws, before taking laws. -/
lemma referenceDraw_comp (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → OneCoin.E d)
    (s u t : ℝ) (z g₁ g₂ : OneCoin.E d) :
    referenceDraw d eta alpha gamma u t
        (referenceDraw d eta alpha gamma s u z g₁) g₂ =
      referenceMean d alpha gamma s t z +
        (damping alpha (t-u) * Real.sqrt (variance eta alpha (u-s))) • g₁ +
        Real.sqrt (variance eta alpha (t-u)) • g₂ := by
  have hd : damping alpha (t-s) = damping alpha (t-u) * damping alpha (u-s) := by
    rw [show t-s = (t-u)+(u-s) by ring, damping_add]
  simp only [referenceDraw, referenceMean, hd]
  module

/-- Exact composition of two independent Gaussian draws at ordered physical times.
The guide is arbitrary: no regularity assumption is needed at fixed times. -/
theorem referenceGaussian_comp_preserving (d : ℕ) {eta alpha s u t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hsu : s ≤ u) (hut : u ≤ t)
    (gamma : ℝ → OneCoin.E d) (z : OneCoin.E d) :
    MeasurePreserving (fun q : OneCoin.E d × OneCoin.E d =>
      referenceDraw d eta alpha gamma u t
        (referenceDraw d eta alpha gamma s u z q.1) q.2)
      ((stdGaussian (OneCoin.E d)).prod (stdGaussian (OneCoin.E d)))
      (referenceLaw d eta alpha gamma s t z) := by
  by_cases hst : s = t
  · have hus : u = s := le_antisymm (hst ▸ hut) hsu
    subst t
    subst u
    simp only [referenceDraw_self, referenceLaw_self]
    exact ⟨measurable_const, by simp⟩
  have hstp : 0 < t-s := sub_pos.mpr (lt_of_le_of_ne (hsu.trans hut) hst)
  let A := damping alpha (t-u) * Real.sqrt (variance eta alpha (u-s))
  let B := Real.sqrt (variance eta alpha (t-u))
  let C := Real.sqrt (variance eta alpha (t-s))
  have hVu := variance_nonneg heta.le halpha (sub_nonneg.mpr hsu)
  have hVv := variance_nonneg heta.le halpha (sub_nonneg.mpr hut)
  have hVt := variance_pos heta halpha hstp
  have hC : C ≠ 0 := (Real.sqrt_pos.mpr hVt).ne'
  have hsq : A^2+B^2=C^2 := by
    dsimp [A,B,C]
    rw [mul_pow, Real.sq_sqrt hVu, Real.sq_sqrt hVv, Real.sq_sqrt hVt.le]
    rw [show t-s = (u-s)+(t-u) by ring, variance_add]
  have hab : (A/C)^2+(B/C)^2=1 := by
    rw [div_pow, div_pow, ← add_div, hsq, div_self (pow_ne_zero 2 hC)]
  have hr := gaussianBridge_rotation_preserving d (A/C) (B/C) hab
  have hp := (measurePreserving_fst (μ := stdGaussian (OneCoin.E d))
    (ν := stdGaussian (OneCoin.E d))).comp hr
  have hf := referenceDraw_preserving d eta alpha gamma s t z
  convert hf.comp hp using 1
  funext q
  rw [referenceDraw_comp]
  change referenceMean d alpha gamma s t z + A • q.1 + B • q.2 =
    referenceMean d alpha gamma s t z + C • ((A/C) • q.1 + (B/C) • q.2)
  rw [smul_add, smul_smul, smul_smul,
    mul_div_cancel₀ A hC, mul_div_cancel₀ B hC, add_assoc]

/-- Transition composition after the first Gaussian draw has already been mapped. -/
theorem referenceStep_preserving (d : ℕ) {eta alpha s u t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hsu : s ≤ u) (hut : u ≤ t)
    (gamma : ℝ → OneCoin.E d) (z : OneCoin.E d) :
    MeasurePreserving (fun q : OneCoin.E d × OneCoin.E d =>
      referenceDraw d eta alpha gamma u t q.1 q.2)
      ((referenceLaw d eta alpha gamma s u z).prod (stdGaussian (OneCoin.E d)))
      (referenceLaw d eta alpha gamma s t z) := by
  have hp := (referenceDraw_preserving d eta alpha gamma s u z).prod
    (MeasurePreserving.id (stdGaussian (OneCoin.E d)))
  have hm : Measurable (fun q : OneCoin.E d × OneCoin.E d =>
      referenceDraw d eta alpha gamma u t q.1 q.2) := by
    unfold referenceDraw referenceMean
    fun_prop
  refine ⟨hm, ?_⟩
  rw [← hp.map_eq, Measure.map_map hm hp.measurable]
  exact (referenceGaussian_comp_preserving d heta halpha hsu hut gamma z).map_eq

/-- Pushforward endpoint-law version of exact Gaussian transition composition. -/
theorem referenceGaussian_comp_law (d : ℕ) {eta alpha s u t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hsu : s ≤ u) (hut : u ≤ t)
    (gamma : ℝ → OneCoin.E d) (z : OneCoin.E d) :
    ((stdGaussian (OneCoin.E d)).prod (stdGaussian (OneCoin.E d))).map
      (fun q => referenceDraw d eta alpha gamma u t
        (referenceDraw d eta alpha gamma s u z q.1) q.2) =
      referenceLaw d eta alpha gamma s t z :=
  (referenceGaussian_comp_preserving d heta halpha hsu hut gamma z).map_eq

@[simp] lemma referenceMean_alpha_zero (d : ℕ) (gamma : ℝ → OneCoin.E d)
    (s t : ℝ) (z : OneCoin.E d) :
    referenceMean d 0 gamma s t z = gamma t + (z-gamma s) := by
  simp [referenceMean]

@[simp] lemma referenceDraw_alpha_zero (d : ℕ) (eta : ℝ) (gamma : ℝ → OneCoin.E d)
    (s t : ℝ) (z g : OneCoin.E d) :
    referenceDraw d eta 0 gamma s t z g =
      gamma t + (z-gamma s) + Real.sqrt (2*eta*(t-s)) • g := by
  simp [referenceDraw]

/-- The reference marginal when the starting point is the guide's initial value. -/
def marginalLaw (d : ℕ) (eta alpha : ℝ) (gamma : ℝ → OneCoin.E d)
    (t : ℝ) : Measure (OneCoin.E d) :=
  (stdGaussian (OneCoin.E d)).map
    (fun g => gamma t + Real.sqrt (variance eta alpha t) • g)

lemma marginalDraw_preserving (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (t : ℝ) :
    MeasurePreserving (fun g : OneCoin.E d => gamma t + Real.sqrt (variance eta alpha t) • g)
      (stdGaussian (OneCoin.E d)) (marginalLaw d eta alpha gamma t) :=
  ⟨by fun_prop, rfl⟩

lemma referenceLaw_initial_eq_marginalLaw (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (t : ℝ) :
    referenceLaw d eta alpha gamma 0 t (gamma 0) = marginalLaw d eta alpha gamma t := by
  unfold referenceLaw marginalLaw
  congr 1
  funext g
  simp [referenceDraw, referenceMean]

@[simp] lemma marginalLaw_zero (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) : marginalLaw d eta alpha gamma 0 = Measure.dirac (gamma 0) := by
  simp [marginalLaw]

/-- Adding the next independent Gaussian transition preserves the exact reference marginal. -/
theorem marginalStep_preserving (d : ℕ) {eta alpha u t : ℝ}
    (heta : 0 < eta) (halpha : 0 ≤ alpha) (hu : 0 ≤ u) (hut : u ≤ t)
    (gamma : ℝ → OneCoin.E d) :
    MeasurePreserving (fun q : OneCoin.E d × OneCoin.E d =>
      referenceDraw d eta alpha gamma u t q.1 q.2)
      ((marginalLaw d eta alpha gamma u).prod (stdGaussian (OneCoin.E d)))
      (marginalLaw d eta alpha gamma t) := by
  simpa only [referenceLaw_initial_eq_marginalLaw] using
    referenceStep_preserving d heta halpha hu hut gamma (gamma 0)

instance referenceLaw_isProbabilityMeasure (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (s t : ℝ) (z : OneCoin.E d) :
    IsProbabilityMeasure (referenceLaw d eta alpha gamma s t z) :=
  (Measure.isProbabilityMeasure_map_iff
    (continuous_referenceDraw_noise d eta alpha gamma s t z).measurable.aemeasurable).mpr
    inferInstance

instance marginalLaw_isProbabilityMeasure (d : ℕ) (eta alpha : ℝ)
    (gamma : ℝ → OneCoin.E d) (t : ℝ) :
    IsProbabilityMeasure (marginalLaw d eta alpha gamma t) := by
  rw [← referenceLaw_initial_eq_marginalLaw d eta alpha gamma t]
  infer_instance

end SqrtDiffusion.Simulation.PhysicalTime
