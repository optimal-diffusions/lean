import SqrtDiffusion.Algorithm.Execution.CorrectorDriftMeasurable
import SqrtDiffusion.Diffusion.BrownianHistoryFiltration

/-! # Actual labelled corrector drift as a bounded raw-progressive coefficient

The final producer uses the canonical Brownian baseline in the transformed
clock. It does not assume a diffusion solution or identify a changed law.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory ProbabilityTheory Set ScoreProgram
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- Literal result, including the program's off-domain zero branch. -/
def labelledCorrectorDrift (sigma : ℝ) (ω : H × VectorPath a b ι)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (run score (correctorDriftProgram hJ s h eta R (z ω.1) (m ω.1)
    (stored ω.1) sigma x)).1

omit [MeasurableSpace H] in
theorem labelledCorrectorDrift_offDomain (sigma : ℝ)
    (hsigma : sigma ∉ Icc 0 (correctorClock eta h))
    (ω : H × VectorPath a b ι) (x : EuclideanSpace ℝ ι) :
    labelledCorrectorDrift hJ s h eta R z m stored score sigma ω x = 0 := by
  simp [labelledCorrectorDrift, run_correctorDriftProgram, hsigma]

omit [MeasurableSpace H] in
theorem norm_labelledCorrectorDrift_le (heta : 0 < eta) (hR : 0 ≤ R)
    (sigma : ℝ) (ω : H × VectorPath a b ι) (x : EuclideanSpace ℝ ι) :
    ‖labelledCorrectorDrift hJ s h eta R z m stored score sigma ω x‖ ≤ R :=
  correctorDriftProgram_replies_norm hJ s h eta R (z ω.1) (m ω.1) (stored ω.1)
    heta hR sigma x (run_replies score _)

theorem isProgressive_labelledCorrectorDrift (hab : a ≤ b)
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry score))
    (X : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hX : IsProgressive (brownianHistoryFiltration hab) X) :
    IsProgressive (brownianHistoryFiltration hab)
      (fun t ω => labelledCorrectorDrift hJ s h eta R z m stored score t ω (X t ω)) := by
  intro t
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab t
  exact (measurable_correctorDriftProgram_run hJ s h eta R
    ((measurable_label_at hab t z hz).comp measurable_snd)
    ((measurable_label_at hab t m hm).comp measurable_snd) (hX t)
    ((measurable_label_at hab t stored hp).comp measurable_snd)
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp measurable_fst))
    score hscore).fst

/-- Canonical baseline: zero initially almost surely under vectorPathLaw, not
on every raw continuous path. All cache/history dependence is in H. -/
def correctorBrownianBaseline (t : Icc 0 (correctorClock eta h))
    (ω : H × VectorPath 0 (correctorClock eta h) ι) : EuclideanSpace ℝ ι :=
  Real.sqrt (2 * eta) • brownianValue t ω

def correctorBrownianCoefficient (t : Icc 0 (correctorClock eta h))
    (ω : H × VectorPath 0 (correctorClock eta h) ι) : EuclideanSpace ℝ ι :=
  (Real.sqrt (2 * eta))⁻¹ • labelledCorrectorDrift hJ s h eta R z m stored score t ω
    (correctorBrownianBaseline h eta t ω)

theorem isProgressive_correctorBrownianCoefficient (heta : 0 < eta) (hh : 0 ≤ h)
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry score)) :
    IsProgressive (brownianHistoryFiltration (correctorClock_nonneg heta hh))
      (correctorBrownianCoefficient hJ s h eta R z m stored score) := by
  have hbase : IsProgressive (brownianHistoryFiltration (correctorClock_nonneg heta hh))
      (correctorBrownianBaseline (H := H) (ι := ι) h eta) :=
    fun t => (isProgressive_brownianValue (correctorClock_nonneg heta hh) t).const_smul (Real.sqrt (2 * eta))
  have hd := isProgressive_labelledCorrectorDrift hJ s h eta R z m stored score
    (correctorClock_nonneg heta hh) hz hm hp hscore _ hbase
  exact fun t => (hd t).const_smul ((Real.sqrt (2 * eta))⁻¹)

omit [MeasurableSpace H] in
theorem norm_correctorBrownianCoefficient_le (heta : 0 < eta) (hR : 0 ≤ R)
    (t : Icc 0 (correctorClock eta h)) (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    ‖correctorBrownianCoefficient hJ s h eta R z m stored score t ω‖ ≤
      R / Real.sqrt (2 * eta) := by
  rw [correctorBrownianCoefficient, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  simpa only [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left
    (norm_labelledCorrectorDrift_le hJ s h eta R z m stored score heta hR t ω _)
    (inv_nonneg.mpr (Real.sqrt_nonneg (2 * eta)))

omit [MeasurableSpace H] in
theorem correctorBrownianCoefficient_recovers_drift (heta : 0 < eta)
    (t : Icc 0 (correctorClock eta h)) (ω : H × VectorPath 0 (correctorClock eta h) ι) :
    Real.sqrt (2 * eta) • correctorBrownianCoefficient hJ s h eta R z m stored score t ω =
    labelledCorrectorDrift hJ s h eta R z m stored score t ω
      (correctorBrownianBaseline h eta t ω) := by
  have hn : Real.sqrt (2 * eta) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  simp only [correctorBrownianCoefficient, smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- All source-facing hypotheses of the bounded progressive approximation API,
with the actual Brownian baseline and every original label retained. -/
theorem correctorBrownianCoefficient_boundedProgressive
    (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)
    (hscore : Measurable (Function.uncurry score)) :
    IsProgressive (brownianHistoryFiltration (correctorClock_nonneg heta hh))
      (correctorBrownianCoefficient hJ s h eta R z m stored score) ∧
    0 ≤ R / Real.sqrt (2 * eta) ∧
    ∀ t ω, ‖correctorBrownianCoefficient hJ s h eta R z m stored score t ω‖ ≤
      R / Real.sqrt (2 * eta) :=
  ⟨isProgressive_correctorBrownianCoefficient hJ s h eta R z m stored score
      heta hh hz hm hp hscore,
    div_nonneg hR (Real.sqrt_nonneg _),
    norm_correctorBrownianCoefficient_le hJ s h eta R z m stored score heta hR⟩

end SqrtDiffusion.Algorithm.Execution
