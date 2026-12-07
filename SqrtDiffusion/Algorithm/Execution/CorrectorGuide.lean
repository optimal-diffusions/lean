import SqrtDiffusion.Algorithm.Execution.CorrectorDerivative

/-! # The actual unlagged guide, computed without score instructions -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set MeasureTheory Filter
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)

def correctorGuide (z m : E) (stored : CorrectorStored J ι) (u : ℝ) : E :=
  correctorStoredEval hJ s h z m stored u - (1 - Real.exp (-eta * (u - s))) • (z - m)

def correctorGuideDerivative (z m : E) (stored : CorrectorStored J ι) (u : ℝ) : E :=
  correctorStoredDerivative hJ s h m stored u - (eta * Real.exp (-eta * (u - s))) • (z - m)

def correctorGuidingMean (z m : E) (stored : CorrectorStored J ι) (u : ℝ) : E :=
  (1 + eta)⁻¹ • (correctorGuideDerivative hJ s h eta z m stored u +
    eta • correctorGuide hJ s h eta z m stored u)

theorem continuous_correctorGuide (z m : E) (stored : CorrectorStored J ι) :
    Continuous (correctorGuide hJ s h eta z m stored) := by
  apply (continuous_correctorStoredEval hJ s h z m stored).sub
  fun_prop

theorem correctorGuide_self (hh : 0 < h) (z m : E) (stored : CorrectorStored J ι) :
    correctorGuide hJ s h eta z m stored s = z := by
  simp [correctorGuide, correctorStoredEval_self hJ s hh]

theorem correctorGuide_ode (heta : 0 < eta) (z m : E) (stored : CorrectorStored J ι) (u : ℝ) :
    correctorGuideDerivative hJ s h eta z m stored u + eta • correctorGuide hJ s h eta z m stored u =
      (1 + eta) • correctorGuidingMean hJ s h eta z m stored u := by
  rw [correctorGuidingMean, smul_smul, mul_inv_cancel₀ (by positivity : 1 + eta ≠ 0), one_smul]

omit hJ h in
theorem hasDerivAt_correctorGuideAdjustment (z m : E) (u : ℝ) :
    HasDerivAt (fun t => (1 - Real.exp (-eta * (t - s))) • (z - m))
      ((eta * Real.exp (-eta * (u - s))) • (z - m)) u := by
  have hd := ((((hasDerivAt_id u).sub_const s).const_mul (-eta)).exp.const_sub 1).smul_const (z - m)
  convert hd using 1 <;> simp only [id_eq]
  congr 1
  ring

theorem hasDerivAt_correctorGuide_of (z m : E) (stored : CorrectorStored J ι) (u : ℝ)
    (hd : HasDerivAt (correctorStoredEval hJ s h z m stored)
      (correctorStoredDerivative hJ s h m stored u) u) :
    HasDerivAt (correctorGuide hJ s h eta z m stored) (correctorGuideDerivative hJ s h eta z m stored u) u :=
  hd.sub (hasDerivAt_correctorGuideAdjustment s eta z m u)

theorem hasDerivWithinAt_correctorGuide_of (z m : E) (stored : CorrectorStored J ι) (u : ℝ) (A : Set ℝ)
    (hd : HasDerivWithinAt (correctorStoredEval hJ s h z m stored)
      (correctorStoredDerivative hJ s h m stored u) A u) :
    HasDerivWithinAt (correctorGuide hJ s h eta z m stored)
      (correctorGuideDerivative hJ s h eta z m stored u) A u :=
  hd.sub (hasDerivAt_correctorGuideAdjustment s eta z m u).hasDerivWithinAt

theorem ae_hasDerivAt_correctorGuide (hh : 0 < h) (z m : E) (stored : CorrectorStored J ι) :
    ∀ᵐ u : ℝ, u ∈ Icc s (s + h) →
      HasDerivAt (correctorGuide hJ s h eta z m stored) (correctorGuideDerivative hJ s h eta z m stored u) u := by
  filter_upwards [ae_hasDerivAt_correctorStoredEval hJ s hh z m stored] with u hu hmem
  exact hasDerivAt_correctorGuide_of hJ s h eta z m stored u (hu hmem)

/-- Only deterministic time-a.e. invariance under finite-join derivative choices. -/
theorem correctorGuidingMean_ae_alternate (z m : E) (stored : CorrectorStored J ι) (D : ℝ → E)
    (hD : ∀ u, u ∉ correctorJoins J s h → D u = correctorStoredDerivative hJ s h m stored u) :
    (fun u => (1 + eta)⁻¹ • (D u - (eta * Real.exp (-eta * (u - s))) • (z - m) +
      eta • correctorGuide hJ s h eta z m stored u)) =ᵐ[volume]
      correctorGuidingMean hJ s h eta z m stored := by
  filter_upwards [ae_not_mem_correctorJoins J s h] with u hu
  rw [hD u hu]
  rfl

variable {α : Type v} [MeasurableSpace α]

theorem measurable_correctorGuide {z m : α → E} {stored : α → CorrectorStored J ι} {t : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => correctorGuide hJ s h eta (z p) (m p) (stored p) (t p)) :=
  (measurable_correctorStoredEval_joint hJ s h hz hm hp ht).sub
    ((measurable_const.sub (((ht.sub_const s).const_mul (-eta)).exp)).smul (hz.sub hm))

theorem measurable_correctorGuideDerivative {z m : α → E} {stored : α → CorrectorStored J ι} {t : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => correctorGuideDerivative hJ s h eta (z p) (m p) (stored p) (t p)) :=
  (measurable_correctorStoredDerivative_joint hJ s h hm hp ht).sub
    (((((ht.sub_const s).const_mul (-eta)).exp).const_mul eta).smul (hz.sub hm))

theorem measurable_correctorGuidingMean {z m : α → E} {stored : α → CorrectorStored J ι} {t : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => correctorGuidingMean hJ s h eta (z p) (m p) (stored p) (t p)) :=
  ((measurable_correctorGuideDerivative hJ s h eta hz hm hp ht).add
    ((measurable_correctorGuide hJ s h eta hz hm hp ht).const_smul eta)).const_smul (1 + eta)⁻¹

end SqrtDiffusion.Algorithm.Execution
