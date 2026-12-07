import SqrtDiffusion.Algorithm.Execution.CorrectorGuidePieces
import SqrtDiffusion.Algorithm.Execution.CorrectorPrimitiveLipschitz
import SqrtDiffusion.Algorithm.Execution.CorrectorV3StoredEnvelope

/-! # The unlagged guide: closed integral equation, integrability, bounds, Euler forms

The unlagged guiding trajectory of `eq:guiding-trajectory`,
`Z^G(s+τ) = Z^P(s+τ) - (1 - e^{-ητ})·r̂_s`, is `correctorGuide`, and the guiding mean
`m̂^G = (Ż^G + η Z^G)/(1+η)` is `correctorGuidingMean`.  Because the guiding mean is *defined*
from the derivative, the forced linear ODE `correctorGuide_ode` is definitional, and the only
analytic content of the integral equation is the fundamental theorem of calculus for the stored
predictor curve, through a unified right-derivative statement that covers all three stored tags.

No nonconstant-clock hypothesis (`eta ≠ 1`) is used anywhere: the unlagged guide has no lag
factor `1 - η`, so the selected stored derivative is read at the identity time change.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set MeasureTheory Filter
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)

/-! ## U1. A unified right derivative of the stored predictor curve -/

/-- Every nonterminal time of the local interval has the selected right derivative, for all
three stored tags: the fine array, the coarse array, and the Euler tags. -/
theorem hasDerivWithinAt_correctorStoredEval_right (hh : 0 < h) (z m : E)
    (stored : CorrectorStored J ι) {u : ℝ} (hu : u ∈ Ico s (s + h)) :
    HasDerivWithinAt (correctorStoredEval hJ s h z m stored)
      (correctorStoredDerivative hJ s h m stored u) (Ici u) u := by
  rcases stored with v | v
  · exact (hasDerivAt_fineStoredEval hJ s h z m v u).hasDerivWithinAt
  · cases v with
    | none =>
      change HasDerivWithinAt (fun t => directEulerCurve s z m t + 0)
        (Real.exp (u - s) • m + 0) (Ici u) u
      simpa only [add_zero] using (hasDerivAt_directEulerCurve s z m u).hasDerivWithinAt
    | some values =>
      exact hasDerivWithinAt_coarseStoredEval_selected_right_of_mem hJ s h hh z m values hu

/-- The unlagged guide inherits the unified right derivative of the stored curve. -/
theorem hasDerivWithinAt_correctorGuide_right (hh : 0 < h) (z m : E)
    (stored : CorrectorStored J ι) {u : ℝ} (hu : u ∈ Ico s (s + h)) :
    HasDerivWithinAt (correctorGuide hJ s h eta z m stored)
      (correctorGuideDerivative hJ s h eta z m stored u) (Ici u) u :=
  hasDerivWithinAt_correctorGuide_of hJ s h eta z m stored u _
    (hasDerivWithinAt_correctorStoredEval_right hJ s h hh z m stored hu)

/-! ## U3. Local integrability of the guiding mean -/

/-- The selected stored derivative is locally integrable in physical time. -/
theorem locallyIntegrable_correctorStoredDerivative (m : E) (stored : CorrectorStored J ι) :
    LocallyIntegrable (correctorStoredDerivative hJ s h m stored) volume :=
  CorrectorV3.locallyIntegrable_correctorStoredDerivative_comp hJ s h m stored
    (q := fun t => t) continuous_id

/-- The derivative of the unlagged guide is locally integrable; only the `e^{-ητ}` term is
added to the selected stored derivative, and it is continuous. -/
theorem locallyIntegrable_correctorGuideDerivative (z m : E) (stored : CorrectorStored J ι) :
    LocallyIntegrable (correctorGuideDerivative hJ s h eta z m stored) volume := by
  have hc : Continuous (fun t : ℝ => (eta * Real.exp (-eta * (t - s))) • (z - m)) := by fun_prop
  exact (locallyIntegrable_correctorStoredDerivative hJ s h m stored).sub hc.locallyIntegrable

/-- The unlagged guiding mean is locally integrable. -/
theorem locallyIntegrable_correctorGuidingMean (z m : E) (stored : CorrectorStored J ι) :
    LocallyIntegrable (correctorGuidingMean hJ s h eta z m stored) volume :=
  ((locallyIntegrable_correctorGuideDerivative hJ s h eta z m stored).add
    ((continuous_correctorGuide hJ s h eta z m stored).locallyIntegrable.smul eta)).smul (1 + eta)⁻¹

/-- The unlagged guiding mean is locally integrable in the elapsed time `τ ↦ s + τ`. -/
theorem locallyIntegrable_correctorGuidingMean_comp (z m : E) (stored : CorrectorStored J ι) :
    LocallyIntegrable (fun t => correctorGuidingMean hJ s h eta z m stored (s + t)) volume := by
  have hA := CorrectorV3.locallyIntegrable_correctorStoredDerivative_comp hJ s h m stored
    (q := fun t => s + t) (by fun_prop)
  have hB : Continuous (fun t : ℝ => (eta * Real.exp (-eta * (s + t - s))) • (z - m)) := by
    fun_prop
  have hD : LocallyIntegrable
      (fun t => correctorGuideDerivative hJ s h eta z m stored (s + t)) volume :=
    hA.sub hB.locallyIntegrable
  have hG : Continuous (fun t => correctorGuide hJ s h eta z m stored (s + t)) :=
    (continuous_correctorGuide hJ s h eta z m stored).comp (by fun_prop)
  exact (hD.add (hG.locallyIntegrable.smul eta)).smul (1 + eta)⁻¹

/-- The derivative of the unlagged guide is integrable on every compact time interval. -/
theorem intervalIntegrable_correctorGuideDerivative (z m : E) (stored : CorrectorStored J ι)
    (a b : ℝ) :
    IntervalIntegrable (correctorGuideDerivative hJ s h eta z m stored) volume a b :=
  (intervalIntegrable_iff').mpr
    ((locallyIntegrable_correctorGuideDerivative hJ s h eta z m stored).integrableOn_isCompact
      isCompact_uIcc)

/-! ## U2. The closed integral equation -/

/-- The forced drift of the unlagged guide is its derivative; the guiding mean is defined as
`(1+η)⁻¹(Ż^G + η Z^G)`, so this is the rearranged `correctorGuide_ode`. -/
theorem correctorGuide_forcing_eq_derivative (heta : 0 < eta) (z m : E)
    (stored : CorrectorStored J ι) (u : ℝ) :
    (1 + eta) • correctorGuidingMean hJ s h eta z m stored u -
        eta • correctorGuide hJ s h eta z m stored u =
      correctorGuideDerivative hJ s h eta z m stored u := by
  rw [← correctorGuide_ode hJ s h eta heta z m stored u]
  abel

/-- Closed integral equation of the unlagged guide on the local interval, in elapsed time.
No `eta ≠ 1` hypothesis appears: the unlagged guide reads the stored derivative at the
identity time change. -/
theorem correctorGuide_integralEquation (hh : 0 < h) (heta : 0 < eta) (z m : E)
    (stored : CorrectorStored J ι) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) h) :
    correctorGuide hJ s h eta z m stored (s + t) = z +
      ∫ v in (0 : ℝ)..t, ((1 + eta) • correctorGuidingMean hJ s h eta z m stored (s + v) -
        eta • correctorGuide hJ s h eta z m stored (s + v)) := by
  have key : (∫ v in (0 : ℝ)..t,
      ((1 + eta) • correctorGuidingMean hJ s h eta z m stored (s + v) -
        eta • correctorGuide hJ s h eta z m stored (s + v))) =
      ∫ v in (0 : ℝ)..t, correctorGuideDerivative hJ s h eta z m stored (s + v) :=
    intervalIntegral.integral_congr fun v _ =>
      correctorGuide_forcing_eq_derivative hJ s h eta heta z m stored (s + v)
  rw [key, intervalIntegral.integral_comp_add_left
    (f := correctorGuideDerivative hJ s h eta z m stored) s, add_zero]
  have hab : s ≤ s + t := by linarith [ht.1]
  have hcont : ContinuousOn (correctorGuide hJ s h eta z m stored) (Icc s (s + t)) :=
    (continuous_correctorGuide hJ s h eta z m stored).continuousOn
  have hderiv : ∀ x ∈ Ioo s (s + t), HasDerivWithinAt (correctorGuide hJ s h eta z m stored)
      (correctorGuideDerivative hJ s h eta z m stored x) (Ioi x) x := by
    intro x hx
    refine (hasDerivWithinAt_correctorGuide_right hJ s h eta hh z m stored
      ⟨hx.1.le, ?_⟩).mono Ioi_subset_Ici_self
    have := hx.2
    have := ht.2
    linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont hderiv
    (intervalIntegrable_correctorGuideDerivative hJ s h eta z m stored s (s + t)),
    correctorGuide_self hJ s h eta hh z m stored]
  abel

/-- The same integral equation written in physical time. -/
theorem correctorGuide_integralEquation_physical (hh : 0 < h) (heta : 0 < eta) (z m : E)
    (stored : CorrectorStored J ι) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    correctorGuide hJ s h eta z m stored u = z +
      ∫ v in (0 : ℝ)..(u - s), ((1 + eta) • correctorGuidingMean hJ s h eta z m stored (s + v) -
        eta • correctorGuide hJ s h eta z m stored (s + v)) := by
  have ht : u - s ∈ Icc (0 : ℝ) h := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have := correctorGuide_integralEquation hJ s h eta hh heta z m stored ht
  rwa [show s + (u - s) = u by ring] at this

/-! ## U4. A uniform bound on the guiding mean over the local interval -/

/-- Pointwise envelope bound of the unlagged guiding mean. -/
theorem norm_correctorGuidingMean_le (z m : E) (stored : CorrectorStored J ι) (u : ℝ) :
    ‖correctorGuidingMean hJ s h eta z m stored u‖ ≤
      |(1 + eta)⁻¹| * ((CorrectorV3.storedDerivativeEnvelope hJ s h m stored u +
        ‖(eta * Real.exp (-eta * (u - s))) • (z - m)‖) +
        ‖eta • correctorGuide hJ s h eta z m stored u‖) := by
  rw [correctorGuidingMean, correctorGuideDerivative, norm_smul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact (norm_sub_le _ _).trans (add_le_add
    (CorrectorV3.norm_correctorStoredDerivative_le_envelope hJ s h m stored u) le_rfl)

/-- For fixed data the unlagged guiding mean is bounded on the local interval `[s, s+h]`. -/
theorem exists_norm_correctorGuidingMean_le (z m : E) (stored : CorrectorStored J ι) :
    ∃ B, 0 ≤ B ∧ ∀ u ∈ Icc s (s + h), ‖correctorGuidingMean hJ s h eta z m stored u‖ ≤ B := by
  set g : ℝ → ℝ := fun u => |(1 + eta)⁻¹| *
    ((CorrectorV3.storedDerivativeEnvelope hJ s h m stored u +
      ‖(eta * Real.exp (-eta * (u - s))) • (z - m)‖) +
      ‖eta • correctorGuide hJ s h eta z m stored u‖) with hgdef
  have hgc : Continuous g := by
    refine continuous_const.mul (Continuous.add (Continuous.add ?_ ?_) ?_)
    · exact CorrectorV3.continuous_storedDerivativeEnvelope hJ s h m stored
    · have hs : Continuous fun u : ℝ => (eta * Real.exp (-eta * (u - s))) • (z - m) := by
        fun_prop
      exact hs.norm
    · exact ((continuous_correctorGuide hJ s h eta z m stored).const_smul eta).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := g) hgc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
  have hb : g u ≤ C := by
    have := hC u hu
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  exact ((norm_correctorGuidingMean_le hJ s h eta z m stored u).trans hb).trans (le_max_left _ _)

/-! ## U5. Euler closed forms and the bridge to the retarded guide -/

/-- Closed form of the unlagged guide on the coarse Euler tag. -/
theorem correctorGuide_euler_coarse (z m : E) (tau : ℝ) :
    correctorGuide hJ s h eta z m (.inr none) (s + tau) =
      Real.exp (-eta * tau) • (z - m) + Real.exp tau • m := by
  show correctorStoredEval hJ s h z m (.inr none) (s + tau) -
    (1 - Real.exp (-eta * (s + tau - s))) • (z - m) = _
  rw [show s + tau - s = tau by ring]
  show (directEulerCurve s z m (s + tau) + 0) - (1 - Real.exp (-eta * tau)) • (z - m) = _
  rw [directEulerCurve, show s + tau - s = tau by ring]
  module

/-- Closed form of the unlagged guide on the fine Euler tag. -/
theorem correctorGuide_euler_fine (z m : E) (tau : ℝ) :
    correctorGuide hJ s h eta z m (.inl none) (s + tau) =
      Real.exp (-eta * tau) • (z - m) + Real.exp tau • m := by
  show correctorStoredEval hJ s h z m (.inl none) (s + tau) -
    (1 - Real.exp (-eta * (s + tau - s))) • (z - m) = _
  rw [show s + tau - s = tau by ring]
  show (directEulerCurve s z m (s + tau) + 0) - (1 - Real.exp (-eta * tau)) • (z - m) = _
  rw [directEulerCurve, show s + tau - s = tau by ring]
  module

/-- Closed form of the unlagged guiding mean on the coarse Euler tag. -/
theorem correctorGuidingMean_euler_coarse (heta : 0 < eta) (z m : E) (tau : ℝ) :
    correctorGuidingMean hJ s h eta z m (.inr none) (s + tau) = Real.exp tau • m := by
  have hne : (1 : ℝ) + eta ≠ 0 := by positivity
  have hD : correctorGuideDerivative hJ s h eta z m (.inr none) (s + tau) =
      Real.exp tau • m - (eta * Real.exp (-eta * tau)) • (z - m) := by
    show (Real.exp (s + tau - s) • m + 0) - (eta * Real.exp (-eta * (s + tau - s))) • (z - m) = _
    rw [show s + tau - s = tau by ring, add_zero]
  have hinner : (Real.exp tau • m - (eta * Real.exp (-eta * tau)) • (z - m) +
      eta • (Real.exp (-eta * tau) • (z - m) + Real.exp tau • m)) =
      (1 + eta) • (Real.exp tau • m) := by module
  rw [correctorGuidingMean, hD, correctorGuide_euler_coarse hJ s h eta z m tau, hinner,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Closed form of the unlagged guiding mean on the fine Euler tag. -/
theorem correctorGuidingMean_euler_fine (heta : 0 < eta) (z m : E) (tau : ℝ) :
    correctorGuidingMean hJ s h eta z m (.inl none) (s + tau) = Real.exp tau • m := by
  have hne : (1 : ℝ) + eta ≠ 0 := by positivity
  have hD : correctorGuideDerivative hJ s h eta z m (.inl none) (s + tau) =
      Real.exp tau • m - (eta * Real.exp (-eta * tau)) • (z - m) := by
    show (Real.exp (s + tau - s) • m + 0) - (eta * Real.exp (-eta * (s + tau - s))) • (z - m) = _
    rw [show s + tau - s = tau by ring, add_zero]
  have hinner : (Real.exp tau • m - (eta * Real.exp (-eta * tau)) • (z - m) +
      eta • (Real.exp (-eta * tau) • (z - m) + Real.exp tau • m)) =
      (1 + eta) • (Real.exp tau • m) := by module
  rw [correctorGuidingMean, hD, correctorGuide_euler_fine hJ s h eta z m tau, hinner,
    smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Bridge: on the coarse Euler tag the unlagged guide equals the retarded guide. -/
theorem correctorGuide_eq_retardedGuide_euler_coarse (heta : 0 < eta) (z m : E) (tau : ℝ) :
    correctorGuide hJ s h eta z m (.inr none) (s + tau) =
      CorrectorV3.retardedGuide hJ s h eta z m (.inr none) tau := by
  rw [correctorGuide_euler_coarse hJ s h eta z m tau,
    CorrectorV3.retardedGuide_euler_coarse hJ s h eta heta z m tau]

/-- Bridge: on the fine Euler tag the unlagged guide equals the retarded guide. -/
theorem correctorGuide_eq_retardedGuide_euler_fine (heta : 0 < eta) (z m : E) (tau : ℝ) :
    correctorGuide hJ s h eta z m (.inl none) (s + tau) =
      CorrectorV3.retardedGuide hJ s h eta z m (.inl none) tau := by
  rw [correctorGuide_euler_fine hJ s h eta z m tau,
    CorrectorV3.retardedGuide_euler_fine hJ s h eta heta z m tau]

/-- Bridge: on the coarse Euler tag the unlagged guiding mean equals the retarded mean. -/
theorem correctorGuidingMean_eq_retardedMean_euler_coarse (heta : 0 < eta) (z m : E) (tau : ℝ) :
    correctorGuidingMean hJ s h eta z m (.inr none) (s + tau) =
      CorrectorV3.retardedMean hJ s h eta m (.inr none) tau := by
  rw [correctorGuidingMean_euler_coarse hJ s h eta heta z m tau,
    CorrectorV3.retardedMean_euler_coarse hJ s h eta m tau]

/-- Bridge: on the fine Euler tag the unlagged guiding mean equals the retarded mean. -/
theorem correctorGuidingMean_eq_retardedMean_euler_fine (heta : 0 < eta) (z m : E) (tau : ℝ) :
    correctorGuidingMean hJ s h eta z m (.inl none) (s + tau) =
      CorrectorV3.retardedMean hJ s h eta m (.inl none) tau := by
  rw [correctorGuidingMean_euler_fine hJ s h eta heta z m tau,
    CorrectorV3.retardedMean_euler_fine hJ s h eta m tau]

/-- On the coarse Euler tag the two guides are equal functions of elapsed time. -/
theorem correctorGuide_comp_eq_retardedGuide_euler_coarse (heta : 0 < eta) (z m : E) :
    (fun tau => correctorGuide hJ s h eta z m (.inr none) (s + tau)) =
      CorrectorV3.retardedGuide hJ s h eta z m (.inr none) :=
  funext fun tau => correctorGuide_eq_retardedGuide_euler_coarse hJ s h eta heta z m tau

/-- On the fine Euler tag the two guides are equal functions of elapsed time. -/
theorem correctorGuide_comp_eq_retardedGuide_euler_fine (heta : 0 < eta) (z m : E) :
    (fun tau => correctorGuide hJ s h eta z m (.inl none) (s + tau)) =
      CorrectorV3.retardedGuide hJ s h eta z m (.inl none) :=
  funext fun tau => correctorGuide_eq_retardedGuide_euler_fine hJ s h eta heta z m tau

/-- On the coarse Euler tag the two guiding means are equal functions of elapsed time. -/
theorem correctorGuidingMean_comp_eq_retardedMean_euler_coarse (heta : 0 < eta) (z m : E) :
    (fun tau => correctorGuidingMean hJ s h eta z m (.inr none) (s + tau)) =
      CorrectorV3.retardedMean hJ s h eta m (.inr none) :=
  funext fun tau => correctorGuidingMean_eq_retardedMean_euler_coarse hJ s h eta heta z m tau

/-- On the fine Euler tag the two guiding means are equal functions of elapsed time. -/
theorem correctorGuidingMean_comp_eq_retardedMean_euler_fine (heta : 0 < eta) (z m : E) :
    (fun tau => correctorGuidingMean hJ s h eta z m (.inl none) (s + tau)) =
      CorrectorV3.retardedMean hJ s h eta m (.inl none) :=
  funext fun tau => correctorGuidingMean_eq_retardedMean_euler_fine hJ s h eta heta z m tau

end SqrtDiffusion.Algorithm.Execution
