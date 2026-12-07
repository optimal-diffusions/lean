import SqrtDiffusion.Algorithm.Execution.CorrectorPanels

/-! # Concrete fine/coarse stored predictors and selected derivatives

The only data are tags and finite vectors. The total coarse derivative uses the
Euler derivative outside all panels, the right panel at startup/interior joins,
and the last panel's left derivative at the final endpoint.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

abbrev CorrectorStored (J : ℕ) (ι : Type u) := FineStored J ι ⊕ CoarseStored J ι

def fineStoredDerivative (m : E) (stored : FineStored J ι) (u : ℝ) : E :=
  Real.exp (u - s) • m + match stored with
    | none => 0
    | some values => lobattoInterpolate hJ s (s + h) values u

def coarseSelectedCorrection (values : CoarseArray J ι) (u : ℝ) : E :=
  if u = s + h then
    lobattoInterpolate hJ (directCoarseEndpoint J s h (⟨J - 1, by omega⟩ : Fin J).castSucc)
      (directCoarseEndpoint J s h (⟨J - 1, by omega⟩ : Fin J).succ) (values ⟨J - 1, by omega⟩) u
  else correctorPanelSum hJ s (h := h) values u

def coarseStoredDerivative (m : E) (stored : CoarseStored J ι) (u : ℝ) : E :=
  Real.exp (u - s) • m + match stored with
    | none => 0
    | some values => coarseSelectedCorrection hJ s h values u

def correctorStoredEval (z m : E) (stored : CorrectorStored J ι) (u : ℝ) : E :=
  stored.elim (fun v => fineStoredEval hJ s h z m v u) (fun v => coarseStoredEval hJ s h z m v u)

def correctorStoredDerivative (m : E) (stored : CorrectorStored J ι) (u : ℝ) : E :=
  stored.elim (fun v => fineStoredDerivative hJ s h m v u) (fun v => coarseStoredDerivative hJ s h m v u)

theorem continuous_correctorStoredEval (z m : E) (stored : CorrectorStored J ι) :
    Continuous (correctorStoredEval hJ s h z m stored) := by
  rcases stored with v | v <;> cases v with
  | none =>
    change Continuous (fun u => directEulerCurve s z m u + 0)
    simpa only [add_zero] using continuous_directEulerCurve s z m
  | some values =>
    first
    | exact (continuous_directEulerCurve s z m).add (continuous_directFineNodalIntegral hJ s h values)
    | exact (continuous_directEulerCurve s z m).add (continuous_directCoarseNodalIntegral hJ s h values)

theorem hasDerivAt_fineStoredEval (z m : E) (stored : FineStored J ι) (u : ℝ) :
    HasDerivAt (fineStoredEval hJ s h z m stored) (fineStoredDerivative hJ s h m stored u) u := by
  cases stored with
  | none =>
    change HasDerivAt (fun t => directEulerCurve s z m t + 0) (Real.exp (u - s) • m + 0) u
    simpa only [add_zero] using hasDerivAt_directEulerCurve s z m u
  | some values =>
    exact (hasDerivAt_directEulerCurve s z m u).add
      (hasDerivAt_directFineNodalIntegral hJ s h values u)

variable {h} (hh : 0 < h)
include hh

theorem correctorStoredEval_self (z m : E) (stored : CorrectorStored J ι) :
    correctorStoredEval hJ s h z m stored s = z := by
  rcases stored with v | v
  · exact fineStoredEval_self hJ s h z m v
  · change coarseStoredEval hJ s h z m v s = z
    rw [coarseStoredEval_startup hJ s hh z m v (by linarith [directCoarseStartup_pos J hh]),
      directEulerCurve_self]

theorem coarseStoredDerivative_active (m : E) (values : CoarseArray J ι) {i : Fin J} {u : ℝ}
    (hi : correctorPanelActive J s h i u) :
    coarseStoredDerivative hJ s h m (some values) u = coarseStoredPanelDerivative hJ s (h := h) m values i u := by
  simp only [coarseStoredDerivative, coarseSelectedCorrection,
    ite_eq_right (correctorPanelActive_ne_final s hh hi), correctorPanelSum_eq hJ s hh values hi,
    coarseStoredPanelDerivative]

omit hh in
theorem coarseStoredDerivative_final (m : E) (values : CoarseArray J ι) :
    coarseStoredDerivative hJ s h m (some values) (s + h) =
      coarseStoredPanelDerivative hJ s (h := h) m values ⟨J - 1, by omega⟩ (s + h) := by
  simp [coarseStoredDerivative, coarseSelectedCorrection, coarseStoredPanelDerivative]

theorem coarseStoredDerivative_before_startup (m : E) (values : CoarseArray J ι) {u : ℝ}
    (hu : u < s + directCoarseStartup J h) :
    coarseStoredDerivative hJ s h m (some values) u = Real.exp (u - s) • m := by
  have hf : u ≠ s + h := by
    have hle : directCoarseStartup J h ≤ h := by linarith [directCoarseStartup_le_half hJ hh]
    linarith
  simp only [coarseStoredDerivative, coarseSelectedCorrection, ite_eq_right hf,
    correctorPanelSum_before_startup hJ s hh values hu, add_zero]

theorem hasDerivAt_coarseStoredEval_panel (z m : E) (values : CoarseArray J ι) (i : Fin J) {u : ℝ}
    (hu : u ∈ directCoarsePanelInterior J s h i) :
    HasDerivAt (coarseStoredEval hJ s h z m (some values))
      (coarseStoredDerivative hJ s h m (some values) u) u := by
  rw [coarseStoredDerivative_active hJ s hh m values ⟨hu.1.le, hu.2⟩]
  exact coarseStored_hasDerivAt_panel hJ s hh z m values i hu

/-! ## The selected derivative at the starting time

The Gaussian-reference anchor of the unlagged guide is controlled by the deviation of the
selected derivative from an Euler reference derivative only when the stored correction vanishes
at the starting time, so that the selected derivative there is the cached estimate itself.  This
is automatic for both Euler tags and for the coarse tag (the startup length is positive), and for
the fine tag it is exactly the vanishing of the zeroth nodal value, which `fillFineNodes`
guarantees for every array the algorithm builds. -/

omit hh in
@[simp] theorem fineStoredDerivative_self_none (m : E) :
    fineStoredDerivative hJ s h m (none : FineStored J ι) s = m := by
  simp [fineStoredDerivative]

theorem fineStoredDerivative_self_some (m : E) (values : Fin J → E) :
    fineStoredDerivative hJ s h m (some values) s = m + values ⟨0, by omega⟩ := by
  have hnode : lobattoInterpolate hJ s (s + h) values s = values ⟨0, by omega⟩ := by
    have := lobattoInterpolate_at_node hJ (a := s) (b := s + h) (by linarith) values ⟨0, by omega⟩
    rwa [lobattoNode_first] at this
  simp [fineStoredDerivative, hnode]

theorem coarseStoredDerivative_self (m : E) (stored : CoarseStored J ι) :
    coarseStoredDerivative hJ s h m stored s = m := by
  cases stored with
  | none => simp [coarseStoredDerivative]
  | some values =>
    rw [coarseStoredDerivative_before_startup hJ s hh m values
      (by linarith [directCoarseStartup_pos J hh])]
    simp

/-- The stored correction vanishes at the starting time, for every tag except a fine array
whose zeroth nodal value is nonzero. -/
theorem correctorStoredDerivative_self_of_fineZero (m : E) (stored : CorrectorStored J ι)
    (hfine : ∀ values : Fin J → E, stored = Sum.inl (some values) →
      values ⟨0, by omega⟩ = 0) :
    correctorStoredDerivative hJ s h m stored s = m := by
  cases stored with
  | inl v =>
    cases v with
    | none => exact fineStoredDerivative_self_none hJ s (h := h) m
    | some values =>
      rw [show correctorStoredDerivative hJ s h m (Sum.inl (some values)) s =
        fineStoredDerivative hJ s h m (some values) s from rfl,
        fineStoredDerivative_self_some hJ s hh m values, hfine values rfl, add_zero]
  | inr v => exact coarseStoredDerivative_self hJ s hh m v

/-- Every fine array produced by `fillFineNodes` has a vanishing zeroth nodal value, so the
structural side condition holds for it. -/
theorem correctorStoredDerivative_self_fillFineNodes (m : E) (v : Fin (J - 1) → E) :
    correctorStoredDerivative hJ s h m (Sum.inl (some (fillFineNodes v))) s = m :=
  correctorStoredDerivative_self_of_fineZero hJ s hh m _ (by
    rintro values h0
    cases h0
    exact fillFineNodes_zero hJ v)

end SqrtDiffusion.Algorithm.Execution
