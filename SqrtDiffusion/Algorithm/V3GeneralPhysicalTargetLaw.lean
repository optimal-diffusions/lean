import SqrtDiffusion.Simulation.PhysicalBlock.PhysicalGrid

/-! Endpoint-law transport to the existing positive- and zero-damping targets.
Reconstructed after the 2026-10-18 executor reset; pending a fresh strict build.
This identifies the constructed target measures, not external SDE uniqueness. -/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation
open SqrtDiffusion.Simulation.OneCoin (E)

variable {d : ℕ} {H : Type*} [MeasurableSpace H]

/-- The terminal physical marginal is the existing positive-damping target. -/
theorem physicalTarget_endpoint_eq_redTilt_pos
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (halpha : 0 ≤ alpha) (hapos : 0 < alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
      (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
        (fun v => PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h) =
      (redTilt hapos hbeta hh hg hfm hfb eta mu).map (fun v => physState (η := eta) hapos hh gamma v h) := by
  let F : {B : ℝ // bdClock alpha h ≤ B} → Measure (E d) := fun B =>
    (genTilt eta B.val beta (reducedDrift alpha h gamma f)
      ((bdClock_nonneg halpha hh).trans B.property) hbeta
      (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
        (fun v => PhysicalBlock.bdPhysState halpha hh B.property gamma eta v h)
  have hc := bdClock_pos_damping hapos h
  calc
    _ = F ⟨bdClock alpha h, le_rfl⟩ := rfl
    _ = F ⟨correctorClock alpha h, hc.le⟩ := congrArg F (Subtype.ext hc)
    _ = _ := by
      change (redTilt hapos hbeta hh hg hfm hfb eta mu).map
        (fun v => PhysicalBlock.bdPhysState halpha hh hc.le gamma eta v h) = _
      congr 1
      funext v
      exact PhysicalBlock.bdPhysState_eq_physState hapos hh gamma eta v h

/-- The terminal physical marginal is the existing zero-damping target. -/
theorem physicalTarget_endpoint_eq_redTilt_zero
    (eta h beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (genTilt eta (bdClock 0 h) beta (reducedDrift 0 h gamma f)
      (bdClock_nonneg (le_refl (0 : ℝ)) hh) hbeta (measurable_reducedDrift 0 h gamma f hg hfm)
      (norm_reducedDrift_le (le_refl (0 : ℝ)) hbeta gamma f hfb) mu).map
        (fun v => PhysicalBlock.bdPhysState (le_refl (0 : ℝ)) hh le_rfl gamma eta v h) =
      (redTilt0 hbeta hh hg hfm hfb eta mu).map (fun v => physState0 (γ := gamma) hh eta v h) := by
  let F : {B : ℝ // bdClock 0 h ≤ B} → Measure (E d) := fun B =>
    (genTilt eta B.val beta (reducedDrift 0 h gamma f)
      ((bdClock_nonneg (le_refl (0 : ℝ)) hh).trans B.property) hbeta
      (measurable_reducedDrift 0 h gamma f hg hfm)
      (norm_reducedDrift_le (le_refl (0 : ℝ)) hbeta gamma f hfb) mu).map
        (fun v => PhysicalBlock.bdPhysState (le_refl (0 : ℝ)) hh B.property gamma eta v h)
  have hc := bdClock_zero_damping h
  calc
    _ = F ⟨bdClock 0 h, le_rfl⟩ := rfl
    _ = F ⟨h, hc.le⟩ := congrArg F (Subtype.ext hc)
    _ = _ := by
      change (redTilt0 hbeta hh hg hfm hfb eta mu).map
        (fun v => PhysicalBlock.bdPhysState (le_refl (0 : ℝ)) hh hc.le gamma eta v h) = _
      congr 1
      funext v
      exact PhysicalBlock.bdPhysState_eq_physState0 hh gamma eta v h

/-- The terminal physical marginal is the existing positive-damping target with its label. -/
theorem physicalTarget_labeled_endpoint_eq_redTilt_pos
    (eta alpha h beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (halpha : 0 ≤ alpha) (hapos : 0 < alpha) (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (genTilt eta (bdClock alpha h) beta (reducedDrift alpha h gamma f)
      (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
        (fun v => (v.1, PhysicalBlock.bdPhysState halpha hh le_rfl gamma eta v h)) =
      (redTilt hapos hbeta hh hg hfm hfb eta mu).map (fun v => (v.1, physState (η := eta) hapos hh gamma v h)) := by
  let F : {B : ℝ // bdClock alpha h ≤ B} → Measure (H × E d) := fun B =>
    (genTilt eta B.val beta (reducedDrift alpha h gamma f)
      ((bdClock_nonneg halpha hh).trans B.property) hbeta
      (measurable_reducedDrift alpha h gamma f hg hfm)
      (norm_reducedDrift_le halpha hbeta gamma f hfb) mu).map
        (fun v => (v.1, PhysicalBlock.bdPhysState halpha hh B.property gamma eta v h))
  have hc := bdClock_pos_damping hapos h
  calc
    _ = F ⟨bdClock alpha h, le_rfl⟩ := rfl
    _ = F ⟨correctorClock alpha h, hc.le⟩ := congrArg F (Subtype.ext hc)
    _ = _ := by
      change (redTilt hapos hbeta hh hg hfm hfb eta mu).map
        (fun v => (v.1, PhysicalBlock.bdPhysState halpha hh hc.le gamma eta v h)) = _
      congr 1
      funext v
      exact congrArg (Prod.mk v.1) (PhysicalBlock.bdPhysState_eq_physState hapos hh gamma eta v h)

/-- The terminal physical marginal is the existing zero-damping target with its label. -/
theorem physicalTarget_labeled_endpoint_eq_redTilt_zero
    (eta h beta : ℝ) (gamma : H → ℝ → E d) (f : H → ℝ → E d → E d)
    (hh : 0 ≤ h) (hbeta : 0 ≤ beta)
    (hg : Measurable (fun p : H × ℝ => gamma p.1 p.2))
    (hfm : Measurable (fun q : (H × ℝ) × E d => f q.1.1 q.1.2 q.2))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖f l u x‖ ≤ beta)
    (mu : Measure H) [IsProbabilityMeasure mu] :
    (genTilt eta (bdClock 0 h) beta (reducedDrift 0 h gamma f)
      (bdClock_nonneg (le_refl (0 : ℝ)) hh) hbeta (measurable_reducedDrift 0 h gamma f hg hfm)
      (norm_reducedDrift_le (le_refl (0 : ℝ)) hbeta gamma f hfb) mu).map
        (fun v => (v.1, PhysicalBlock.bdPhysState (le_refl (0 : ℝ)) hh le_rfl gamma eta v h)) =
      (redTilt0 hbeta hh hg hfm hfb eta mu).map (fun v => (v.1, physState0 (γ := gamma) hh eta v h)) := by
  let F : {B : ℝ // bdClock 0 h ≤ B} → Measure (H × E d) := fun B =>
    (genTilt eta B.val beta (reducedDrift 0 h gamma f)
      ((bdClock_nonneg (le_refl (0 : ℝ)) hh).trans B.property) hbeta
      (measurable_reducedDrift 0 h gamma f hg hfm)
      (norm_reducedDrift_le (le_refl (0 : ℝ)) hbeta gamma f hfb) mu).map
        (fun v => (v.1, PhysicalBlock.bdPhysState (le_refl (0 : ℝ)) hh B.property gamma eta v h))
  have hc := bdClock_zero_damping h
  calc
    _ = F ⟨bdClock 0 h, le_rfl⟩ := rfl
    _ = F ⟨h, hc.le⟩ := congrArg F (Subtype.ext hc)
    _ = _ := by
      change (redTilt0 hbeta hh hg hfm hfb eta mu).map
        (fun v => (v.1, PhysicalBlock.bdPhysState (le_refl (0 : ℝ)) hh hc.le gamma eta v h)) = _
      congr 1
      funext v
      exact congrArg (Prod.mk v.1) (PhysicalBlock.bdPhysState_eq_physState0 hh gamma eta v h)

end SqrtDiffusion.Algorithm.V3General
