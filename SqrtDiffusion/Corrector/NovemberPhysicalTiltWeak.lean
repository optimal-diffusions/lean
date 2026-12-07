import SqrtDiffusion.Algorithm.V3GeneralPhysical
import SqrtDiffusion.Diffusion.FilteredBrownianClock
import SqrtDiffusion.Diffusion.WeakAdditiveSolution

/-! The positive-damping target of the generic bounded-drift simulator is
an actual weak additive solution in the original Brownian filtration sampled
at the clock. Matching the marginal law of the driver alone would not suffice. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.V3General
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Physical path carried by a real clock-reduced Brownian sample. -/
def physicalTiltStatePath {α η h : ℝ} (hα : 0 < α) (hh : 0 ≤ h)
    (γ : ℝ → E) (hγ : Continuous γ) (ω : Unit × VectorPath 0 (correctorClock α h) ι) :
    VectorPath 0 h ι := by
  refine ⟨fun t => physState (η := η) hα hh (fun _ : Unit => γ) ω t,?_⟩
  have hn : Continuous (physicalClockNode (eta := α) (h := h) hα hh) :=
    ((continuous_correctorClock α).comp (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
  have hw : Continuous (fun t : Icc 0 h => Real.sqrt (2*η) • ω.2 (physicalClockNode hα hh t)) :=
    (ω.2.continuous.comp (hn.comp continuous_subtype_val)).const_smul (Real.sqrt (2*η))
  exact (hγ.comp continuous_subtype_val).add
    ((Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul hw)

set_option maxHeartbeats 1600000 in
/-- No weak solution or post-tilt future-independence hypothesis is supplied:
the centered driver comes from the filtered compensated Brownian path, the
state is adapted to that same original filtration, and the deterministic
physical integral identity proves the weak SDE equation. -/
theorem physicalTiltStatePath_weak {α η h R : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hh : 0 ≤ h) (hR : 0 ≤ R) (γ γ' : ℝ → E) (hγ : Continuous γ)
    (hLi : LocallyIntegrable γ' volume) (hPrim : ∀ t,γ t = γ 0 + ∫ u in 0..t,γ' u)
    (f : ℝ → E → E) (hf : Measurable (Function.uncurry f))
    (hBound : ∀ u y, ‖f u y‖ ≤ R) :
    let gamma := fun (_ : Unit) => γ
    let field := fun (_ : Unit) => f
    let hgm : Measurable (fun p : Unit × ℝ => gamma p.1 p.2) := hγ.measurable.comp measurable_snd
    let hfm : Measurable (fun q : (Unit × ℝ) × E => field q.1.1 q.1.2 q.2) :=
      hf.comp (measurable_fst.snd.prodMk measurable_snd)
    let hfb : ∀ l u y, u ∈ Icc 0 h → ‖field l u y‖ ≤ R := fun _ u y _ => hBound u y
    let F := clockedFiltration hα hh (brownianHistoryFiltration (H := Unit) (ι := ι)
      (correctorClock_nonneg hα hh))
    let T := redTilt hα hR hh hgm hfm hfb η (Measure.dirac ())
    let B := physNoise hα hR hh hgm hfm hfb η
    IsWeakAdditiveSolution hh η (γ 0) (fun u y => γ' u - α • (y-γ u) + f u y)
      F T B (physicalTiltStatePath (η := η) hα hh γ hγ) := by
  intro gamma field hgm hfm hfb F T B
  let Z := physicalTiltStatePath (η := η) hα hh γ hγ
  have hRed : IsFilteredBrownianPath (correctorClock_nonneg hα hh)
      (brownianHistoryFiltration (correctorClock_nonneg hα hh)) T
      (redNoise hα hR hh hgm hfm hfb η) :=
    isFilteredBrownianPath_compensated _ (Measure.dirac ()) _ _ _ _ 1
  have hphys : IsFilteredBrownianPath hh F T B := hRed.dampedClockPathTransform hα hh
  have had (t : Icc 0 h) : Measurable[F t] (fun ω => Z ω t) := by
    have hn : physicalClockNode hα hh t = physicalClockCut hα t := by
      apply Subtype.ext
      simp [physicalClockNode,projIcc_of_mem hh t.property]
    have he := measurable_brownianValue_at (H := Unit) (ι := ι) (correctorClock_nonneg hα hh)
      (le_refl (physicalClockCut hα t))
    change Measurable[F t] (fun ω => γ t + Real.exp (-α*(t:ℝ)) • (Real.sqrt (2*η) • ω.2 (physicalClockNode hα hh t)))
    rw [hn]
    have hev : Measurable[F t] (fun ω : Unit × VectorPath 0 (correctorClock α h) ι =>
      ω.2 (physicalClockCut hα t)) := he
    exact (measurable_const (a := γ t)).add ((measurable_const (a := Real.exp (-α*(t:ℝ)))).smul ((measurable_const (a := Real.sqrt (2*η))).smul hev))
  refine ⟨hphys,ContinuousMap.measurable_iff_eval.mpr (fun t => (had t).mono (F.le t) le_rfl),
    fun t => (had t).stronglyMeasurable,?_,?_⟩
  · apply Filter.Eventually.of_forall
    intro ω
    let V := forcingExtension hh (Z ω)
    have hv : Continuous (fun u => V u-γ u) := V.continuous.sub hγ
    have hforce : IntervalIntegrable (fun u => f u (V u)) volume 0 h := by
      apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hh).mpr
      apply Integrable.of_bound (hf.comp (measurable_id.prodMk V.continuous.measurable)).aestronglyMeasurable R
      exact .of_forall (fun u => hBound u (V u))
    exact (((intervalIntegrable_iff').mpr (hLi.integrableOn_isCompact isCompact_uIcc)).sub ((hv.const_smul α).intervalIntegrable _ _)).add hforce
  · apply Filter.Eventually.of_forall
    intro ω t
    have he := physState_integralEquation hα hR hh hgm hfm hfb η hη
      (γ' := fun _ : Unit => γ') (fun _ => hLi) (fun _ u => hPrim u) ω t
    refine he.trans ?_
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    have hu' : u ∈ Icc 0 h := ⟨hu.1,hu.2.trans t.property.2⟩
    have hv : forcingExtension hh (Z ω) u = physState (η := η) hα hh gamma ω u :=
      forcingExtension_of_mem hh (Z ω) hu'
    change γ' u - α • (physState (η := η) hα hh gamma ω u - γ u) +
      f u (physState (η := η) hα hh gamma ω u) = γ' u - α • (forcingExtension hh (Z ω) u-γ u) +
      f u (forcingExtension hh (Z ω) u)
    rw [hv]

end SqrtDiffusion.Corrector.November
