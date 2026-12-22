import SqrtDiffusion.Algorithm.IntervalACWeakUniqueness
import SqrtDiffusion.Algorithm.V3GeneralFilteredNoise

/-! The existing constructed physical states are genuine original-filtration
weak solutions of the original interval-AC reference equation. Only relative
Borel measurability and the original bounded perturbation are assumed. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution
variable {ι : Type*} [Fintype ι] {alpha h : ℝ}

/-- The existing positive-damping physical state as its actual continuous path. -/
def intervalACPhysStatePath_pos (halpha : 0<alpha) (hh : 0≤h) (eta : ℝ)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (omega : Unit × VectorPath 0 (correctorClock alpha h) ι) : VectorPath 0 h ι := by
  refine ⟨fun t => physState (η := eta) halpha hh (fun _ => intervalACExtension h gamma) omega t,?_⟩
  have hc : Continuous (fun t : Icc (0 : ℝ) h => physicalClockNode halpha hh (t : ℝ)) := by
    apply Continuous.subtype_mk
    exact (continuous_correctorClock alpha).comp
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_subtype_val))
  have hw : Continuous (fun t : Icc (0 : ℝ) h => Real.sqrt (2*eta) • omega.2 (physicalClockNode halpha hh (t : ℝ))) :=
    (omega.2.continuous.comp hc).const_smul (Real.sqrt (2*eta))
  exact ((continuous_intervalACExtension h hh gamma hAC).comp continuous_subtype_val).add
    ((by fun_prop : Continuous (fun t : Icc (0 : ℝ) h => Real.exp (-alpha*(t : ℝ)))).smul hw)

/-- The existing zero-damping physical state as its actual continuous path. -/
def intervalACPhysStatePath_zero (hh : 0≤h) (eta : ℝ)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (omega : Unit × VectorPath 0 h ι) : VectorPath 0 h ι := by
  refine ⟨fun t => physState0 (γ := fun _ => intervalACExtension h gamma) hh eta omega t,?_⟩
  have he : (fun t : Icc (0 : ℝ) h => physState0 (γ := fun _ => intervalACExtension h gamma) hh eta omega t) =
      (fun t : Icc (0 : ℝ) h => intervalACExtension h gamma t+Real.sqrt (2*eta) • omega.2 t) := by
    funext t
    simp only [physState0,projIcc_of_mem hh t.property]
  rw [he]
  exact ((continuous_intervalACExtension h hh gamma hAC).comp continuous_subtype_val).add
    (omega.2.continuous.const_smul (Real.sqrt (2*eta)))

/-- Actual positive physical paths are ambient measurable. -/
theorem measurable_intervalACPhysStatePath_pos (halpha : 0<alpha) (hh : 0≤h) (eta : ℝ)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h) :
    Measurable (intervalACPhysStatePath_pos halpha hh eta gamma hAC) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.add (((ContinuousMap.measurable_eval _).comp measurable_snd).const_smul
    (Real.sqrt (2*eta)) |>.const_smul (Real.exp (-alpha*(t : ℝ))))

/-- Actual zero-damping physical paths are ambient measurable. -/
theorem measurable_intervalACPhysStatePath_zero (hh : 0≤h) (eta : ℝ)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h) :
    Measurable (intervalACPhysStatePath_zero hh eta gamma hAC) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_const.add (((ContinuousMap.measurable_eval _).comp measurable_snd).const_smul
    (Real.sqrt (2*eta)))

/-- Physical state evaluations use only the original coordinate at the actual clock. -/
theorem stronglyAdapted_intervalACPhysStatePath_pos (halpha : 0<alpha) (hh : 0≤h) (eta : ℝ)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h) :
    StronglyAdapted
      (clockedFiltration halpha hh (brownianHistoryFiltration (H := Unit) (correctorClock_nonneg halpha hh)))
      (fun t omega => intervalACPhysStatePath_pos halpha hh eta gamma hAC omega t) := by
  intro t
  have hs := stronglyAdapted_brownianValue (H := Unit) (ι := ι) (correctorClock_nonneg halpha hh)
    (physicalClockCut halpha t)
  have hn : physicalClockNode halpha hh (t : ℝ)=physicalClockCut halpha t := by
    apply Subtype.ext
    simp only [physicalClockNode,projIcc_of_mem hh t.property]
  change StronglyMeasurable[ brownianHistoryFiltration (correctorClock_nonneg halpha hh)
    (physicalClockCut halpha t)] (fun omega => _)
  have hconst : StronglyMeasurable[brownianHistoryFiltration (correctorClock_nonneg halpha hh)
      (physicalClockCut halpha t)]
      (fun _ : Unit × VectorPath 0 (correctorClock alpha h) ι => intervalACExtension h gamma t) :=
    stronglyMeasurable_const
  change StronglyMeasurable[brownianHistoryFiltration (correctorClock_nonneg halpha hh)
    (physicalClockCut halpha t)] (fun omega => intervalACExtension h gamma t+
      Real.exp (-alpha*(t : ℝ)) • (Real.sqrt (2*eta) • omega.2 (physicalClockNode halpha hh t)))
  rw [hn]
  exact hconst.add ((hs.const_smul (Real.sqrt (2*eta))).const_smul (Real.exp (-alpha*(t : ℝ))))

/-- Zero damping keeps the original raw history. -/
theorem stronglyAdapted_intervalACPhysStatePath_zero (hh : 0≤h) (eta : ℝ)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h) :
    StronglyAdapted (brownianHistoryFiltration (H := Unit) hh)
      (fun t omega => intervalACPhysStatePath_zero hh eta gamma hAC omega t) := by
  intro t
  have hconst : StronglyMeasurable[brownianHistoryFiltration hh t]
      (fun _ : Unit × VectorPath 0 h ι => intervalACExtension h gamma t) := stronglyMeasurable_const
  change StronglyMeasurable[brownianHistoryFiltration hh t] (fun omega =>
    intervalACExtension h gamma t+Real.sqrt (2*eta) • omega.2 (projIcc 0 h hh t))
  rw [projIcc_of_mem hh t.property]
  exact hconst.add ((stronglyAdapted_brownianValue (H := Unit) (ι := ι) hh t).const_smul (Real.sqrt (2*eta)))

/-- Original source drift integrability follows along every continuous path
from the genuine derivative, continuous linear term and bounded Borel perturbation. -/
theorem intervalIntegrable_intervalACReferenceDrift (hh : 0≤h) (alpha beta : ℝ) (hbeta : 0≤beta)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta) (w : VectorPath 0 h ι) :
    IntervalIntegrable (fun u => intervalACReferenceDrift h alpha gamma f u (forcingExtension hh w u)) volume 0 h := by
  have hflb : IsLocallyBoundedDrift h f := by
    intro p
    exact ⟨univ,isOpen_univ,mem_univ _,beta,hbeta,fun q _ => hfb q.1 q.2⟩
  have hiF := hflb.with_intervalDriftExtension.intervalIntegrable_along_path hh
    (measurable_intervalDriftExtension f hfm) w
  have hiL := (((forcingExtension hh w).continuous.sub
    (continuous_intervalACExtension h hh gamma hAC)).const_smul alpha).intervalIntegrable (μ := volume) 0 h
  apply (((integrable_intervalACDerivative h hh gamma hAC).intervalIntegrable.sub hiL).add hiF).congr
  intro u hu
  rw [uIoc_of_le hh] at hu
  have huI : u∈Icc (0 : ℝ) h := ⟨hu.1.le,hu.2⟩
  change intervalACDerivative h gamma u-alpha • (forcingExtension hh w u-intervalACExtension h gamma u)+
    intervalDriftExtension (h := h) f u (forcingExtension hh w u)=_
  rw [intervalDriftExtension_of_mem f ⟨u,huI⟩,intervalACExtension_eqOn h hh gamma hAC huI]
  rfl

/-- The existing pos physical target solves the ORIGINAL source reference
 equation in its actual original filtration; every stochastic field is derived. -/
theorem isWeakAdditiveSolution_intervalACPhysState_pos (halpha : 0<alpha) (hh : 0≤h)
    (eta beta : ℝ) (heta : 0<eta) (hbeta : 0≤beta)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta) :
    let G : Unit → ℝ → EuclideanSpace ℝ ι := fun _ => intervalACExtension h gamma
    let fExt : Unit → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ => intervalDriftExtension (h := h) f
    let hGm : Measurable (fun p : Unit × ℝ => G p.1 p.2) :=
      (continuous_intervalACExtension h hh gamma hAC).measurable.comp measurable_snd
    let hfExtm : Measurable (fun p : (Unit × ℝ) × EuclideanSpace ℝ ι => fExt p.1.1 p.1.2 p.2) :=
      (measurable_intervalDriftExtension f hfm).comp (measurable_fst.snd.prodMk measurable_snd)
    let hfbExt : ∀ l u y,u∈Icc (0 : ℝ) h → ‖fExt l u y‖≤beta := by
      intro l u y hu
      change ‖intervalDriftExtension (h := h) f u y‖≤beta
      rw [intervalDriftExtension_of_mem f ⟨u,hu⟩]
      exact hfb ⟨u,hu⟩ y
    IsWeakAdditiveSolution hh eta (gamma 0) (intervalACReferenceDrift h alpha gamma f)
      (clockedFiltration halpha hh (brownianHistoryFiltration (H := Unit) (correctorClock_nonneg halpha hh)))
      (redTilt halpha hbeta hh hGm hfExtm hfbExt eta (Measure.dirac ()))
      (physNoise halpha hbeta hh hGm hfExtm hfbExt eta) (intervalACPhysStatePath_pos halpha hh eta gamma hAC) := by
  intro G fExt hGm hfExtm hfbExt
  refine ⟨isFilteredBrownianPath_physNoise halpha hbeta hh hGm hfExtm hfbExt eta (Measure.dirac ()),
    measurable_intervalACPhysStatePath_pos halpha hh eta gamma hAC,
    stronglyAdapted_intervalACPhysStatePath_pos halpha hh eta gamma hAC,?_,?_⟩
  · exact Filter.Eventually.of_forall fun omega =>
      intervalIntegrable_intervalACReferenceDrift hh alpha beta hbeta gamma hAC f hfm hfb _
  · apply Filter.Eventually.of_forall
    intro omega t
    have hD : ∀ l : Unit, LocallyIntegrable (intervalACDerivative h gamma) volume :=
      fun _ => locallyIntegrable_intervalACDerivative h hh gamma hAC
    have hGint : ∀ (l : Unit) u,G l u=G l 0+∫ v in (0 : ℝ)..u,intervalACDerivative h gamma v := by
      intro l u
      simp only [G,intervalACExtension_zero]
      rfl
    have he := physState_integralEquation halpha hbeta hh hGm hfExtm hfbExt eta heta hD hGint omega t
    have hI : (∫ u in (0 : ℝ)..(t : ℝ),intervalACReferenceDrift h alpha gamma f u
        (forcingExtension hh ((intervalACPhysStatePath_pos halpha hh eta gamma hAC) omega) u)) =
        ∫ u in (0 : ℝ)..(t : ℝ),physDrift alpha G (fun _ => intervalACDerivative h gamma) fExt
          omega.1 u (physState (η := eta) halpha hh G omega u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.property.1] at hu
      have huI : u∈Icc (0 : ℝ) h := ⟨hu.1,hu.2.trans t.property.2⟩
      dsimp only
      rw [forcingExtension_of_mem hh _ huI]
      change intervalACDerivative h gamma u-alpha • (_-gamma u)+f u _ =
        intervalACDerivative h gamma u-alpha • (_-intervalACExtension h gamma u)+
          intervalDriftExtension (h := h) f u _
      rw [intervalDriftExtension_of_mem f ⟨u,huI⟩,
        intervalACExtension_eqOn h hh gamma hAC huI]
      rfl
    rw [hI]
    change physState (η := eta) halpha hh G omega t=_
    simpa only [G,intervalACExtension_zero] using he

/-- The existing zero physical target solves the ORIGINAL source reference
 equation in its actual original filtration; every stochastic field is derived. -/
theorem isWeakAdditiveSolution_intervalACPhysState_zero (hh : 0≤h)
    (eta beta : ℝ) (heta : 0<eta) (hbeta : 0≤beta)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta) :
    let G : Unit → ℝ → EuclideanSpace ℝ ι := fun _ => intervalACExtension h gamma
    let fExt : Unit → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun _ => intervalDriftExtension (h := h) f
    let hGm : Measurable (fun p : Unit × ℝ => G p.1 p.2) :=
      (continuous_intervalACExtension h hh gamma hAC).measurable.comp measurable_snd
    let hfExtm : Measurable (fun p : (Unit × ℝ) × EuclideanSpace ℝ ι => fExt p.1.1 p.1.2 p.2) :=
      (measurable_intervalDriftExtension f hfm).comp (measurable_fst.snd.prodMk measurable_snd)
    let hfbExt : ∀ l u y,u∈Icc (0 : ℝ) h → ‖fExt l u y‖≤beta := by
      intro l u y hu
      change ‖intervalDriftExtension (h := h) f u y‖≤beta
      rw [intervalDriftExtension_of_mem f ⟨u,hu⟩]
      exact hfb ⟨u,hu⟩ y
    IsWeakAdditiveSolution hh eta (gamma 0) (intervalACReferenceDrift h 0 gamma f)
      (brownianHistoryFiltration (H := Unit) hh)
      (redTilt0 hbeta hh hGm hfExtm hfbExt eta (Measure.dirac ()))
      (redNoise0 hbeta hh hGm hfExtm hfbExt eta) (intervalACPhysStatePath_zero hh eta gamma hAC) := by
  intro G fExt hGm hfExtm hfbExt
  refine ⟨isFilteredBrownianPath_redNoise0 hbeta hh hGm hfExtm hfbExt eta (Measure.dirac ()),
    measurable_intervalACPhysStatePath_zero hh eta gamma hAC,
    stronglyAdapted_intervalACPhysStatePath_zero hh eta gamma hAC,?_,?_⟩
  · exact Filter.Eventually.of_forall fun omega =>
      intervalIntegrable_intervalACReferenceDrift hh 0 beta hbeta gamma hAC f hfm hfb _
  · apply Filter.Eventually.of_forall
    intro omega t
    have hD : ∀ l : Unit, LocallyIntegrable (intervalACDerivative h gamma) volume :=
      fun _ => locallyIntegrable_intervalACDerivative h hh gamma hAC
    have hGint : ∀ (l : Unit) u,G l u=G l 0+∫ v in (0 : ℝ)..u,intervalACDerivative h gamma v := by
      intro l u
      simp only [G,intervalACExtension_zero]
      rfl
    have he := physState0_integralEquation hbeta hh hGm hfExtm hfbExt eta heta hD hGint omega t
    have hI : (∫ u in (0 : ℝ)..(t : ℝ),intervalACReferenceDrift h 0 gamma f u
        (forcingExtension hh ((intervalACPhysStatePath_zero hh eta gamma hAC) omega) u)) =
        ∫ u in (0 : ℝ)..(t : ℝ),physDrift 0 G (fun _ => intervalACDerivative h gamma) fExt
          omega.1 u (physState0 (γ := G) hh eta omega u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le t.property.1] at hu
      have huI : u∈Icc (0 : ℝ) h := ⟨hu.1,hu.2.trans t.property.2⟩
      dsimp only
      rw [forcingExtension_of_mem hh _ huI]
      change intervalACDerivative h gamma u-0 • (_-gamma u)+f u _ =
        intervalACDerivative h gamma u-0 • (_-intervalACExtension h gamma u)+
          intervalDriftExtension (h := h) f u _
      rw [intervalDriftExtension_of_mem f ⟨u,huI⟩,
        intervalACExtension_eqOn h hh gamma hAC huI]
      rfl
    rw [hI]
    change physState0 (γ := G) hh eta omega t=_
    simpa only [G,intervalACExtension_zero] using he

end SqrtDiffusion.Algorithm.V3General
