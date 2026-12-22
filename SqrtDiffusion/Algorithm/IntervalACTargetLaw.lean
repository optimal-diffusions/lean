import SqrtDiffusion.Algorithm.IntervalACConstructedWeak
import SqrtDiffusion.Algorithm.V3GeneralPhysicalNonnegative

/-! Actual original interval-AC weak laws agree with the existing constructed
physical targets. The equality is derived from actual arbitrary-space weak
uniqueness, including the initial Dirac law on a singleton horizon. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.V3General
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Simulation
variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {alpha h : ℝ}

/-- The entire original physical path law is the actual constructed pos law. -/
theorem law_eq_intervalACPhysState_pos (halpha : 0<alpha) (hh : 0≤h)
    (eta beta : ℝ) (heta : 0<eta) (hbeta : 0≤beta)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta)
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}
    (hsol : SqrtDiffusion.Diffusion.IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h alpha gamma f) F Q B X) :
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
    Q.map X=(redTilt halpha hbeta hh hGm hfExtm hfbExt eta (Measure.dirac ())).map (intervalACPhysStatePath_pos halpha hh eta gamma hAC) := by
  intro G fExt hGm hfExtm hfbExt
  exact uniqueness_in_law_intervalACGuide hh eta alpha beta heta halpha.le hbeta gamma hAC f hfm hfb hsol
    (isWeakAdditiveSolution_intervalACPhysState_pos halpha hh eta beta heta hbeta gamma hAC f hfm hfb)

/-- The entire original physical path law is the actual constructed zero law. -/
theorem law_eq_intervalACPhysState_zero (hh : 0≤h)
    (eta beta : ℝ) (heta : 0<eta) (hbeta : 0≤beta)
    (gamma : ℝ → EuclideanSpace ℝ ι) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ ι => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta)
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h ι}
    (hsol : SqrtDiffusion.Diffusion.IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h 0 gamma f) F Q B X) :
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
    Q.map X=(redTilt0 hbeta hh hGm hfExtm hfbExt eta (Measure.dirac ())).map (intervalACPhysStatePath_zero hh eta gamma hAC) := by
  intro G fExt hGm hfExtm hfbExt
  exact uniqueness_in_law_intervalACGuide hh eta 0 beta heta (le_refl 0) hbeta gamma hAC f hfm hfb hsol
    (isWeakAdditiveSolution_intervalACPhysState_zero hh eta beta heta hbeta gamma hAC f hfm hfb)

/-- The actual original weak endpoint is the existing physical-window target.
The singleton case is derived from the original initial condition and actual
zero-time target law, without a positive-clock construction. -/
theorem endpointLaw_eq_intervalACTarget {d : ℕ}
    (halpha : 0≤alpha) (hh : 0≤h) (eta beta : ℝ) (heta : 0<eta) (hbeta : 0≤beta)
    (gamma : ℝ → EuclideanSpace ℝ (Fin d)) (hAC : AbsolutelyContinuousOnInterval gamma 0 h)
    (f : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hfm : Measurable (fun p : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) => f p.1 p.2))
    (hfb : ∀ (t : Icc (0 : ℝ) h) y, ‖f t y‖≤beta)
    {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
    {Q : Measure Ω} {B X : Ω → VectorPath 0 h (Fin d)}
    (hsol : SqrtDiffusion.Diffusion.IsWeakAdditiveSolution hh eta (gamma 0)
      (intervalACReferenceDrift h alpha gamma f) F Q B X) :
    let G : Unit → ℝ → EuclideanSpace ℝ (Fin d) := fun _ => intervalACExtension h gamma
    let fExt : Unit → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ => intervalDriftExtension (h := h) f
    let hGm : Measurable (fun p : Unit × ℝ => G p.1 p.2) :=
      (continuous_intervalACExtension h hh gamma hAC).measurable.comp measurable_snd
    let hfExtm : Measurable (fun p : (Unit × ℝ) × EuclideanSpace ℝ (Fin d) => fExt p.1.1 p.1.2 p.2) :=
      (measurable_intervalDriftExtension f hfm).comp (measurable_fst.snd.prodMk measurable_snd)
    let hfbExt : ∀ l u y,u∈Icc (0 : ℝ) h → ‖fExt l u y‖≤beta := by
      intro l u y hu
      change ‖intervalDriftExtension (h := h) f u y‖≤beta
      rw [intervalDriftExtension_of_mem f ⟨u,hu⟩]
      exact hfb ⟨u,hu⟩ y
    Q.map (fun omega => X omega ⟨h,hh,le_rfl⟩)=
      (genTilt eta (bdClock alpha h) beta (reducedDrift alpha h G fExt)
        (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha h G fExt hGm hfExtm)
        (norm_reducedDrift_le halpha hbeta G fExt hfbExt) (Measure.dirac ())).map
          (fun omega => PhysicalBlock.bdPhysState halpha hh le_rfl G eta omega h) := by
  intro G fExt hGm hfExtm hfbExt
  rcases eq_or_lt_of_le hh with hzero | _hpos
  · have hzero' : h=0 := hzero.symm
    subst h
    let : IsProbabilityMeasure Q := hsol.brownian.probability
    have hx : Q.map (fun omega => X omega ⟨0,hh,le_rfl⟩)=Measure.dirac (gamma 0) := by
      calc
        _ = Q.map (fun _ => gamma 0) := Measure.map_congr hsol.initial
        _ = _ := by simp
    have ht := physicalTarget_zero_endpoint_law eta alpha beta G fExt heta halpha hbeta hGm hfExtm hfbExt (Measure.dirac ())
    have ht' : (genTilt eta (bdClock alpha 0) beta (reducedDrift alpha 0 G fExt)
        (bdClock_nonneg halpha hh) hbeta (measurable_reducedDrift alpha 0 G fExt hGm hfExtm)
        (norm_reducedDrift_le halpha hbeta G fExt hfbExt) (Measure.dirac ())).map
          (fun omega => PhysicalBlock.bdPhysState halpha hh le_rfl G eta omega 0)=Measure.dirac (gamma 0) := by
      simpa only [G,intervalACExtension_zero,Measure.map_const,measure_univ,one_smul] using ht
    exact hx.trans ht'.symm
  · rcases eq_or_lt_of_le halpha with hzero | hapos
    · have hzero' : alpha=0 := hzero.symm
      subst alpha
      have hlaw := law_eq_intervalACPhysState_zero hh eta beta heta hbeta gamma hAC f hfm hfb hsol
      have he := congrArg (Measure.map (fun w : VectorPath 0 h (Fin d) => w ⟨h,hh,le_rfl⟩)) hlaw
      rw [Measure.map_map (ContinuousMap.measurable_eval _) hsol.measurable,
        Measure.map_map (ContinuousMap.measurable_eval _) (measurable_intervalACPhysStatePath_zero hh eta gamma hAC)] at he
      exact he.trans (physicalTarget_endpoint_eq_redTilt_zero eta h beta G fExt hh hbeta hGm hfExtm hfbExt (Measure.dirac ())).symm
    · have hlaw := law_eq_intervalACPhysState_pos hapos hh eta beta heta hbeta gamma hAC f hfm hfb hsol
      have he := congrArg (Measure.map (fun w : VectorPath 0 h (Fin d) => w ⟨h,hh,le_rfl⟩)) hlaw
      rw [Measure.map_map (ContinuousMap.measurable_eval _) hsol.measurable,
        Measure.map_map (ContinuousMap.measurable_eval _) (measurable_intervalACPhysStatePath_pos hapos hh eta gamma hAC)] at he
      exact he.trans (physicalTarget_endpoint_eq_redTilt_pos eta alpha h beta G fExt halpha hapos hh hbeta hGm hfExtm hfbExt (Measure.dirac ())).symm

end SqrtDiffusion.Algorithm.V3General
