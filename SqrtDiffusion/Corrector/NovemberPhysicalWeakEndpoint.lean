import SqrtDiffusion.Corrector.NovemberEqualPhysicalBlocks
import SqrtDiffusion.Corrector.NovemberPhysicalTiltWeak
import SqrtDiffusion.Corrector.NovemberComputedGuideExtension

/-! The implemented equal-physical-block sampler is close to *any* physical
weak solution of the revised learned clipped equation. No separate endpoint
or program-law equality is a hypothesis. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
open SqrtDiffusion.Predictor.NovemberCausal
noncomputable section
namespace SqrtDiffusion.Corrector.November

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

private theorem weakDrift_on_source {h η : ℝ} {hh : 0 ≤ h} {x : EuclideanSpace ℝ ι}
    {F : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)} {P : Measure Ω}
    {B Z : Ω → VectorPath 0 h ι}
    {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hw : IsWeakAdditiveSolution hh η x f F P B Z)
    (he : ∀ u ∈ Icc 0 h,∀ y,f u y=g u y) :
    IsWeakAdditiveSolution hh η x g F P B Z := by
  refine ⟨hw.brownian,hw.measurable,hw.adapted,?_,?_⟩
  · filter_upwards [hw.drift_integrable] with ω hω
    apply hω.congr
    intro u hu
    rw [uIoc_of_le hh] at hu
    exact he u ⟨hu.1.le,hu.2⟩ _
  · filter_upwards [hw.equation] with ω hω
    intro t
    rw [hω t]
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le t.property.1] at hu
    exact he u ⟨hu.1,hu.2.trans t.property.2⟩ _

private theorem tv_first_eq_of_law {A : Type*} [MeasurableSpace A] {P P' S : Measure A}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] [IsProbabilityMeasure S] (h : P = P') :
    totalVariationDistance P S = totalVariationDistance P' S := by subst P'; rfl

variable {d : ℕ} {h η R : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem measurable_window_field (f : ℝ → E → E) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : Icc (0:ℝ) h × E => f q.1 q.2) :=
  hf.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

set_option maxHeartbeats 1600000 in
/-- Concrete simulator TV and score count for the same local path law as the
Hellinger comparison. The guide's primitive identity and source ODE are the
only bridge assumptions: the computed November guide supplies both. -/
theorem physicalLearned_equalBlock_TV_of_weak (s : ℝ) (hη : 0 < η) (hh : 0 < h) (hR : 0 ≤ R)
    (z : E) (γ D force : ℝ → E) (hg : Continuous γ) (h0 : γ 0 = z)
    (hD : LocallyIntegrable D volume) (hPrim : ∀ t,γ t=γ 0+∫ u in 0..t,D u)
    (hODE : ∀ u ∈ Icc 0 h,D u = force u-η • γ u)
    (hF : Measurable force) (hFbound : ∃ B : ℝ,0 ≤ B ∧ ∀ u ∈ Icc 0 h,‖force u‖≤B)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    {FQ : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)} {μQ : Measure Ω}
    {BQ ZQ : Ω → VectorPath 0 h (Fin d)}
    (hQ : IsWeakAdditiveSolution hh.le η z
      (driftPlus (fun u y => force u-η • y)
        (clipField R (scoreResidual η force (fun u y => Oracle.normalizedField score (s+u) y))))
      FQ μQ BQ ZQ)
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let drift := physicalLearnedResidualProgram s η R force
    let p := physMomentOrder C R η h ε
    let k := physBlockCount C R η h p
    let M := physDepth C p
    let S := ((Measure.dirac ()).prod (subdivisionSeedLaw d M k)).map (fun v =>
      (run score (physPrescribedProgram d drift η η γ C R h p z v.2)).1.1)
    let _ : IsProbabilityMeasure μQ := hQ.brownian.probability
    ∃ (_ : IsProbabilityMeasure S),
      totalVariationDistance ((μQ.map ZQ).map (fun w => w ⟨h,hh.le,le_rfl⟩)) S ≤ ε ∧
      ∀ (q : PhysPrescribedSeeds d C R η h p) (out : SubdivisionResult d)
        (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d drift η η γ C R h p z q) out trace →
          (trace.length : ℝ) ≤ (C+1)*p+C*(C+1)*(R^2*h/η)*p^2 := by
  let : IsProbabilityMeasure μQ := hQ.brownian.probability
  subst z
  let drift := physicalLearnedResidualProgram s η R force
  let f := fun u y => (run score (drift u y)).1
  have hf : Measurable (Function.uncurry f) := physicalLearnedResidualProgram_measurable s η R force hF score hscore
  have hfb : ∀ u y, ‖f u y‖ ≤ R := physicalLearnedResidualProgram_bound s η hR force score
  have hw := physicalTiltStatePath_weak hη hη hh.le hR γ D hg hD hPrim f hf hfb
  dsimp only at hw
  let b := fun (u : ℝ) (y : E) => force u-η • y
  have hw' := weakDrift_on_source (g := driftPlus b f) hw (by
    intro u hu y
    rw [hODE u hu,smul_sub]
    unfold driftPlus b
    abel)
  have hb : Measurable (fun q : Icc 0 h × E => b q.1 q.2) :=
    (hF.comp (measurable_subtype_coe.comp measurable_fst)).sub (measurable_snd.const_smul η)
  have hbLocal : IsLocallyBoundedDrift h b := by
    have hn := locallyBounded_add_bounded_time (h := h) force (fun _ y => -(η • y))
      ((continuous_snd.const_smul η).neg) hFbound
    simpa only [b,sub_eq_add_neg,add_comm] using hn
  have hfI : Measurable (fun q : Icc 0 h × E => f q.1 q.2) := measurable_window_field f hf
  change IsWeakAdditiveSolution hh.le η (γ 0) (driftPlus b f) FQ μQ BQ ZQ at hQ
  have hbplus : Measurable (fun q : Icc 0 h × E => driftPlus b f q.1 q.2) := hb.add hfI
  have huniq := hw'.uniqueness_in_law_relativeBorel (f := driftPlus b f) hη hbplus
    (locallyBounded_add_bounded hbLocal f R hR (fun u y => hfb u y)) hQ
  let t : Icc 0 h := ⟨h,hh.le,le_rfl⟩
  let ev : VectorPath 0 h (Fin d) → E := fun w => w t
  have hev : Measurable ev := (continuous_eval_const t).measurable
  have he := congrArg (fun m : Measure (VectorPath 0 h (Fin d)) => m.map ev) huniq
  rw [Measure.map_map hev hw.measurable] at he
  let _ := hw.brownian.probability
  obtain ⟨hp,hs,htv,hcost⟩ := physicalLearned_equalBlock_TV s hη hh hR γ force hg.measurable hF score hscore C ε hC hε hεhi
  let _ := hp
  let _ := hs
  refine ⟨hs,?_,hcost⟩
  exact (tv_first_eq_of_law he.symm).le.trans htv

set_option maxHeartbeats 1600000 in
/-- TV against the actual learned clipped November equation, using the actual
fixed causal predictor history and cache. The true affine mean is used at all
physical times in the window. No transformed-time sampler or separate
endpoint bridge is assumed. -/
theorem computedGuide_equalBlock_TV_of_weak {r : ℕ}
    (m : NodalMesh r) (w : CellWeights m) (z cache : E) (nodeOracle : ℕ → E → E)
    (hzero : m.time 0 = 0) (hstep : ∀ i,m.time i < m.time (i+1))
    (hweight : ∀ j,Continuous (w.weight j)) {N : ℕ} (hN : 0 < N)
    (s : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hh : 0 < h) (hhN : h ≤ m.time N) (hR : 0 ≤ R)
    (score : ℝ → E → E) (hscore : Measurable (Function.uncurry score))
    {FQ : Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω)} {μQ : Measure Ω}
    {BQ ZQ : Ω → VectorPath 0 h (Fin d)}
    (hQ : let force := computedGuideForce m w z cache nodeOracle N η
      IsWeakAdditiveSolution hh.le η z (driftPlus (fun u y => force u-η • y)
        (clipField R (scoreResidual η force (fun u y => Oracle.normalizedField score (s+u) y))))
        FQ μQ BQ ZQ)
    (C ε : ℝ) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4) :
    let force := computedGuideForce m w z cache nodeOracle N η
    let mean := computedGuideMean m w z cache nodeOracle N η
    let γ := extendedGuidePrimitive z (extendedGuideDerivative η h mean force)
    let drift := physicalLearnedResidualProgram s η R force
    let p := physMomentOrder C R η h ε
    let k := physBlockCount C R η h p
    let M := physDepth C p
    let K := ((Measure.dirac ()).prod (subdivisionSeedLaw d M k)).map (fun v =>
      (run score (physPrescribedProgram d drift η η γ C R h p z v.2)).1.1)
    let _ : IsProbabilityMeasure μQ := hQ.brownian.probability
    ∃ (_ : IsProbabilityMeasure K),
      totalVariationDistance ((μQ.map ZQ).map (fun v => v ⟨h,hh.le,le_rfl⟩)) K ≤ ε ∧
      ∀ (q : PhysPrescribedSeeds d C R η h p) (out : SubdivisionResult d)
        (trace : List (ScoreEvent (Fin d))),
        Replies (physPrescribedProgram d drift η η γ C R h p z q) out trace →
          (trace.length : ℝ) ≤ (C+1)*p+C*(C+1)*(R^2*h/η)*p^2 := by
  obtain ⟨hi,hg,h0,hprim,hode⟩ := computedGuide_globalPrimitive m w z cache nodeOracle
    hzero hstep hweight hN hη.le hη1 hh.le hhN
  exact physicalLearned_equalBlock_TV_of_weak s hη hh hR z _ _ _ hg h0 hi.locallyIntegrable
    hprim (fun u hu => (hode u hu).2)
    (computedGuideForce_measurable m w z cache nodeOracle hweight N η)
    (computedGuideForce_bounded m w z cache nodeOracle hweight N η h)
    score hscore hQ C ε hC hε hεhi

end SqrtDiffusion.Corrector.November
