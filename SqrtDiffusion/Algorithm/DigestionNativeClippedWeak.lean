import SqrtDiffusion.Algorithm.DigestionReadyVisitWeak
import SqrtDiffusion.Algorithm.DigestionFixedPhysicalCoin

/-! The genuine weak clipped SDE and the revised paid row have the
same input state, guide, force, and residual. The only difference is the
E.2 statistical error; the old subdivided paid step is never used. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November

namespace SqrtDiffusion.Algorithm.Digestion

variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => SqrtDiffusion.Simulation.OneCoin.Seed
local notation "SeedLaw" => SqrtDiffusion.Simulation.OneCoin.seedLaw

/-- Fixed address and previously drawn data of a row; the only fresh noise
is the actual seed of the native one-coin program. -/
structure ClippedWeakRow (x : ReadyVisit d r L) (l : L) (n : ℕ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (η R h ell : ℝ) (hh : 0 ≤ h) where
  filtration : Filtration (Icc 0 h) (inferInstance :
    MeasurableSpace (Unit × VectorPath 0 (correctorClock η h) (Fin d)))
  law : Measure (Unit × VectorPath 0 (correctorClock η h) (Fin d))
  noise : Unit × VectorPath 0 (correctorClock η h) (Fin d) → VectorPath 0 h (Fin d)
  states : Unit × VectorPath 0 (correctorClock η h) (Fin d) → VectorPath 0 h (Fin d)
  solution : IsWeakAdditiveSolution hh η (x.z l)
    (driftPlus (fun u y => x.force score η l u-η • y)
      (clipField R (scoreResidual η (x.force score η l)
        (fun u y => Oracle.normalizedField score (x.s l+u) y)))) filtration law noise states
  error :
    let : IsProbabilityMeasure law := solution.brownian.probability
    let : IsMarkovKernel (x.paidKernel n score η R h hh) := x.paidKernel_isMarkov n score hs η R h hh
    totalVariationDistance ((law.map states).map (fun w => w ⟨h,hh,le_rfl⟩))
      (x.paidKernel n score η R h hh l) ≤ (2:ℝ)^(-ell)

private theorem tv_eq_of_equal_measures {A : Type*} [MeasurableSpace A]
    {P P' S S' : Measure A} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    [IsProbabilityMeasure S] [IsProbabilityMeasure S'] (hP : P = P') (hS : S = S') :
    totalVariationDistance P S = totalVariationDistance P' S' := by
  subst P'
  subst S'
  rfl

set_option maxHeartbeats 400000 in
/-- Realize the *same* bounded Girsanov endpoint measured in
`ReadyVisit.actual_endpoint_tv` as a weak physical solution of (E.5).
This uses the exact clock transport and the original filtered Brownian path. -/
def ReadyVisit.clippedWeakRow (x : ReadyVisit d r L) (l : L) (n : ℕ)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (η R h ell : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (hR : 0 ≤ R)
    (hh : 0 < h) (hℓ : 2 ≤ ell) (hn : 2*ell ≤ (n:ℝ))
    (hzero : x.mesh.time 0 = 0) (hstep : ∀ i,x.mesh.time i < x.mesh.time (i+1))
    (hN : 0 < x.cells) (hhN : h ≤ x.mesh.time x.cells)
    (hbudget : R^2*h/η*((n:ℝ)+1) ≤ 1/128) :
    ClippedWeakRow x l n score hs η R h ell hh.le := by
  let t := x.freeze l
  let force := x.force score η l
  let mean := computedGuideMean x.mesh x.weights (x.z l) (x.cache l)
    (x.node score l) x.cells η
  let D := extendedGuideDerivative η h mean force
  let γ := t.gamma score η h hh.le ()
  let drift := fun u y => physicalLearnedResidualProgram (x.s l) η R force u y
  let f := fun u y => (run score (drift u y)).1
  obtain ⟨hi,hcont,hstart,hprim,hode⟩ := computedGuide_globalPrimitive x.mesh x.weights
    (x.z l) (x.cache l) (x.node score l) hzero hstep x.mweight hN hη.le hη1 hh.le hhN
  have he : γ = extendedGuidePrimitive (x.z l) D :=
    funext (clampedGuide_eq_globalPrimitive x.mesh x.weights (x.z l) (x.cache l)
      (x.node score l) hzero hstep x.mweight hN hη.le hη1 hh.le hhN)
  change Integrable D volume at hi
  change Continuous (extendedGuidePrimitive (x.z l) D) at hcont
  change extendedGuidePrimitive (x.z l) D 0 = x.z l at hstart
  change ∀ t, extendedGuidePrimitive (x.z l) D t = extendedGuidePrimitive (x.z l) D 0 +
    ∫ u in 0..t,D u at hprim
  change ∀ t ∈ Icc 0 h, extendedGuidePrimitive (x.z l) D t = mean t ∧
    D t = force t-η • extendedGuidePrimitive (x.z l) D t at hode
  rw [← he] at hcont hstart hprim hode
  have hforce : Measurable force :=
    computedGuideForce_measurable x.mesh x.weights (x.z l) (x.cache l) (x.node score l)
      x.mweight x.cells η
  have hf : Measurable (Function.uncurry f) := by
    change Measurable (Function.uncurry (fun u y =>
      (run score (physicalLearnedResidualProgram (x.s l) η R force u y)).1))
    exact physicalLearnedResidualProgram_measurable (x.s l) η R force hforce score hs
  have hfB (u : ℝ) (y : V) : ‖f u y‖ ≤ R := by
    change ‖(run score (physicalLearnedResidualProgram (x.s l) η R force u y)).1‖ ≤ R
    exact physicalLearnedResidualProgram_bound (x.s l) η hR force score u y
  have hw := physicalTiltStatePath_weak hη hη hh.le hR γ D hcont hi.locallyIntegrable hprim
    f hf hfB
  dsimp only at hw
  have hw' := weakAdditiveSolution_congr_window (hw := hw) (g :=
      driftPlus (fun u y => force u - η • y)
        (clipField R (scoreResidual η force (fun u y => Oracle.normalizedField score (x.s l+u) y))))
      (by
        intro u hu y
        rw [(hode u hu).2, smul_sub]
        change force u-η • γ u-(η • y-η • γ u)+f u y =
          force u-η • y + clipField R
            (scoreResidual η force (fun u y => Oracle.normalizedField score (x.s l+u) y)) u y
        rw [show f u y = _ from physicalLearnedResidualProgram_run (x.s l) η R force score u y]
        abel)
  rw [hstart] at hw'
  letI hK : IsMarkovKernel (x.paidKernel n score η R h hh.le) :=
    x.paidKernel_isMarkov n score hs η R h hh.le
  have htv := physical_singleCoin_fixedTV n drift score γ hcont.measurable hf
    η R h ell hη hR hh hfB hℓ hn hbudget
  have hgU : Measurable (fun p : Unit × ℝ => γ p.2) := by
    change Measurable (γ ∘ (Prod.snd : Unit × ℝ → ℝ))
    exact hcont.measurable.comp measurable_snd
  let discard : (Unit × ℝ) × V → ℝ × V := fun p => (p.1.2,p.2)
  have hd : Measurable discard := measurable_fst.snd.prodMk measurable_snd
  have hfU : Measurable (fun p : (Unit × ℝ) × V => f p.1.2 p.2) := by
    change Measurable (Function.uncurry f ∘ discard)
    exact hf.comp hd
  have hfbU (_ : Unit) (u : ℝ) (y : V) (_ : u ∈ Icc 0 h) : ‖f u y‖ ≤ R := hfB u y
  let Z := physicalTiltStatePath (η := η) hη hh.le γ hcont
  let T := redTilt hη hR hh.le hgU hfU hfbU η (Measure.dirac ())
  let endPt : VectorPath 0 h (Fin d) → V := fun w => w ⟨h,hh.le,le_rfl⟩
  have hEnd : Measurable endPt := (continuous_eval_const _).measurable
  have hmap : (T.map Z).map endPt =
      T.map (fun v => physState (η := η) hη hh.le (fun (_ : Unit) => γ) v h) := by
    rw [Measure.map_map hEnd hw.measurable]
    rfl
  have hRead : ((Measure.dirac ()).prod (SeedLaw d n)).map (t.paidReadout n score η R h hh.le) =
      x.paidKernel n score η R h hh.le l := by
    rw [x.paidKernel_apply n score hs η R h hh.le, Measure.dirac_prod,
      Measure.map_map (t.paidReadout_measurable n score hs η R h hh.le) measurable_prodMk_left]
    rfl
  let cell := fun v : Unit × Seed d n =>
    (run score (executeOracle d n drift η η h γ v.2)).1.2.1
  have hCells : ((Measure.dirac ()).prod (SeedLaw d n)).map cell =
      ((Measure.dirac ()).prod (SeedLaw d n)).map (t.paidReadout n score η R h hh.le) := by
    congr 1
    funext v
    rcases v with ⟨⟨⟩,p⟩
    exact (t.run_error_target_eq score η R h hh.le () p).symm
  have hCellMeas : Measurable cell :=
    measurable_oneCoinEndpoint n (fun (_ : Unit) => drift) score η η h
      (fun (_ : Unit) => γ) hfU hgU
  let : IsProbabilityMeasure (((Measure.dirac ()).prod (SeedLaw d n)).map cell) :=
    (Measure.isProbabilityMeasure_map_iff hCellMeas.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure T := hw.brownian.probability
  refine ⟨_,T,_,Z,hw',?_⟩
  let : IsProbabilityMeasure (T.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hw.measurable.aemeasurable).mpr inferInstance
  let hP : IsProbabilityMeasure ((T.map Z).map endPt) :=
    (Measure.isProbabilityMeasure_map_iff hEnd.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure (T.map
      (fun v => physState (η := η) hη hh.le (fun (_ : Unit) => γ) v h)) := hmap ▸ hP
  change totalVariationDistance ((T.map Z).map endPt) (x.paidKernel n score η R h hh.le l) ≤
    (2:ℝ)^(-ell)
  exact (tv_eq_of_equal_measures hmap (hCells.trans hRead).symm).le.trans htv


end SqrtDiffusion.Algorithm.Digestion
