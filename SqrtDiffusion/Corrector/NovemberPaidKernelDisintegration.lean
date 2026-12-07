import SqrtDiffusion.Corrector.NovemberIndependentPaidKernel

/-! The *full*, not conditioned-on-a-tape, law of a paid November visit
disintegrates into the exact finite Gaussian nodal data and the same
conditional scored corrector row used in the analytic estimates. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem paidVisitKernel_lintegral_rows (m : NodalMesh r) (w : CellWeights m) (N : ℕ) (hN : 0<N)
    (z c : L→E) (s a : L→ℝ) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s) (ha : Measurable a)
    (hor : Measurable (Function.uncurry score)) (hw : ∀ j,Continuous (w.weight j))
    (hzero : m.time 0=0) (hstep : ∀ i,m.time i<m.time (i+1))
    (hη : 0≤η) (hη1 : η≤1) (hhN : h≤m.time N) (l : L) (F : E→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y,F y ∂paidVisitKernel m w N z c s a score η R h C p hh l) =
      ∫⁻ g : Fin (N-1)→E,
        (let O := finiteNodalValue m (s l) (a l) (c l) (Oracle.normalizedField score) g
         let force := computedGuideForce m w (z l) (c l) O N η
         let mean := computedGuideMean m w (z l) (c l) O N η
         let gamma := extendedGuidePrimitive (z l) (extendedGuideDerivative η h mean force)
         ∫⁻ q,F ((run score (physPrescribedProgram d (physicalLearnedResidualProgram (s l) η R force)
           η η gamma C R h p (z l) q)).1.1) ∂subdivisionSeedLaw d (physDepth C p) (physBlockCount C R η h p))
        ∂Measure.pi (fun _ : Fin (N-1) => stdGaussian E) := by
  let read := fun v : PaidVisitTapes d N C R η h p => paidVisitReadout m w N z c s a score η R h C p hh (l,v)
  have hr : Measurable read :=
    (measurable_paidVisitReadout m w N z c s a score η R h C p hh hz hc hs ha hor hw).comp measurable_prodMk_left
  rw [paidVisitKernel_apply m w N z c s a score η R h C p hh hz hc hs ha hor hw]
  change ∫⁻ y,F y ∂(paidVisitSeedLaw d N C R η h p).map read = _
  let _ : IsProbabilityMeasure (subdivisionSeedLaw d (physDepth C p) (physBlockCount C R η h p)) := by
    unfold subdivisionSeedLaw
    infer_instance
  rw [lintegral_map hF hr,paidVisitSeedLaw]
  rw [lintegral_prod (μ := Measure.pi (fun _ : Fin (N-1) => stdGaussian E))
    (ν := subdivisionSeedLaw d (physDepth C p) (physBlockCount C R η h p))
    (fun t => F (read t)) (hF.comp hr).aemeasurable]
  apply lintegral_congr
  intro g
  dsimp only
  apply lintegral_congr
  intro q
  have hrow := paidVisitAfterCache_value m w N hN (s l) (a l) (z l) (c l) (finitePaidNoise g) score
    η R h C p hh hzero hstep hw hη hη1 hhN q
  dsimp only at hrow
  have hg := finitePaid_guides m w (z l) (c l) (s l) (a l) η N g score
  dsimp only at hg
  rw [hg.1,hg.2] at hrow
  exact congrArg F (congrArg Prod.fst hrow)

end SqrtDiffusion.Corrector.November
