import SqrtDiffusion.Corrector.NovemberPaidVisitProgram

/-! The literal no-free-score paid tree is itself a jointly Borel output
on the incoming history and independent physical tape. The proof does not
condition on an admissible row or a good predictor record. -/
open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "E" => EuclideanSpace ℝ (Fin d)

omit [MeasurableSpace L] in
theorem paidVisitAfterCache_readout (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z c : L→E) (s a : L→ℝ) (g : L→ℕ→E) (score : ℝ→E→E) (η R h C p : ℝ)
    (hh : 0≤h) (v : L × PhysPrescribedSeeds d C R η h p) :
    let O := fun l i x => (run score (paidGaussianNode m (s l) (a l) (c l) (g l) i x)).1
    (run score (paidVisitAfterCache m w N (s v.1) (a v.1) (z v.1) (c v.1) (g v.1) η R h C p hh v.2)).1.1 =
      computedGuidePhysicalReadout m w z c O N s score η R h C p hh v := by
  intro O
  let op := paidGaussianNode m (s v.1) (a v.1) (c v.1) (g v.1)
  let tab := (run score (paidPredictorTree m (z v.1) (c v.1) op N)).1.2
  let table := cachedTableOracle m (c v.1) tab
  obtain ⟨hm,hf⟩ := actualNodalTable_represents_guides m w (z v.1) (c v.1) op score N η
  change computedGuideMean m w (z v.1) (c v.1) table N η =
    computedGuideMean m w (z v.1) (c v.1) (O v.1) N η at hm
  change computedGuideForce m w (z v.1) (c v.1) table N η =
    computedGuideForce m w (z v.1) (c v.1) (O v.1) N η at hf
  rw [paidVisitAfterCache,run_bind]
  change (run score (physPrescribedProgram d
    (physicalLearnedResidualProgram (s v.1) η R (computedGuideForce m w (z v.1) (c v.1) table N η))
    η η (fun u => computedGuideMean m w (z v.1) (c v.1) table N η (projIcc 0 h hh u))
    C R h p (z v.1) v.2)).1.1 = _
  rw [hm,hf]
  rfl

/-- The law of the true free-monad visit can be used directly as a seeded
readout kernel: score, cache, clock, start and seeded Gaussian coordinates
are the primitive measurable inputs, not an assumed endpoint law. -/
theorem measurable_paidVisitAfterCache (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z c : L→E) (s a : L→ℝ) (g : L→ℕ→E) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s) (ha : Measurable a)
    (hg : ∀ i,Measurable (fun l => g l i)) (hor : Measurable (Function.uncurry score))
    (hw : ∀ j,Continuous (w.weight j)) :
    Measurable (fun v : L × PhysPrescribedSeeds d C R η h p =>
      (run score (paidVisitAfterCache m w N (s v.1) (a v.1) (z v.1) (c v.1) (g v.1) η R h C p hh v.2)).1.1) := by
  let O := fun l i x => (run score (paidGaussianNode m (s l) (a l) (c l) (g l) i x)).1
  let f := computedGuidePhysicalReadout m w z c O N s score η R h C p hh
  have hO := measurable_paidGaussianNode m s a c g score hs ha hc hg hor
  have he : (fun v : L × PhysPrescribedSeeds d C R η h p =>
      (run score (paidVisitAfterCache m w N (s v.1) (a v.1) (z v.1) (c v.1) (g v.1) η R h C p hh v.2)).1.1) = f :=
    funext (paidVisitAfterCache_readout m w N z c s a g score η R h C p hh)
  rw [he]
  exact measurable_computedGuidePhysicalReadout m w z c O N s score η R h C p hh hz hc hs hO hw hor

/-- If the cache is prepared in this tree, the primitive inputs reduce to
the raw score, start, clock, precision, and nodal seed-coordinate maps. -/
theorem measurable_paidVisitWithCache (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z : L→E) (s a : L→ℝ) (g : L→ℕ→E) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (hz : Measurable z) (hs : Measurable s) (ha : Measurable a) (hg : ∀ i,Measurable (fun l => g l i))
    (hor : Measurable (Function.uncurry score)) (hw : ∀ j,Continuous (w.weight j)) :
    Measurable (fun v : L × PhysPrescribedSeeds d C R η h p =>
      (run score (paidVisitWithCache m w N (s v.1) (a v.1) (z v.1) (g v.1) η R h C p hh v.2)).1.1) := by
  let c := fun l => Oracle.normalizedField score (s l) (z l)
  have hc : Measurable c := (Oracle.measurable_normalizedField hor).comp (hs.prodMk hz)
  have he : (fun v : L × PhysPrescribedSeeds d C R η h p =>
      (run score (paidVisitWithCache m w N (s v.1) (a v.1) (z v.1) (g v.1) η R h C p hh v.2)).1.1) =
      fun v => (run score (paidVisitAfterCache m w N (s v.1) (a v.1) (z v.1) (c v.1) (g v.1) η R h C p hh v.2)).1.1 := by
    funext v
    exact congrArg Prod.fst (paidVisitWithCache_value m w N (s v.1) (a v.1) (z v.1) (g v.1) score η R h C p hh v.2)
  rw [he]
  exact measurable_paidVisitAfterCache m w N z c s a g score η R h C p hh hz hc hs ha hg hor hw
end SqrtDiffusion.Corrector.November
