import SqrtDiffusion.Corrector.NovemberFinitePaidVisit

/-! A concrete Markov kernel for a November visit: exactly the finite
product Gaussian predictor tape, an independent equal-physical-block tape,
and a pointwise executed tree (with no access to the score other than
actual physical raw-reply instructions). Selection's already-paid cache
is read from its incoming label without charging it twice. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation.OneCoin (subdivisionSeedLaw)
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ} {L : Type} [MeasurableSpace L]
local notation "E" => EuclideanSpace ℝ (Fin d)

abbrev PaidVisitTapes (d N : ℕ) (C R η h p : ℝ) :=
  (Fin (N-1) → EuclideanSpace ℝ (Fin d)) × PhysPrescribedSeeds d C R η h p

def paidVisitSeedLaw (d N : ℕ) (C R η h p : ℝ) : Measure (PaidVisitTapes d N C R η h p) :=
  (Measure.pi (fun _ : Fin (N-1) => stdGaussian (EuclideanSpace ℝ (Fin d)))).prod
    (subdivisionSeedLaw d (physDepth C p) (physBlockCount C R η h p))

instance (d N : ℕ) (C R η h p : ℝ) : IsProbabilityMeasure (paidVisitSeedLaw d N C R η h p) := by
  unfold paidVisitSeedLaw subdivisionSeedLaw
  infer_instance

def paidVisitReadout (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z c : L→E) (s a : L→ℝ) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (v : L × PaidVisitTapes d N C R η h p) : E :=
  (run score (paidVisitAfterCache m w N (s v.1) (a v.1) (z v.1) (c v.1) (finitePaidNoise v.2.1)
    η R h C p hh v.2.2)).1.1

theorem measurable_paidVisitReadout (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z c : L→E) (s a : L→ℝ) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s) (ha : Measurable a)
    (hor : Measurable (Function.uncurry score)) (hw : ∀ j,Continuous (w.weight j)) :
    Measurable (paidVisitReadout m w N z c s a score η R h C p hh) := by
  let X := L × (Fin (N-1)→E)
  have hga (i : ℕ) : Measurable (fun l : X => finitePaidNoise l.2 i) :=
    measurable_finitePaidNoise Prod.snd measurable_snd i
  let G := fun u : X × PhysPrescribedSeeds d C R η h p =>
    (run score (paidVisitAfterCache m w N (s u.1.1) (a u.1.1) (z u.1.1) (c u.1.1) (finitePaidNoise u.1.2)
      η R h C p hh u.2)).1.1
  have hG : Measurable G := measurable_paidVisitAfterCache m w N (z ∘ Prod.fst) (c ∘ Prod.fst)
    (s ∘ Prod.fst) (a ∘ Prod.fst) (fun l : X => finitePaidNoise l.2) score η R h C p hh
    (hz.comp measurable_fst) (hc.comp measurable_fst) (hs.comp measurable_fst) (ha.comp measurable_fst) hga hor hw
  let reshape : L × PaidVisitTapes d N C R η h p → X × PhysPrescribedSeeds d C R η h p :=
    fun v => ((v.1,v.2.1),v.2.2)
  have hsh : Measurable reshape := (measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd
  change Measurable (G ∘ reshape)
  exact hG.comp hsh

def paidVisitKernel (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z c : L→E) (s a : L→ℝ) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h) : Kernel L E :=
  (Kernel.prod Kernel.id (Kernel.const L (paidVisitSeedLaw d N C R η h p))).map
    (paidVisitReadout m w N z c s a score η R h C p hh)

theorem paidVisitKernel_markov (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z c : L→E) (s a : L→ℝ) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s) (ha : Measurable a)
    (hor : Measurable (Function.uncurry score)) (hw : ∀ j,Continuous (w.weight j)) :
    IsMarkovKernel (paidVisitKernel m w N z c s a score η R h C p hh) :=
  Kernel.IsMarkovKernel.map _ (measurable_paidVisitReadout m w N z c s a score η R h C p hh hz hc hs ha hor hw)

theorem paidVisitKernel_apply (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (z c : L→E) (s a : L→ℝ) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (hz : Measurable z) (hc : Measurable c) (hs : Measurable s) (ha : Measurable a)
    (hor : Measurable (Function.uncurry score)) (hw : ∀ j,Continuous (w.weight j)) (l : L) :
    paidVisitKernel m w N z c s a score η R h C p hh l = (paidVisitSeedLaw d N C R η h p).map
      (fun t => (run score (paidVisitAfterCache m w N (s l) (a l) (z l) (c l) (finitePaidNoise t.1)
        η R h C p hh t.2)).1.1) := by
  have hm := measurable_paidVisitReadout m w N z c s a score η R h C p hh hz hc hs ha hor hw
  rw [paidVisitKernel,Kernel.map_apply _ hm,Kernel.prod_apply,Kernel.id_apply,Kernel.const_apply,
    Measure.dirac_prod,Measure.map_map hm measurable_prodMk_left]
  rfl

end SqrtDiffusion.Corrector.November
