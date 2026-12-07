import SqrtDiffusion.Algorithm.NovemberFORSSourceCrop
import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSMarks
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLAttempts

/-! The accepted measure of a genuine counted Gaussian proposal, using
exactly the score program and finite tape of the implementation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.CCDR
open scoped ENNReal NNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def sourceProposal (τ : ℝ) (g : V) : Measure V :=
  (stdGaussian V).map (fun a => g + Real.sqrt τ • a)

theorem sourceProposal_preserving (τ : ℝ) (g : V) :
    MeasurePreserving (fun a => g + Real.sqrt τ • a) (stdGaussian V) (sourceProposal τ g) :=
  ⟨by fun_prop,rfl⟩

instance (τ : ℝ) (g : V) : IsProbabilityMeasure (sourceProposal τ g) :=
  Measure.isProbabilityMeasure_map_iff (sourceProposal_preserving τ g).measurable.aemeasurable |>.mpr inferInstance

theorem paidFiniteAccept_exact {n : ℕ} (u τ : ℝ) (score : ℝ → V → V)
    (g D : V) (w : AttemptTape d n) :
    paidFiniteAccept 1 u τ score g D w =
      finiteCutAccept (physicalFORSWeight 1 u τ score g D) n (paidFiniteCandidate τ g w,w.2) := by
  unfold paidFiniteAccept finiteCutAccept
  simp only
  rw [finiteMarkProduct_list]
  congr 2
  let x := paidFiniteCandidate τ g w
  let raw := List.ofFn w.2.2.1
  have hp : (packAttempt w).factors.take w.2.1 = (raw.take w.2.1).map packFactor := by
    simp only [packAttempt,raw,List.map_take,List.map_ofFn,Function.comp_def]
  rw [hp, factorProduct_readout,List.map_take,List.map_ofFn]
  rfl

/-- No freely supplied law or accuracy: the left side is the paid finite row
attempt, the right side the discarded-tail Poisson-weighted submeasure. -/
theorem paidFiniteAttempt_source_law (n : ℕ) (u τ : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) (g D : V) :
    singleAccepted (attemptLaw d n 1) (paidFiniteAccept 1 u τ score g D)
        (paidFiniteCandidate τ g) =
      singleAccepted ((sourceProposal τ g).prod (countSeedLaw (factorLaw d)))
        (cutAccept (physicalFORSWeight 1 u τ score g D) n) Prod.fst := by
  let μ := factorLaw d
  let wt := physicalFORSWeight 1 u τ score g D
  have hwt : Measurable (Function.uncurry wt) := physicalFORSWeight_measurable 1 u τ score hs g D
  let f : AttemptTape d n → V × FiniteCountSeed (FactorTape d) n :=
    Prod.map (fun a => g + Real.sqrt τ • a) id
  have hν : (attemptLaw d n 1) = (stdGaussian V).prod (finiteCountLaw μ n) := by
    simp only [attemptLaw,finiteCountLaw,mul_one,μ]
  have hf : MeasurePreserving f (attemptLaw d n 1) ((sourceProposal τ g).prod (finiteCountLaw μ n)) := by
    rw [hν]
    exact (sourceProposal_preserving τ g).prod (MeasurePreserving.id _)
  have hpre : f ⁻¹' acceptanceEvent (finiteCutAccept wt n) = acceptanceEvent (paidFiniteAccept 1 u τ score g D) := by
    ext s; exact (congrArg (· = true) (paidFiniteAccept_exact u τ score g D s).symm).to_iff
  rw [←actual_finite_cut_eq (sourceProposal τ g) μ wt hwt n]
  rw [singleAccepted,singleAccepted,←hf.map_eq,
    Measure.restrict_map hf.measurable (measurableSet_acceptanceEvent _ (measurable_finiteCutAccept wt hwt n)),
    hpre,Measure.map_map measurable_fst hf.measurable]
  rfl

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
