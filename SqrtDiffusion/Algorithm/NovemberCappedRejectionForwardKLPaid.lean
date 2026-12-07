import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLIdealKernel
import SqrtDiffusion.Algorithm.NovemberFORSSourcePaidAttempt

/-! The exact finite, paid raw-score program is forward-KL competitive with
the ideal unbounded CCDR proposal chain. Only the forward KL of that
uncut chain needs to be provided by the analytic accuracy theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation CCDR
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def implementedCenter (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) : V :=
  y + (Oracle.noiseVariance t.1-Oracle.noiseVariance t.2) • score (Oracle.noiseVariance t.1) y

def implementedHotDenoiser (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) : V :=
  y + Oracle.noiseVariance t.1 • score (Oracle.noiseVariance t.1) y

def implementedProposal (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) : Measure V :=
  sourceProposal (pairVariance t.1 t.2) (implementedCenter score t y)

def implementedWeight (score : ℝ → V → V) (t : ℝ × ℝ) (y x : V) (z : FactorTape d) : ℝ :=
  physicalFORSWeight 1 t.2 (pairVariance t.1 t.2) score (implementedCenter score t y)
    (implementedHotDenoiser score t y) x z

def uncutPhysicalFORSRow (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) : Measure V :=
  unboundedCCDRRow (implementedProposal score t y) (factorLaw d) (implementedWeight score t y)

def cappedPhysicalFORSRow (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) (n R : ℕ) : Measure V :=
  finiteCCDRRow (implementedProposal score t y) (factorLaw d) (implementedWeight score t y) y n R

def physicalGaussianStart (d : ℕ) (uInit : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun z => Oracle.noiseScale uInit • z)

instance (score : ℝ → V → V) (t : ℝ × ℝ) (y : V) :
    IsProbabilityMeasure (implementedProposal score t y) := by
  unfold implementedProposal; infer_instance

instance (d : ℕ) (uInit : ℝ) : IsProbabilityMeasure (physicalGaussianStart d uInit) := by
  unfold physicalGaussianStart
  exact Measure.isProbabilityMeasure_map_iff (measurable_const_smul _).aemeasurable |>.mpr inferInstance

theorem measurable_implementedCenter (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) : Measurable (implementedCenter score t) :=
  measurable_id.add ((measurable_const_smul _).comp (hs.comp (measurable_const.prodMk measurable_id)))

theorem measurable_implementedHotDenoiser (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) : Measurable (implementedHotDenoiser score t) :=
  measurable_id.add ((measurable_const_smul _).comp (hs.comp (measurable_const.prodMk measurable_id)))

theorem measurable_implementedWeight (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) :
    Measurable (fun z : (V × V) × FactorTape d => implementedWeight score t z.1.1 z.1.2 z.2) := by
  simpa only [implementedWeight, ← factorProgram_readout] using
    measurable_factor_run 1 t.2 (pairVariance t.1 t.2) score hs
      (fun z : (V × V) × FactorTape d => implementedCenter score t z.1.1)
      (fun z => z.1.2) (fun z => implementedHotDenoiser score t z.1.1) (fun z => z.2)
      ((measurable_implementedCenter score hs t).comp measurable_fst.fst) measurable_fst.snd
      ((measurable_implementedHotDenoiser score hs t).comp measurable_fst.fst) measurable_snd

theorem measurable_implementedProposal (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) : Measurable (implementedProposal score t) := by
  let F := fun z : V × V => implementedCenter score t z.1 + Real.sqrt (pairVariance t.1 t.2) • z.2
  have hF : Measurable F := ((measurable_implementedCenter score hs t).comp measurable_fst).add
    ((measurable_const_smul _).comp measurable_snd)
  let q := seededReadout (stdGaussian V) F hF
  have e (y : V) : q y = implementedProposal score t y :=
    seededReadout_apply (stdGaussian V) F hF y
  exact (funext e) ▸ q.measurable

theorem measurable_uncutPhysicalFORSRow (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) : Measurable (uncutPhysicalFORSRow score t) := by
  let q : Kernel V V := ⟨implementedProposal score t,measurable_implementedProposal score hs t⟩
  let _ : IsMarkovKernel q := ⟨fun y => inferInstanceAs (IsProbabilityMeasure (implementedProposal score t y))⟩
  exact measurable_unboundedCCDRRow q (factorLaw d) (implementedWeight score t)
    (measurable_implementedWeight score hs t)

theorem rowProgram_pi_eq_CCDR (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) (y : V) (n R : ℕ) :
    (Measure.pi (fun _ : Fin R => attemptLaw d n 1)).map (paidFiniteRowValue 1 score t y) =
      cappedPhysicalFORSRow score t y n R := by
  have hrow := rowProgram_pi_law (R:=R) (n:=n) (1:ℝ≥0) t score hs y
  simp only [NNReal.coe_one] at hrow
  refine hrow.trans ?_
  let τ := pairVariance t.1 t.2
  let g := implementedCenter score t y
  let D := implementedHotDenoiser score t y
  exact outputLaw_congr_singleAccepted (attemptLaw d n 1) ((sourceProposal τ g).prod (countSeedLaw (factorLaw d)))
    (paidFiniteAccept 1 t.2 τ score g D) (cutAccept (physicalFORSWeight 1 t.2 τ score g D) n)
    (paidFiniteCandidate τ g) Prod.fst y R
    (measurable_paidFiniteAccept 1 t.2 τ score hs g D)
    (measurable_guardedAccept _ _ (physicalFORSWeight_measurable 1 t.2 τ score hs g D))
    (measurable_paidFiniteCandidate τ g) measurable_fst
    (paidFiniteAttempt_source_law n t.2 τ score hs g D)

theorem measurable_cappedPhysicalFORSRow (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (t : ℝ × ℝ) (n R : ℕ) : Measurable (fun y => cappedPhysicalFORSRow score t y n R) := by
  let q : Kernel V V := ⟨implementedProposal score t,measurable_implementedProposal score hs t⟩
  let _ : IsMarkovKernel q := ⟨fun y => inferInstanceAs (IsProbabilityMeasure (implementedProposal score t y))⟩
  exact measurable_finiteCCDRRow q (factorLaw d) (implementedWeight score t) id n R
    (measurable_implementedWeight score hs t) measurable_id

def uncutPhysicalFORSEndpoint (score : ℝ → V → V) (uInit : ℝ) (clock : ℕ → ℝ × ℝ)
    (k : ℕ) : Measure V :=
  rejectionEndpointLaw (physicalGaussianStart d uInit) (fun i => uncutPhysicalFORSRow score (clock i)) k

/-- Both deterministic cutoffs are implemented by the paid program whose
finite tape appears explicitly on the left. There is no per-row
identification, acceptance, cap, accuracy, or measurability hypothesis. -/
theorem paidFiniteFORS_forwardKL_vs_uncut (P : Measure V) [IsProbabilityMeasure P]
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (uInit : ℝ) (clock : ℕ → ℝ × ℝ) (k : ℕ) (ε : ℝ) (hε : 0<ε) (hε1 : ε≤1) :
    let e := rejectionRowTolerance k (ε/2)
    let n := innerQueryCutoff e
    let R := finiteRejectionAttemptCap k (ε/2) (Real.exp (-2)/2)
    let actual := (fullTapeLaw d k R n 1).map (fun w =>
      (ScoreProgram.run score (paidFiniteFORS 1 uInit (fun i => clock i.val) w)).1)
    klDiv P (uncutPhysicalFORSEndpoint score uInit clock k) ≠ ∞ →
    klDiv P actual ≠ ∞ ∧ (klDiv P actual).toReal ≤ (klDiv P (uncutPhysicalFORSEndpoint score uInit clock k)).toReal + ε := by
  intro e n R actual hK
  let start := physicalGaussianStart d uInit
  let C := fun j y => cappedPhysicalFORSRow score (clock j) y n R
  have he : actual = rejectionEndpointLaw start C k := by
    dsimp only [actual]
    have hfull := paidFiniteFORS_exact_chronological_law (k:=k) (R:=R) (n:=n) (1:ℝ≥0) uInit score hs clock
    simp only [NNReal.coe_one] at hfull
    refine hfull.trans ?_
    exact congrArg (fun rows => rejectionEndpointLaw start rows k) (funext fun j => funext fun y =>
      rowProgram_pi_eq_CCDR score hs (clock j) y n R)
  rw [he]
  exact actual_ccdr_chain_two_cap_KL P start (factorLaw d)
    (fun j y => implementedProposal score (clock j) y)
    (fun j y => implementedWeight score (clock j) y)
    (fun j y => physicalFORSWeight_measurable 1 _ _ score hs _ _)
    (fun j y x z => physicalFORSWeight_mem 1 _ _ (by norm_num) score _ _ x z)
    (fun _ => id) k ε hε hε1
    (fun j => measurable_uncutPhysicalFORSRow score hs (clock j))
    (fun j => measurable_cappedPhysicalFORSRow score hs (clock j) n R) hK

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
