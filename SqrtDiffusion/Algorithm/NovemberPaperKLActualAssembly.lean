import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLPaid
import SqrtDiffusion.Algorithm.NovemberCappedRejectionForwardKLQueryScale
import SqrtDiffusion.Algorithm.NovemberPaperKLHardBudget

/-! The exact manuscript augmentation at the explicitly chosen finite
fallback budget. The only unclosed analytic input is the forward KL of
the precise uncut FORS chain, not of an arbitrary hypothetical supplier. -/
noncomputable section
open MeasureTheory Set InformationTheory
open SqrtDiffusion.Diffusion SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Simulation
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
namespace SqrtDiffusion.NovemberGridPadding.SinglePath

namespace CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem measurable_paidFiniteFORS_value {k R n : ℕ}
    (B uInit : ℝ) (clock : ℕ → ℝ × ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w : FullTape d k R n =>
      (ScoreProgram.run score (paidFiniteFORS B uInit (fun i => clock i.val) w)).1) := by
  let f := fun i => paidFiniteRowValue (R:=R) (n:=n) B score (clock i)
  have hf (i : ℕ) : Measurable (Function.uncurry (f i)) :=
    measurable_tape_row B (clock i).1 (clock i).2 score hs
  have H := measurable_timedTapeRead f hf k 0
  have he (w : FullTape d k R n) :
      (ScoreProgram.run score (paidFiniteFORS B uInit (fun i => clock i.val) w)).1 =
        timedTapeRead f k 0 (Oracle.noiseScale uInit • w.1) w.2 := by
    simpa only [Nat.zero_add,paidFiniteFORS,f] using
      fullProgram_reads_timedTape B score clock k 0 (Oracle.noiseScale uInit • w.1) w.2
  simp_rw [he]
  exact H.comp (((measurable_const_smul (Oracle.noiseScale uInit)).comp measurable_fst).prodMk measurable_snd)

end CappedFORS

namespace PaperPhysicalInput
open CappedFORS
variable {d : ℕ} (X : PaperPhysicalInput d)
local notation "V" => EuclideanSpace ℝ (Fin d)

def paperFORSCount (C : ℝ) : ℕ := X.forsCount (C*(X.ds+X.L)*X.L)

def paperFORSClock (C : ℝ) (i : ℕ) : ℝ × ℝ :=
  let k := X.paperFORSCount C
  (X.forsClock k (k-i),X.forsClock k (k-i-1))

def paperFORSInner (C : ℝ) : ℕ := CCDR.innerQueryCutoff
  (rejectionRowTolerance (X.paperFORSCount C) (X.ξ^2/2))

def paperFORSOuter (C : ℝ) : ℕ := finiteRejectionAttemptCap
  (X.paperFORSCount C) (X.ξ^2/2) (Real.exp (-2)/2)

abbrev PaperFORSTape (C : ℝ) :=
  FullTape d (X.paperFORSCount C) (X.paperFORSOuter C) (X.paperFORSInner C)

def paperFORSLaw (C : ℝ) : Measure (X.PaperFORSTape C) :=
  fullTapeLaw d (X.paperFORSCount C) (X.paperFORSOuter C) (X.paperFORSInner C) 1

instance (C : ℝ) : IsProbabilityMeasure (X.paperFORSLaw C) := by
  unfold paperFORSLaw
  infer_instance

def paperFORSProgram (C : ℝ) (w : X.PaperFORSTape C) : ScoreProgram (Fin d) V :=
  paidFiniteFORS 1 X.a (fun i => X.paperFORSClock C i.val) w

def paperFORSUncut (C : ℝ) (score : ℝ → V → V) : Measure V :=
  uncutPhysicalFORSEndpoint score X.a (X.paperFORSClock C) (X.paperFORSCount C)

theorem paperFORSProgram_value_measurable (C : ℝ) (score : ℝ → V → V)
    (hs : Measurable (Function.uncurry score)) :
    Measurable (fun w => (ScoreProgram.run score (X.paperFORSProgram C w)).1) :=
  measurable_paidFiniteFORS_value _ _ _ _ hs

theorem paperFORSProgram_count (C : ℝ) (hC : 1≤C) (score : ℝ → V → V) (w : X.PaperFORSTape C) :
    ((ScoreProgram.run score (X.paperFORSProgram C w)).2.length : ℝ) ≤
      hardQueryCoeff C (Real.exp (-2))*(X.ds*X.L^4+X.L^5) :=
  paidFiniteFORS_replies_hard_query_shape X hC (Real.exp_pos (-2))
    _ _ w _ _ (ScoreProgram.run_replies score _)

theorem paperFORSProgram_cap_KL (C : ℝ) (score : ℝ → V → V) (hs : Measurable (Function.uncurry score))
    (prior : Measure V) [IsProbabilityMeasure prior]
    (hFin : klDiv (gaussianVarianceTarget prior X.δ) (X.paperFORSUncut C score) ≠ ∞) :
    let F := (X.paperFORSLaw C).map (fun w => (ScoreProgram.run score (X.paperFORSProgram C w)).1)
    klDiv (gaussianVarianceTarget prior X.δ) F ≠ ∞ ∧
      (klDiv (gaussianVarianceTarget prior X.δ) F).toReal ≤
        (klDiv (gaussianVarianceTarget prior X.δ) (X.paperFORSUncut C score)).toReal+X.ξ^2 := by
  intro F
  have hξ0 : 0 < X.ξ^2 := sq_pos_of_pos X.xiPos
  have hξ1 : X.ξ^2 ≤ 1 := by
    have hx := X.xiLt
    nlinarith only [hx,X.xiPos,mul_nonneg X.xiPos.le (sub_nonneg.mpr hx.le)]
  exact paidFiniteFORS_forwardKL_vs_uncut _ score hs X.a (X.paperFORSClock C)
    (X.paperFORSCount C) (X.ξ^2) hξ0 hξ1 hFin

end PaperPhysicalInput
end SqrtDiffusion.NovemberGridPadding.SinglePath
