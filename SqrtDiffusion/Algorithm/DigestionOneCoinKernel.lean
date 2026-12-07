import SqrtDiffusion.Algorithm.DigestionScoreProgram
import SqrtDiffusion.Simulation.PhysicalBlock.ProgramLaw

/-!
# Borel same-row endpoint of the literal E.2 corrector

Reuse the existing physical subdivision measurability only with one block
and recenter at the actual guide value at zero. The old generic subdivision
order/cap is not used by Algorithm 6.2.
-/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Simulation.PhysicalTime

namespace SqrtDiffusion.Algorithm.Digestion

variable {L : Type} [MeasurableSpace L] {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Seeds" => SqrtDiffusion.Simulation.OneCoin.Seed

theorem measurable_oneCoinEndpoint (n : ℕ)
    (drift : L → ℝ → V → ScoreProgram (Fin d) V)
    (score : ℝ → V → V) (η α h : ℝ) (gamma : L → ℝ → V)
    (hf : Measurable (fun p : (L × ℝ) × V => (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2)) :
    Measurable (fun v : L × Seeds d n =>
      (run score (executeOracle d n (drift v.1) η α h (gamma v.1) v.2)).1.2.1) := by
  have hx : Measurable (fun l => gamma l 0) :=
    hg.comp (measurable_id.prodMk measurable_const)
  have he := SqrtDiffusion.Simulation.PhysicalBlock.measurable_equalBlocksProgram_endpoint
    d n 1 drift score η α h gamma hf hg (fun l => gamma l 0) hx
  have hseed : Measurable (fun v : L × Seeds d n => fun _ : Fin 1 => v.2) :=
    Measurable.of_eval (fun _ => measurable_snd)
  have hpre := he.comp (measurable_fst.prodMk hseed)
  have hfun : (fun v : L × Seeds d n =>
      (run score (executeOracle d n (drift v.1) η α h (gamma v.1) v.2)).1.2.1) =
      (fun v : L × Seeds d n =>
      (run score (equalBlocksProgram d n 1 (drift v.1) η α h (gamma v.1)
        (gamma v.1 0) (fun _ => v.2))).1.1) := by
    funext v
    have hG : blockGuide d α (gamma v.1) 0 (gamma v.1 0) = gamma v.1 := by
      funext u
      simp [blockGuide]
    simp [equalBlocksProgram_one,hG,run_map]
  rw [hfun]
  exact hpre

end SqrtDiffusion.Algorithm.Digestion
