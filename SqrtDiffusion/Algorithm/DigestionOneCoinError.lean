import SqrtDiffusion.Algorithm.DigestionOneCoinKernel
import SqrtDiffusion.Algorithm.V3GeneralPhysicalProgramLaw

/-!
# Actual single-coin error receiver for Appendix E.2

The base theorem is applied at one physical block, not its prespecified
multi-block schedule. The implementation uses the same raw score tree and
the same one-coin seed distribution. It compares to the actual clipped
Girsanov path endpoint; source-to-clipped or selected-step error is separate.
-/
noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3General
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime

namespace SqrtDiffusion.Algorithm.Digestion

variable {L : Type} [MeasurableSpace L] {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => SqrtDiffusion.Simulation.OneCoin.Seed
local notation "seedLaw" => SqrtDiffusion.Simulation.OneCoin.seedLaw
local notation "subdivisionSeedLaw" => SqrtDiffusion.Simulation.OneCoin.subdivisionSeedLaw

theorem singleBlock_endpoint_law (n : ℕ)
    (drift : L → ℝ → V → ScoreProgram (Fin d) V)
    (score : ℝ → V → V) (η α h : ℝ) (gamma : L → ℝ → V)
    (hf : Measurable (fun p : (L × ℝ) × V => (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2)) (μ : Measure L) [SFinite μ] :
    ((μ.prod (subdivisionSeedLaw d n 1)).map (fun v =>
      (run score (equalBlocksProgram d n 1 (drift v.1)
        η α h (gamma v.1) (gamma v.1 0) v.2)).1.1)) =
    ((μ.prod (seedLaw d n)).map (fun v =>
      (run score (executeOracle d n (drift v.1)
        η α h (gamma v.1) v.2)).1.2.1)) := by
  let read := fun v : L × Seed d n =>
    (run score (executeOracle d n (drift v.1) η α h (gamma v.1) v.2)).1.2.1
  let extract := fun v : L × (Fin 1 → Seed d n) => (v.1,v.2 0)
  have hmp : MeasurePreserving extract (μ.prod (subdivisionSeedLaw d n 1))
      (μ.prod (seedLaw d n)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval
      (fun _ : Fin 1 => seedLaw d n) 0)
  have hread : Measurable read := measurable_oneCoinEndpoint n drift score η α h gamma hf hg
  rw [← hmp.map_eq, Measure.map_map hread hmp.measurable]
  congr 1
  funext v
  have hG : blockGuide d α (gamma v.1) 0 (gamma v.1 0) = gamma v.1 := by
    funext u
    simp [blockGuide]
  simp [read,extract,equalBlocksProgram_one,hG,run_map]

variable [StandardBorelSpace L] [Nonempty L]

theorem singleCoin_renyi_of_digest_budget (n : ℕ) (hn : 1 ≤ n)
    (drift : L → ℝ → V → ScoreProgram (Fin d) V)
    (score : ℝ → V → V) (η α h R : ℝ) (gamma : L → ℝ → V)
    (hη : 0 < η) (hα : 0 ≤ α) (hh : 0 < h) (hR : 0 ≤ R)
    (hf : Measurable (fun p : (L × ℝ) × V => (run score (drift p.1.1 p.1.2 p.2)).1))
    (hg : Measurable (fun p : L × ℝ => gamma p.1 p.2))
    (hfb : ∀ l u x, u ∈ Icc 0 h → ‖(run score (drift l u x)).1‖ ≤ R)
    (μ : Measure L) [IsProbabilityMeasure μ]
    (hbudget : R^2*h/η*((n:ℝ)+1) ≤ 1/128) :
    let f := fun l u x => (run score (drift l u x)).1
    let Q := genTilt η (bdClock α h) R (reducedDrift α h gamma f)
      (bdClock_nonneg hα hh.le) hR (measurable_reducedDrift α h gamma f hg hf)
      (norm_reducedDrift_le hα hR gamma f hfb) μ
    let P := Q.map (fun v => PhysicalBlock.bdPhysState hα hh.le le_rfl gamma η v h)
    let S := ((μ.prod (seedLaw d n)).map (fun v =>
      (run score (executeOracle d n (drift v.1) η α h (gamma v.1) v.2)).1.2.1))
    P ≪ S ∧ Integrable (fun y => ((P.rnDeriv S y).toReal)^2) S ∧
      Real.log (∫ y, ((P.rnDeriv S y).toReal)^2 ∂S) ≤
        8*(1/4:ℝ)^n+8*(2:ℝ)^(-(2*((n:ℝ)+1))-2) := by
  intro f Q P S
  let p := 2*((n:ℝ)+1)
  have hp : 2 ≤ p := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    dsimp [p]
    linarith
  have hq : 0 ≤ R^2*h/η := by positivity
  have hb1 : R^2*(h/((1:ℕ):ℝ))/η*p ≤ 1/50 := by
    simp only [Nat.cast_one,div_one,p]
    nlinarith only [hbudget]
  have hb2 : 2*R^2*(h/((1:ℕ):ℝ))/η ≤ 1/128 := by
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    simp only [Nat.cast_one,div_one]
    have hmul := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ (n:ℝ)+1 by linarith) hq
    calc
      _ = (R^2*h/η)*2 := by ring
      _ ≤ _ := hmul.trans hbudget
  have H := physicalGridProgram_endpoint_renyi_bound η α h R gamma drift score
    hη hα hh.le hR hg hf hfb μ hh 1 Nat.one_pos p hp hb1 hb2 n
  dsimp only at H
  rw [singleBlock_endpoint_law n drift score η α h gamma hf hg μ] at H
  simpa only [Nat.cast_one,one_mul] using H

end SqrtDiffusion.Algorithm.Digestion
