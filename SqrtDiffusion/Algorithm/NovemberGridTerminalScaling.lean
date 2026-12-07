import SqrtDiffusion.Algorithm.NovemberGridExactRealization
import SqrtDiffusion.Channel.ObservationTransport

/-! Physical Gaussian target of the exact finite-grid comparison.
Use the existing normalized-to-data Gaussian-channel transport, then
specialize the already proved single-path terminal identity. -/

open MeasureTheory ProbabilityTheory
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.SinglePath

universe u
variable {ι A Ξ : Type u} [Fintype ι] [MeasurableSpace A] [MeasurableSpace Ξ]
local notation "E" => EuclideanSpace ℝ ι

/-- At the manuscript terminal time, the unnormalizing factor is exactly
the square root of the final noise variance. -/
theorem exp_neg_terminalTime {δ : ℝ} (hδ : 0 < δ) :
    Real.exp (-(-Real.log δ / 2)) = Real.sqrt δ := by
  rw [show -(-Real.log δ / 2) = Real.log δ / 2 by ring,
    ← Real.log_sqrt hδ.le, Real.exp_log (Real.sqrt_pos.2 hδ)]

/-- Physical law `π_δ`, as the pushforward of the independent data and
standard Gaussian under addition of noise with standard deviation √δ. -/
def gaussianVarianceTarget (prior : Measure E) (δ : ℝ) : Measure E :=
  (prior.prod (stdGaussian E)).map (fun p => p.1 + Real.sqrt δ • p.2)

theorem outputLaw_terminalTime_rescale (prior : Measure E) {δ : ℝ} (hδ : 0 < δ) :
    (Channel.outputLaw prior (-Real.log δ / 2)).map (fun z => Real.sqrt δ • z) =
      gaussianVarianceTarget prior δ := by
  have h := (Channel.dataNoiseOutputLaw_eq_map prior (-Real.log δ / 2)).symm
  change (Channel.outputLaw prior (-Real.log δ / 2)).map
      (fun z => Real.exp (-(-Real.log δ / 2)) • z) =
    (prior.prod (stdGaussian E)).map
      (fun p => p.1 + Real.exp (-(-Real.log δ / 2)) • p.2) at h
  rw [exp_neg_terminalTime hδ] at h
  exact h

/-- The terminal slot of the positive-length uniform grid is exactly the
physical end time, not an integer rounding of that time. -/
theorem physicalTime_terminal_uniform {N : ℕ} (hN : 0 < N) (uMin uMax : ℝ) :
    physicalTime uMin ((uMax - uMin) / (N : ℝ)) (terminal N) = uMax := by
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  change uMin + (N : ℝ) * ((uMax - uMin) / (N : ℝ)) = uMax
  calc
    _ = uMin + (uMax - uMin) := by
      rw [← mul_div_assoc, mul_comm (N : ℝ) (uMax - uMin), mul_div_cancel_right₀ _ hNreal]
    _ = _ := by ring

/-- Exact padded comparison target in the manuscript's physical normalization.
The only analytic marginal required here is the terminal deterministic-time
Gaussian-channel law of the supplied single grid path. -/
theorem exactLaw_terminal_gaussianVarianceTarget {N J : ℕ}
    (D : State N E × Ξ → Draw J A) (pad : Draw J A)
    (P : Measure (Path N E)) [IsProbabilityMeasure P]
    (T : Measure (ℕ → Ξ)) [IsProbabilityMeasure T]
    (τ : Measure Ξ) [IsProbabilityMeasure τ]
    (K : Site N × Site N → Kernel E E) [∀ b, IsMarkovKernel (K b)]
    (selector : Kernel (State N E) (Level J))
    (predictor : Kernel (State N E × Level J) A)
    [IsMarkovKernel selector] [IsMarkovKernel predictor]
    (hD : Measurable D) (hT : FreshCuts T τ) (hK : DeterministicMarkov P K)
    (hdiag : ∀ s, K (s,s) = Kernel.id)
    (hrow : ∀ x : State N E, x.1.val < N →
      τ.map (fun w => D (x,w)) = (selector ⊗ₖ predictor) x)
    {n : ℕ} (hn : N ≤ n) (prior : Measure E) {δ : ℝ} (hδ : 0 < δ)
    (hmarginal : P.map (fun x => x (terminal N)) = Channel.outputLaw prior (-Real.log δ / 2)) :
    (exactLaw selector predictor pad (pairRows K) (initialMarginal P) n).map
        (fun h => Real.sqrt δ • (stateAt n h).2) = gaussianVarianceTarget prior δ :=
  (exactLaw_terminal_output D pad hD P T τ hT K hK hdiag selector predictor hrow
    hn (fun z : E => Real.sqrt δ • z)
    ((measurable_const : Measurable (fun _ : E => Real.sqrt δ)).smul
      (measurable_id : Measurable (id : E → E)))).trans
    ((congrArg (fun μ : Measure E => μ.map (fun z : E => Real.sqrt δ • z)) hmarginal).trans
      (outputLaw_terminalTime_rescale prior hδ))

end SqrtDiffusion.NovemberGridPadding.SinglePath
