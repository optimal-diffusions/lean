import SqrtDiffusion.Algorithm.V3CorrectorExactScore
import SqrtDiffusion.Algorithm.V3CorrectorExactEmbed
import SqrtDiffusion.Algorithm.V3CorrectorClaimAMain

/-!
# Claim A (`prop:corrector`) against the exact reverse diffusion

`corrector_claimA_exact`: the squared Hellinger distance between the law of the corrector's output (the literal
output of the typed one-coin subdivision sampler, returned to the physical coordinates) and the exact transition
law of the reverse diffusion with strength `η` from `(s, z)` is bounded as in `eq:local-error`.

Compared with `corrector_claimA'`, the hypothesis `hlim` is proved (`tendsto_tv_exactBaselineLaw`: non-explosion
of the exact clipped corrector states by the Grönwall inequality and the linear growth of the posterior mean,
and pathwise identification with the constructed reverse path `Diffusion.reverseSolutionPath` by the uniqueness
theorem for the forced reverse equation), the limit is identified with the exact reverse diffusion
(`exactBaselineLaw`), and the score error integral is expressed in the physical time along the exact diffusion
(`scoreErrorIntegral_eq_physical`).
-/

set_option linter.unusedSectionVars false

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory ProbabilityTheory Set ScoreProgram Filter
open scoped Topology
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Diffusion.ProgressiveAverage
open SqrtDiffusion.Simulation.OneCoin

universe u v
variable {ι : Type u} [Fintype ι]
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta R : ℝ)
variable {H : Type v} [MeasurableSpace H]
variable (z m : H → EuclideanSpace ℝ ι) (stored : H → CorrectorStored J ι)
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0 ≤ D)
variable (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
variable (heta : 0 < eta) (hh : 0 ≤ h) (hR : 0 ≤ R)
variable (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored)

/-- The corrector output in the physical coordinates: the guiding trajectory at the final time plus the damped
baseline value. -/
def retardedReturn (zl ml : EuclideanSpace ℝ ι) (storedl : CorrectorStored J ι)
    (y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  correctorGuide hJ s h eta zl ml storedl (s + h) + Real.exp (-eta * h) • y

/-- The exact transition law of the reverse diffusion with strength `η` on `[s, s+h]` from the starting point
`z(ℓ)` at time `s`, with the label `ℓ ~ μ` retained: the joint law of `(ℓ, X_{s+h})`. -/
def exactEndpointLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    Measure (H × EuclideanSpace ℝ ι) :=
  (μ.prod (vectorPathLaw hh ι)).map
    (fun p => (p.1, exactPhysicalPath s h eta prior hD hmom heta hab (z p.1) p.2 ⟨h, hh, le_rfl⟩))

instance instIsProbabilityMeasureExactEndpointLaw (hab : s ≤ s + h) (μ : Measure H) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (exactEndpointLaw s h eta z prior hD hmom heta hh hab μ) := by
  unfold exactEndpointLaw
  infer_instance


include heta in
/-- The baseline endpoint value returns to the physical endpoint value. -/
theorem retardedReturn_baseline_endpoint (ℓ : H) (Zp : VectorPath 0 h ι) :
    retardedReturn hJ s h eta (z ℓ) (m ℓ) (stored ℓ)
      (Real.sqrt (2 * eta) • (baselinePath hJ s h eta z m stored heta hh ℓ Zp)
        ⟨correctorClock eta h, correctorClock_nonneg heta hh, le_rfl⟩) = Zp ⟨h, hh, le_rfl⟩ := by
  have hnode : clockInverseNode h eta hh ⟨correctorClock eta h, correctorClock_nonneg heta hh, le_rfl⟩ =
      ⟨h, hh, le_rfl⟩ := by
    apply Subtype.ext
    rw [clockInverseNode_val h eta heta hh, correctorInverseClock_clock heta]
  have hs : Real.sqrt (2 * eta) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  unfold retardedReturn
  change correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + h) + Real.exp (-eta * h) •
    (Real.sqrt (2 * eta) • ((Real.sqrt (2 * eta))⁻¹ • (Real.exp (eta * (clockInverseNode h eta hh
      ⟨correctorClock eta h, correctorClock_nonneg heta hh, le_rfl⟩ : ℝ)) •
      (Zp (clockInverseNode h eta hh ⟨correctorClock eta h, correctorClock_nonneg heta hh, le_rfl⟩) -
        correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + (clockInverseNode h eta hh
          ⟨correctorClock eta h, correctorClock_nonneg heta hh, le_rfl⟩ : ℝ)))))) = _
  rw [hnode]
  have hex : Real.exp (-eta * h) * Real.exp (eta * h) = 1 := by rw [← Real.exp_add]; simp
  have hsc : Real.exp (-eta * h) * (Real.sqrt (2 * eta) * ((Real.sqrt (2 * eta))⁻¹ * Real.exp (eta * h))) = 1 := by
    calc _ = (Real.sqrt (2 * eta) * (Real.sqrt (2 * eta))⁻¹) * (Real.exp (-eta * h) * Real.exp (eta * h)) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hs, hex, one_mul]
  have e1 : Real.exp (-eta * h) • (Real.sqrt (2 * eta) • ((Real.sqrt (2 * eta))⁻¹ • (Real.exp (eta * h) •
      (Zp ⟨h, hh, le_rfl⟩ - correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + h))))) =
      Zp ⟨h, hh, le_rfl⟩ - correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + h) := by
    calc _ = (Real.exp (-eta * h) * (Real.sqrt (2 * eta) * ((Real.sqrt (2 * eta))⁻¹ * Real.exp (eta * h)))) •
        (Zp ⟨h, hh, le_rfl⟩ - correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + h)) := by simp only [smul_smul]
      _ = _ := by rw [hsc, one_smul]
  exact (congrArg (fun x => correctorGuide hJ s h eta (z ℓ) (m ℓ) (stored ℓ) (s + h) + x) e1).trans (by abel)

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
