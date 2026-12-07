import SqrtDiffusion.Posterior.DirectComputedHull.Covariance
import SqrtDiffusion.ExpG.Parameters.CoarseTrajectoryScale
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheControl
import SqrtDiffusion.ExpG.Posterior.DirectComputedCacheHolomorphic
import SqrtDiffusion.ExpG.Posterior.DirectComputedHull.Bounds
import SqrtDiffusion.ExpG.Posterior.RetainedTrajectory.CCControl
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.HullL2Budget
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.PositiveTested
import SqrtDiffusion.ExpG.Posterior.TrajectoryNeighborhood.SharpCommonBudget

/-!
# Complex covariance and real-time posterior of the direct computed candidate (T5 item 3, part 7)

The continuation of the posterior covariance `C_u(Z_u)` along the computed candidate
(`directComputedCovarianceField`, with the genuine channel scaling `v_u²`), its holomorphy on the derived open set,
its identification with the complex Euler-tilt covariance at `(u - s, directComputedDisplacement)`, the bound
`|C_u(Z_u)|_F ≤ 632 L` on `E_ρ(I_q)`, the `L²` bound of `Ĥ_u - 1` on the ellipse, and the real restrictions at
`t ∈ I_q`: `C_t = C_t(Z^P(t))` and `ν_{t,Z^P(t)} = Re Ĥ_t · ν_{s,z}`.
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.RhoJ.ExpG

open SqrtDiffusion.Posterior
variable {ϑ : ℝ}
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section Defs

variable (J : ℕ) (s h Cstar ρ : ℝ) (z mhat : EuclideanSpace ℝ ι)
  (d : Fin J → Fin J → EuclideanSpace ℝ ι) (q : Fin J)

end Defs

/-! ### Second moments -/

section Second

variable {κ : Type*} [Fintype κ]
variable (s : ℝ) (z r : EuclideanSpace ℝ ι) (u : κ → ℝ) (x : κ → EuclideanSpace ℝ ι)

end Second


/-! ### The covariance and the likelihood on the filled ellipse -/

section Ellipse

open Predictor

variable {J : ℕ} {s h Cstar ρ : ℝ} {z mhat : EuclideanSpace ℝ ι}
  {d : Fin J → Fin J → EuclideanSpace ℝ ι} {L D Q δ Ec : ℝ}
variable (hJ : J ≠ 0) (q : Fin J)
variable (hh : 0 < h) (h3 : 3 * h ≤ Real.log 2) (hρ : 1 ≤ ρ) (hρ' : ρ ≤ 21 / 20) (hC : 32 ≤ Cstar)
variable (hT : PositiveTrajectoryTested ϑ prior s z (hullTestedTime s h)
  (directComputedAuxPoint J h Cstar ρ z mhat d) L D Q δ)
variable (hmhat : ‖mhat - Channel.posteriorMean prior s z‖ ≤ Ec)
variable (hc : 64 * (34 * h ^ 2) * (retainedTrajCCBudget ϑ L D Q δ Ec +
  Real.log (16 / (((4*ϑ/15)) * min 1 L))) ≤ (4*ϑ/15))

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- Exact `v²` covariance scaling of the continuation: on `E_ρ(I_q)` it is `v_u²` times the complex bilinear
centered second moment of the likelihood `Ĥ_u`, with all integrability and centering hypotheses
discharged. -/
theorem directComputedCovarianceField_eq_centered {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    directComputedCovarianceField prior J s h Cstar ρ z mhat d q u =
      fun p r => Complex.exp (u - (s : ℂ)) ^ 2 *
        complexCenteredSecondMoment (Channel.posterior prior s z)
          (retainedTrajCCLikelihood prior s z (z - mhat) (hullTestedTime s h)
            (directComputedAuxPoint J h Cstar ρ z mhat d)
            (hullWeightsAt J s h Cstar ρ q u)
            (Predictor.hullEulerOffset s h u))
          (Channel.posteriorFluctuation prior s z) p r := by
  obtain ⟨-, hς, -, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hc hu
  have ha := panelEllipse_subset_directComputedOpen prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hmhat hc hu
  change directComputedCoeff J s h Cstar ρ q u ∈ retainedTrajCCDom prior s z (z - mhat) _ _ _ at ha
  rw [directComputedCoeff_eq hς] at ha
  have hexp := directComputed_start_integrable prior s z mhat hT.theta_pos.le hT.exp_start
  have hcontrol := retainedTrajCC_hull_control hT hmhat hσ hc'
  funext p r
  unfold directComputedCovarianceField directComputedMeanOffset
  rw [directComputedCoeff_eq hς]
  congr 1
  have hiH := (memLp_of_memLp_sub_one hcontrol.2.1.1).integrable (by norm_num)
  have hmm : AEStronglyMeasurable (fun y => realEuclideanComplexification
      (Channel.posteriorFluctuation prior s z y)) (Channel.posterior prior s z) :=
    realEuclideanComplexification.continuous.comp_aestronglyMeasurable
      (measurable_posteriorFluctuation (prior := prior) s z).aestronglyMeasurable
  have hiV := (retainedTrajCCMoment_eq_integral prior s z (z - mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d) hexp hmm
    (fun y => by simpa only [LinearIsometry.norm_map] using
      norm_fluctuation_le_one_add_eulerTiltStatistic prior s z (z - mhat) y) ha.1).1
  have hfirst (k : ι) : Integrable (fun y => retainedTrajCCLikelihood prior s z (z - mhat)
      (hullTestedTime s h) (directComputedAuxPoint J h Cstar ρ z mhat d)
      (hullWeightsAt J s h Cstar ρ q u)
      (Predictor.hullEulerOffset s h u) y *
      (Channel.posteriorFluctuation prior s z y k : ℂ)) (Channel.posterior prior s z) := by
    exact (EuclideanSpace.proj (𝕜 := ℂ) k).integrable_comp hiV
  have hsecond (k l : ι) := (directComputedMoment_second prior s z (z - mhat) (hullTestedTime s h)
    (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 k l).1
  rw [(directComputedMoment_second prior s z (z - mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 p r).2,
    retainedTrajCCMoment_apply prior s z (z - mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 p,
    retainedTrajCCMoment_apply prior s z (z - mhat) (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z mhat d) hexp ha.1 r]
  exact (complexCenteredSecondMoment_eq_sub_rank_one _ _ hiH hfirst hsecond hcontrol.1.1 p r).symm

include hJ hh h3 hρ hρ' hC hT hmhat hc in
/-- **`|C_u(Z_u)|_F ≤ 632 L` on the filled ellipse**, along the computed candidate (dimension-free,
complex bilinear covariance). -/
theorem directComputedCovarianceField_norm_le {u : ℂ}
    (hu : u ∈ panelEllipse (directCoarseEndpoint J s h q.castSucc)
      (directCoarseEndpoint J s h q.succ) ρ) :
    complexFrobeniusNorm (directComputedCovarianceField prior J s h Cstar ρ z mhat d q u) ≤ 632 * L := by
  obtain ⟨-, -, -, hσ⟩ := hullCoefficients_on_ellipse hJ s hh h3 hρ hρ' hC q hu
  have hc' := directComputed_point_tilt_small prior J s h Cstar ρ z mhat d q hJ hh h3 hC hρ hρ' hT hc hu
  have hb := (retainedTrajCC_hull_control hT hmhat hσ hc').2.2.2.1.1
  have hv := directComputed_scale_le_two q hh h3 hρ hρ' hu
  have hv2 : ‖Complex.exp (u - (s : ℂ)) ^ 2‖ ≤ 4 := by
    rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp (u - (s : ℂ)))]
  rw [directComputedCovarianceField_eq_centered prior hJ q hh h3 hρ hρ' hC hT hmhat hc hu,
    complexFrobeniusNorm_const_mul]
  exact (mul_le_mul hv2 hb (Real.sqrt_nonneg _) (by norm_num)).trans_eq (by ring)

end Ellipse

/-! ### Real times -/

section Real

variable {J : ℕ} {s h Cstar ρ : ℝ}
variable {z mhat : EuclideanSpace ℝ ι} {d : Fin J → Fin J → EuclideanSpace ℝ ι} {q : Fin J}
variable {t : ℝ}

end Real

end SqrtDiffusion.RhoJ.ExpG

