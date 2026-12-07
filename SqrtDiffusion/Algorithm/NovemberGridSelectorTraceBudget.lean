import SqrtDiffusion.Algorithm.NovemberGridSelectorCacheBudget
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Good-start trace receiver for the manuscript's probe precision. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal RealInnerProductSpace
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem trace_eq_fluctuation_integral (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) :
    Matrix.trace (Posterior.channelCovarianceMatrix prior s z) =
      ∫ x, ‖Channel.posteriorFluctuation prior s z x‖ ^ 2 ∂Channel.posterior prior s z := by
  symm
  rw [Channel.integral_posteriorFluctuation_norm_sq]
  change LinearMap.trace ℝ E (Channel.posteriorCovariance prior s z).toLinearMap = _
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun ι ℝ)]
  change (∑ i, ⟪EuclideanSpace.basisFun ι ℝ i, Channel.posteriorCovariance prior s z
    (EuclideanSpace.basisFun ι ℝ i)⟫) =
    ∑ i, ⟪Channel.posteriorCovariance prior s z (EuclideanSpace.basisFun ι ℝ i),
      EuclideanSpace.basisFun ι ℝ i⟫
  exact Finset.sum_congr rfl (fun i _ => real_inner_comm _ _)

theorem trace_le_of_fluctuationExpMoment (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z : E) {θ D : ℝ} (hθ : 0 < θ)
    (hi : Integrable (fun x => Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2))
      (Channel.posterior prior s z))
    (hD : (∫ x, Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2)
      ∂Channel.posterior prior s z) ≤ Real.exp D) :
    Matrix.trace (Posterior.channelCovarianceMatrix prior s z) ≤ D / θ := by
  rw [trace_eq_fluctuation_integral]
  have hI := ((Channel.memLp_posteriorFluctuation prior s z 2).integrable_norm_pow').const_mul θ
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun _ => mem_univ _)) hI hi
  rw [integral_const_mul] at hj
  exact (le_div_iff₀ hθ).2 (by linarith [Real.exp_le_exp.mp (hj.trans hD)])

/-- The extra nonnegative residual term in the full posterior statistic
can be dropped before the Jensen trace estimate. -/
theorem fluctuationExpMoment_of_full (prior : Measure E) [IsProbabilityMeasure prior]
    (s : ℝ) (z r : E) (θ D : ℝ) (hθ : 0 ≤ θ)
    (hi : Integrable (fun x => Real.exp (θ *
      (‖Channel.posteriorFluctuation prior s z x‖ ^ 2 +
       |⟪r, Channel.posteriorFluctuation prior s z x⟫|))) (Channel.posterior prior s z))
    (hD : (∫ x, Real.exp (θ *
      (‖Channel.posteriorFluctuation prior s z x‖ ^ 2 +
       |⟪r, Channel.posteriorFluctuation prior s z x⟫|))
      ∂Channel.posterior prior s z) ≤ Real.exp D) :
    Integrable (fun x => Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2))
      (Channel.posterior prior s z) ∧
      (∫ x, Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2)
        ∂Channel.posterior prior s z) ≤ Real.exp D := by
  have hle (x : E) : Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2) ≤
      Real.exp (θ * (‖Channel.posteriorFluctuation prior s z x‖ ^ 2 +
        |⟪r, Channel.posteriorFluctuation prior s z x⟫|)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (abs_nonneg _)) hθ)
  have hmeas : Measurable (fun x : E =>
      Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2)) := by
    unfold Channel.posteriorFluctuation
    fun_prop
  have hs := hi.mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      using hle x))
  exact ⟨hs, (integral_mono hs hi hle).trans hD⟩

theorem scaledTrace_le_of_capacity (H η d σh cs B tr : ℝ)
    (hH : 0 ≤ H) (hη : 0 < η) (hd : 0 < d) (hcs : 0 ≤ cs)
    (hB : 0 ≤ B) (hcap : H ≤ 4*σh / max (η*d) (Real.sqrt d))
    (htr : tr ≤ B*d) :
    (cs*η*H)*tr ≤ 4*cs*σh*B := by
  have hpos : 0 < η*d := mul_pos hη hd
  have hcap' := (le_div_iff₀ (hpos.trans_le (le_max_left _ _))).mp hcap
  have hHd : H*(η*d) ≤ 4*σh :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hH).trans hcap'
  calc
    _ ≤ (cs*η*H)*(B*d) := mul_le_mul_of_nonneg_left htr (by positivity)
    _ = (cs*B)*(H*(η*d)) := by ring
    _ ≤ (cs*B)*(4*σh) := mul_le_mul_of_nonneg_left hHd (mul_nonneg hcs hB)
    _ = _ := by ring

/-- Both normalized local budgets fed to the actual shifted learned bank.
The start measure may already have been restricted to the good-start event. -/
theorem retainedActualBank_errorL2_of_goodStart {q : ℕ} (hq : 0 < q)
    (M : Measure E) [IsFiniteMeasure M] (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle)
    (s H η d σh cs cCov L c θ B : ℝ)
    (hH : 0 < H) (hη : 0 < η) (hd : 0 < d) (hσh : 0 ≤ σh) (hcs : 0 < cs)
    (hcCov : 0 ≤ cCov) (hL : 0 < L) (hc : 0 < c) (hθ : 0 < θ) (hB : 0 ≤ B)
    (hcap : H ≤ 4*σh / max (η*d) (Real.sqrt d))
    (hbudget : (4*cCov*(cs*η)*σh)^2 * L ≤ c)
    (hcache : ∀ᵐ z ∂M, ‖cachedMean oracle s z - Channel.posteriorMean prior s z‖
      ≤ cCov * Real.sqrt ((cs*η)*H) * (4*σh/H))
    (hmoment : ∀ᵐ z ∂M,
      Integrable (fun x => Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2))
        (Channel.posterior prior s z) ∧
        (∫ x, Real.exp (θ * ‖Channel.posteriorFluctuation prior s z x‖ ^ 2)
          ∂Channel.posterior prior s z) ≤ Real.exp (θ*(B*d)))
    (hM : M ≤ Channel.outputLaw prior s) (ε₂ : ℝ≥0∞)
    (herr : ∫⁻ z, learnedErrorSq prior oracle
      (s + Real.log (Oracle.queryScale ((cs*η)*H))) z
      ∂Channel.outputLaw prior (s + Real.log (Oracle.queryScale ((cs*η)*H))) ≤ ε₂) :
    let a := (cs*η)*H
    let t := s + Real.log (Oracle.queryScale a)
    ∫⁻ p in {p : E × (Fin q → E) | ∀ j, (p.1,p.2 j) ∈ actualRetention prior oracle s a},
      ((q : ℝ≥0∞)⁻¹ * ∑ j : Fin q, learnedErrorSq prior oracle t
        (actualQuery oracle s a (p.1,p.2 j))) ∂M.prod (probeLaw q) ≤
        ENNReal.ofReal (Real.exp (1 + c/(2*L) + (4*cs*σh*B)/2)) * ε₂ := by
  dsimp only
  apply retainedActualBank_errorL2 hq M prior s ((cs*η)*H) L c (4*cs*σh*B)
    (by positivity) hL hc (by positivity) oracle ho _ _ hM ε₂ herr
  · filter_upwards [hcache] with z hz
    exact (cacheTolerance_shiftSq prior oracle s H (cs*η) σh cCov hH
      (by positivity) hσh hcCov z hz).trans ((le_div_iff₀ hL).mpr hbudget)
  · filter_upwards [hmoment] with z hz
    apply scaledTrace_le_of_capacity H η d σh cs B _ hH.le hη hd hcs.le hB hcap
    have ht := trace_le_of_fluctuationExpMoment prior s z hθ hz.1 hz.2
    rw [mul_div_cancel_left₀ _ hθ.ne'] at ht
    exact ht

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
