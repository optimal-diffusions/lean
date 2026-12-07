import SqrtDiffusion.Algorithm.NovemberGridSelectorBankBudget

/-! Manuscript normalization for the preselection cached mean tolerance. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem cacheTolerance_shiftSq (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (s H σa σh cCov : ℝ) (hH : 0 < H) (hσa : 0 ≤ σa)
    (hσh : 0 ≤ σh) (hcCov : 0 ≤ cCov) (z : E)
    (hz : ‖cachedMean oracle s z - Channel.posteriorMean prior s z‖
      ≤ cCov * Real.sqrt (σa*H) * (4*σh/H)) :
    ‖Oracle.estimateHistoryShift prior s (σa*H) id (fun _ : E => (0 : E))
      (cachedMean oracle s) z‖ ^ 2 ≤ (4*cCov*σa*σh)^2 := by
  have ha : 0 ≤ σa*H := mul_nonneg hσa hH.le
  have hnon : 0 ≤ cCov * Real.sqrt (σa*H) * (4*σh/H) :=
    mul_nonneg (mul_nonneg hcCov (Real.sqrt_nonneg _)) (by positivity)
  have hs : (Real.sqrt (σa*H))^2 = σa*H := Real.sq_sqrt ha
  have hcancel : (σa*H)*(4*σh/H) = 4*σa*σh := by
    field_simp [hH.ne']
  simp only [Oracle.estimateHistoryShift, Oracle.queryComparisonShift, id_eq, smul_zero,
    zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hmul := mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg (σa*H))
  have hfactor : Real.sqrt (σa*H) * (cCov * Real.sqrt (σa*H) * (4*σh/H))
      = 4*cCov*σa*σh := by
    calc
      _ = cCov * ((Real.sqrt (σa*H))^2 * (4*σh/H)) := by ring
      _ = _ := by rw [hs, hcancel]; ring
  rw [hfactor] at hmul
  exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hmul 2

theorem actualBank_not_retained_cacheTolerance {q : ℕ}
    (M : Measure E) [IsFiniteMeasure M] (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s H σa σh cCov L c : ℝ)
    (hH : 0 < H) (hσa : 0 ≤ σa) (hσh : 0 ≤ σh) (hcCov : 0 ≤ cCov)
    (hL : 0 < L) (hc : 0 < c) (hbudget : (4*cCov*σa*σh)^2 * L ≤ c)
    (hcache : ∀ᵐ z ∂M, ‖cachedMean oracle s z - Channel.posteriorMean prior s z‖
      ≤ cCov * Real.sqrt (σa*H) * (4*σh/H)) :
    (M.prod (probeLaw q)) {p : E × (Fin q → E) |
      ¬ ∀ j, (p.1,p.2 j) ∈ actualRetention prior oracle s (σa*H)}
      ≤ (q : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (-L / (2*c))) * M Set.univ) := by
  apply actualBank_not_retained_chernoff M prior oracle ho s (σa*H) L c hL hc
  filter_upwards [hcache] with z hz
  exact (cacheTolerance_shiftSq prior oracle s H σa σh cCov hH hσa hσh hcCov z hz).trans
    ((le_div_iff₀ hL).mpr hbudget)

/-- Cache failure is charged once, under the actual start measure. -/
theorem cacheFailure_le_l2
    (M : Measure E) [IsFiniteMeasure M] (prior : Measure E) [IsProbabilityMeasure prior]
    (oracle : ℝ × E → E) (ho : Measurable oracle) (s r : ℝ) (hr : 0 < r)
    (ε₂ : ℝ≥0∞)
    (hM : M ≤ Channel.outputLaw prior s)
    (herr : ∫⁻ z, learnedErrorSq prior oracle s z ∂Channel.outputLaw prior s ≤ ε₂) :
    M {z | r < ‖cachedMean oracle s z - Channel.posteriorMean prior s z‖}
      ≤ ε₂ / ENNReal.ofReal (r^2) := by
  have hp : 0 < r^2 := sq_pos_of_pos hr
  let d := ENNReal.ofReal (r^2)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.le_div_iff_mul_le (Or.inl hd) (Or.inl hdt)).2
  rw [mul_comm]
  calc
    _ ≤ d * M {z | d ≤ learnedErrorSq prior oracle s z} := by
      apply mul_le_mul' le_rfl (measure_mono ?_)
      intro z hz
      change r < ‖cachedMean oracle s z - Channel.posteriorMean prior s z‖ at hz
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hr.le hz.le 2)
    _ ≤ ∫⁻ z, learnedErrorSq prior oracle s z ∂M :=
      mul_meas_ge_le_lintegral (measurable_learnedErrorSq prior oracle ho s) d
    _ ≤ _ := (lintegral_mono' hM le_rfl).trans herr

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
