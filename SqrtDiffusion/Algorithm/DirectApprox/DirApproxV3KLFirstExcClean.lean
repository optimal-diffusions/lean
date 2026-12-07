import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExc

/-!
# `prop:first-exception` for the approximate-score coarse step: the randomization bound is exponentially small

`docs/implementation/T5-v3-firstexc.md`.  `dirKLMsRandBound` (`DirApproxV3KLFirstExcProb`) is a sum of explicit budgets.  Here it is bounded by `μ(univ) C_rand e^{-c_* 𝔏₁}`:

* `c_* = dirKLMsRate S = min {1/16, log κ_p}` (`κ_p > 1`, the retained probe multiplier; `1/16` from `e^{-J_cov/16}`, `J_cov ≥ 𝔏₁`);
* `C_rand = 280 C₀⁴ + 16 N + 8` with `N = card (slots of the program) ≤ 264 C₀⁴ 𝔏₂`
  (`dirKLMs_card_slot_le`: `N = 3J³ + 2J + 3 + J N_val`, `J³ ≤ 𝔏₂`, `J N_val + 1 ≤ 256 C₀⁴ 𝔏₂`), a power of `𝔏₂` as in `𝔡₂𝔏₂^C e^{-c𝔏₁}` of `prop:first-exception`;

and the per-step bound of the first exception is stated in the manuscript's form `K 𝔏₂⁹ h ε_sc²/η + C 𝔏₂ e^{-c𝔏₁}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12800000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly DirApproxSchedData
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards
universe u

section Clean

variable (S : DirApproxSchedData) (h : ℝ)

/-- The exponential rate `c_* = min {1/16, log κ_p}` of the randomization budgets. -/
def dirKLMsRate : ℝ := min (1 / 16) (Real.log S.X.κp)

theorem dirKLMsRate_pos : 0 < dirKLMsRate S := lt_min (by norm_num) (Real.log_pos S.X.κp_gt)

theorem dirKLMsRate_le_sixteenth : dirKLMsRate S ≤ 1 / 16 := min_le_left _ _

theorem dirKLMsRate_le_log : dirKLMsRate S ≤ Real.log S.X.κp := min_le_right _ _

/-- The number of slots of the program of the coarse step: `3 J³ + 2 J + 3 + J N_val`. -/
theorem dirKLMs_card_slot :
    Fintype.card (DirApproxV3KLSlot (schedParams S h)) = 3 * S.J ^ 3 + 2 * S.J + 3 + S.J * (S.Jval - 1) := by
  rw [Fintype.card_congr (dirApproxV3KLSlotEquiv (schedParams S h))]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_prod, HullIndex, Fintype.card_bool]
  show 1 + (1 + ((S.J + 1) + (S.J * (S.J * S.J) + (S.J * (S.J * S.J * 2) + S.J * (S.Jval - 1 + 1))))) = _
  have : S.J * (S.Jval - 1 + 1) = S.J * (S.Jval - 1) + S.J := by ring
  rw [this]; ring

/-- The number of slots is at most `264 C₀⁴ 𝔏₂`. -/
theorem dirKLMs_card_slot_le :
    (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) ≤ 264 * S.c.C0 ^ 4 * S.L2 := by
  rw [dirKLMs_card_slot]
  have hJ1 := S.one_le_J_real
  have hJ3 := S.J_cube_le_L2
  have hC0 := S.c.one_le_C0
  have hL2 := S.L2_pos
  have hev : ((S.J * (S.Jval - 1) : ℕ) : ℝ) ≤ 256 * S.c.C0 ^ 4 * S.L2 := by
    have h1 : S.J * (S.Jval - 1) ≤ dirApproxV3KLEvalTotal S.J S.J S.J (S.Jval - 1) := by
      unfold dirApproxV3KLEvalTotal
      omega
    have h2 : ((S.J * (S.Jval - 1) : ℕ) : ℝ) ≤ (dirApproxV3KLEvalTotal S.J S.J S.J (S.Jval - 1) : ℝ) := by
      exact_mod_cast h1
    exact h2.trans S.dirApproxV3KLEvalTotal_le_L2
  push_cast at hev ⊢
  have hC4 : 1 ≤ S.c.C0 ^ 4 := one_le_pow₀ hC0
  have hJ3' : (S.J : ℝ) ≤ (S.J : ℝ) ^ 3 := by nlinarith [sq_nonneg (S.J : ℝ)]
  nlinarith

/-- `e^{-c_* 𝔏₁}`. -/
theorem dirKLMs_exp_pos : 0 < Real.exp (-(dirKLMsRate S * S.L1)) := Real.exp_pos _

/-- The budget of one second moment stage is at most `4 e^{-c_* 𝔏₁}`. -/
theorem dirKLMs_momBudget_le :
    dirKLMomBudget (schedParams S h) (kSide S dirKLPredTheta) ≤
      ENNReal.ofReal (4 * Real.exp (-(dirKLMsRate S * S.L1))) := by
  have hL : 0 ≤ S.L1 := S.L1_pos.le
  have hc := dirKLMsRate_pos S
  have hc16 := dirKLMsRate_le_sixteenth S
  have hcl := dirKLMsRate_le_log S
  have hJ := J_ge S
  have h1 : (2 : ℝ) ^ (-S.L1) ≤ Real.exp (-(dirKLMsRate S * S.L1)) := by
    rw [Real.rpow_def_of_pos two_pos]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    nlinarith
  have h2 : Real.exp (-(S.J : ℝ) / 16) ≤ Real.exp (-(dirKLMsRate S * S.L1)) := by
    refine Real.exp_le_exp.2 ?_
    nlinarith
  have h3 : ENNReal.ofReal S.X.κp ^ (-S.L1) ≤ ENNReal.ofReal (Real.exp (-(dirKLMsRate S * S.L1))) := by
    rw [ENNReal.ofReal_rpow_of_pos (lt_trans one_pos S.X.κp_gt)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_def_of_pos (lt_trans one_pos S.X.κp_gt)]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  unfold dirKLMomBudget
  show ENNReal.ofReal ((2 : ℝ) ^ (-S.L1) + 2 * Real.exp (-(S.J : ℝ) / 16)) + ENNReal.ofReal S.X.κp ^ (-S.L1) ≤ _
  calc _ ≤ ENNReal.ofReal (3 * Real.exp (-(dirKLMsRate S * S.L1))) +
        ENNReal.ofReal (Real.exp (-(dirKLMsRate S * S.L1))) := by
        refine add_le_add (ENNReal.ofReal_le_ofReal (by linarith)) h3
    _ = _ := by
        rw [← ENNReal.ofReal_add (by have := dirKLMs_exp_pos S; positivity) (dirKLMs_exp_pos S).le]
        congr 1; ring

theorem dirKLMs_stageBudget_le (σ : DirApproxV3KLSlot (schedParams S h)) :
    dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ ≤
      ENNReal.ofReal (4 * Real.exp (-(dirKLMsRate S * S.L1))) := by
  cases σ
  · exact zero_le
  · exact dirKLMs_momBudget_le S h
  · exact dirKLMs_momBudget_le S h
  · exact zero_le
  · exact dirKLMs_momBudget_le S h
  · exact zero_le

/-- The node budgets sum to at most `N · 4 e^{-c_* 𝔏₁}`. -/
theorem dirKLMs_nodeBudgetSum_le :
    dirKLNodeBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) ≤
      ENNReal.ofReal ((Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) *
        (4 * Real.exp (-(dirKLMsRate S * S.L1)))) := by
  have hL : 0 ≤ S.L1 := S.L1_pos.le
  have hcl := dirKLMsRate_le_log S
  have hc := dirKLMsRate_pos S
  have hE := dirKLMs_exp_pos S
  unfold dirKLNodeBudgetSum
  refine (Finset.sum_le_card_nsmul Finset.univ _ (ENNReal.ofReal (4 * Real.exp (-(dirKLMsRate S * S.L1)))) ?_).trans ?_
  · intro σ _
    cases σ with
    | node kk i j =>
      show ENNReal.ofReal S.X.κp ^ (-S.L1) ≤ _
      rw [ENNReal.ofReal_rpow_of_pos (lt_trans one_pos S.X.κp_gt)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_def_of_pos (lt_trans one_pos S.X.κp_gt)]
      have : Real.exp (Real.log S.X.κp * -S.L1) ≤ Real.exp (-(dirKLMsRate S * S.L1)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    | cache => exact zero_le
    | startCov => exact zero_le
    | eulerCov _ => exact zero_le
    | auxCov _ _ => exact zero_le
    | validation _ _ => exact zero_le
  · rw [Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The validation budgets sum to at most `N · 4 e^{-c_* 𝔏₁}`. -/
theorem dirKLMs_valBudgetSum_le :
    dirKLValBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) ≤
      ENNReal.ofReal ((Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) *
        (4 * Real.exp (-(dirKLMsRate S * S.L1)))) := by
  have hL : 0 ≤ S.L1 := S.L1_pos.le
  have hcl := dirKLMsRate_le_log S
  have hc := dirKLMsRate_pos S
  have hE := dirKLMs_exp_pos S
  unfold dirKLValBudgetSum
  refine (Finset.sum_le_card_nsmul Finset.univ _ (ENNReal.ofReal (4 * Real.exp (-(dirKLMsRate S * S.L1)))) ?_).trans ?_
  · intro σ _
    cases σ with
    | validation kk i =>
      show ENNReal.ofReal S.X.κp ^ (-S.L1) ≤ _
      rw [ENNReal.ofReal_rpow_of_pos (lt_trans one_pos S.X.κp_gt)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_def_of_pos (lt_trans one_pos S.X.κp_gt)]
      have : Real.exp (Real.log S.X.κp * -S.L1) ≤ Real.exp (-(dirKLMsRate S * S.L1)) :=
        Real.exp_le_exp.2 (by nlinarith)
      linarith
    | cache => exact zero_le
    | startCov => exact zero_le
    | eulerCov _ => exact zero_le
    | auxCov _ _ => exact zero_le
    | node _ _ _ => exact zero_le
  · rw [Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

theorem dirKLMs_median_le :
    ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32))) ≤
      ENNReal.ofReal (4 * Real.exp (-(dirKLMsRate S * S.L1))) := by
  have hL : 0 ≤ S.L1 := S.L1_pos.le
  have hc16 := dirKLMsRate_le_sixteenth S
  have hc := dirKLMsRate_pos S
  have hJ := J_ge S
  have hE := dirKLMs_exp_pos S
  refine ENNReal.ofReal_le_ofReal ?_
  have : Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)) ≤ Real.exp (-(dirKLMsRate S * S.L1)) := by
    refine Real.exp_le_exp.2 ?_
    show -(9 * (S.J : ℝ) / 32) ≤ _
    nlinarith
  linarith

variable {S h}

/-- **The randomization bound is exponentially small**: `dirKLMsRandBound S h μ ≤ μ(univ) (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}`, `N` the number of slots. -/
theorem dirKLMsRandBound_le_exp (hlo : S.hF ≤ h) {ι : Type*} (μ : Measure (EuclideanSpace ℝ ι)) :
    dirKLMsRandBound S h μ ≤
      μ univ * ENNReal.ofReal
        ((280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
          Real.exp (-(dirKLMsRate S * S.L1))) := by
  set E := Real.exp (-(dirKLMsRate S * S.L1)) with hE
  have hE0 : 0 < E := dirKLMs_exp_pos S
  set N := Fintype.card (DirApproxV3KLSlot (schedParams S h)) with hN
  have hβ : ∀ f : DirApproxV3KLSlot (schedParams S h) → ℝ≥0∞, (∀ σ, f σ ≤ ENNReal.ofReal (4 * E)) →
      ∑ σ, f σ ≤ ENNReal.ofReal ((N : ℝ) * (4 * E)) := by
    intro f hf
    refine (Finset.sum_le_card_nsmul Finset.univ f _ (fun σ _ => hf σ)).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hstage := hβ _ (dirKLMs_stageBudget_le S h)
  have hnode := dirKLMs_nodeBudgetSum_le (S := S) (h := h)
  have hval := dirKLMs_valBudgetSum_le (S := S) (h := h)
  have hmed := dirKLMs_median_le S h
  have hdens := dirKLPredRandBound_le_exp hlo μ
  have hEq : (Real.exp (-S.L1 / 4)) ≤ E := by
    have hL := S.L1_pos.le
    have hc16 := dirKLMsRate_le_sixteenth S
    have hc := dirKLMsRate_pos S
    refine Real.exp_le_exp.2 ?_
    nlinarith
  unfold dirKLMsRandBound
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC0 := S.c.one_le_C0
  have e1 : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ENNReal.ofReal x + ENNReal.ofReal y = ENNReal.ofReal (x + y) :=
    fun x y hx hy => (ENNReal.ofReal_add hx hy).symm
  have hD : dirKLPredRandBound S h μ ≤ μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * E) :=
    hdens.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by
      have : (0 : ℝ) ≤ 280 * S.c.C0 ^ 4 := by positivity
      nlinarith)))
  have hR2 : μ univ * (∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ +
      dirKLNodeBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) +
      dirKLValBudgetSum (schedParams S h) (knSched S h (dirKLPredTheta / 90)) +
      ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) ≤
      μ univ * ENNReal.ofReal ((3 * (N * (4 * E)) + 4 * E)) := by
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ENNReal.ofReal ((N : ℝ) * (4 * E)) + ENNReal.ofReal ((N : ℝ) * (4 * E)) +
          ENNReal.ofReal ((N : ℝ) * (4 * E)) + ENNReal.ofReal (4 * E) :=
          add_le_add (add_le_add (add_le_add hstage hnode) hval) hmed
      _ = _ := by
          rw [e1 _ _ (by positivity) (by positivity), e1 _ _ (by positivity) (by positivity),
            e1 _ _ (by positivity) (by positivity)]
          congr 1; ring
  have hR3 : μ univ * (∑ σ, dirKLStageBudget (schedParams S h) (kSide S dirKLPredTheta) σ +
      ENNReal.ofReal (Real.exp (-(9 * ((schedParams S h).Jcov : ℝ) / 32)))) ≤
      μ univ * ENNReal.ofReal ((N * (4 * E) + 4 * E)) := by
    refine mul_le_mul' le_rfl ?_
    calc _ ≤ ENNReal.ofReal ((N : ℝ) * (4 * E)) + ENNReal.ofReal (4 * E) := add_le_add hstage hmed
      _ = _ := by rw [e1 _ _ (by positivity) (by positivity)]
  have hsumE : ENNReal.ofReal (280 * S.c.C0 ^ 4 * E) + ENNReal.ofReal ((3 * (N * (4 * E)) + 4 * E)) +
      ENNReal.ofReal ((N * (4 * E) + 4 * E)) =
      ENNReal.ofReal ((280 * S.c.C0 ^ 4 + 16 * (N : ℝ) + 8) * E) := by
    rw [e1 _ _ (by positivity) (by positivity), e1 _ _ (by positivity) (by positivity)]
    congr 1; ring
  calc _ ≤ μ univ * ENNReal.ofReal (280 * S.c.C0 ^ 4 * E) + μ univ * ENNReal.ofReal ((3 * (N * (4 * E)) + 4 * E)) +
        μ univ * ENNReal.ofReal ((N * (4 * E) + 4 * E)) := add_le_add (add_le_add hD hR2) hR3
    _ = _ := by rw [← mul_add, ← mul_add, hsumE]

end Clean

section Main

variable {S : DirApproxSchedData} (G : DirKLSchedCal S) (hκ : S.X.κ ≤ 1 / 64) (hκmix : S.X.κmix ≤ 1)
  (hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix)
  {h : ℝ} (hF : S.hF < h) (hhi : h ≤ S.hC)
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
  (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score)) (s : ℝ)
  (umax εsc : ℝ) (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc)
  (hu : s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax)
  (hs : s ≤ -Real.log S.data.delta / 2)
  (hd : Channel.intrinsicDimension (Fintype.card ι) S.data.delta prior.support ≤ S.data.dstar)
include G hκ hκmix hκlow hF hhi hprior hscore hass hu hs hd

/-- **The per-step bound of the first exception in the manuscript's form**: for every finite `μ ≤ q_s`,

`(μ ⊗ ν)(dirKLMsException) ≤ K 𝔏₂⁹ h ε_sc²/η + e^{-𝔏₁} + (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}` (for `μ(univ) ≤ 1`),

with `K = dirKLPredScoreConst S` (an absolute constant), `N` the number of slots (`≤ 264 C₀⁴ 𝔏₂`, `dirKLMs_card_slot_le`) and `c_* = dirKLMsRate S > 0`. -/
theorem dirKLMs_exception_le_exp
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] (hmu : μ ≤ Channel.outputLaw prior s)
    (hμ1 : μ univ ≤ 1) :
    (μ.prod (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLMsException S h prior score s) ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (Real.exp (-S.L1) +
          (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
            Real.exp (-(dirKLMsRate S * S.L1))) := by
  have hlo : S.hF ≤ h := hF.le
  refine (dirKLMs_exception_le G hlo hhi hκ hκmix prior hprior score hscore s μ hmu hκlow umax εsc hass hu hs hd).trans ?_
  have h1 := dirKLPredScoreBound_le_clean G hlo hhi εsc
  have h2 := dirKLMsRandBound_le_exp hlo μ
  have hC : 0 ≤ (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
      Real.exp (-(dirKLMsRate S * S.L1)) := by
    have := S.c.one_le_C0
    have := dirKLMs_exp_pos S
    positivity
  have h3 : μ univ * ENNReal.ofReal ((280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
      Real.exp (-(dirKLMsRate S * S.L1))) ≤
      ENNReal.ofReal ((280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
        Real.exp (-(dirKLMsRate S * S.L1))) := by
    calc _ ≤ 1 * ENNReal.ofReal _ := by gcongr
      _ = _ := one_mul _
  calc _ ≤ ENNReal.ofReal (Real.exp (-S.L1)) + ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal ((280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
          Real.exp (-(dirKLMsRate S * S.L1))) :=
        add_le_add (add_le_add le_rfl h1) (h2.trans h3)
    _ = _ := by
        rw [ENNReal.ofReal_add (Real.exp_pos _).le hC]
        ring

/-- **The same for a starting weight `w ∈ [0,1]` against `q_s`** (`μ = w q_s`, `μ(univ) ≤ 1`): the probability of the first exception at a coarse step is at most
`K 𝔏₂⁹ h ε_sc²/η + e^{-𝔏₁} + (280 C₀⁴ + 16 N + 8) e^{-c_* 𝔏₁}`. -/
theorem dirKLMs_exception_le_exp_weight
    (w : EuclideanSpace ℝ ι → ℝ) (hw : Measurable w) (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1) :
    (((Channel.outputLaw prior s).withDensity fun x => ENNReal.ofReal (w x)).prod
        (dirApproxV3KLSeedLaw (schedParams S h) ι)) (dirKLMsException S h prior score s) ≤
      ENNReal.ofReal (dirKLPredScoreConst S * S.L2 ^ 9 * h * εsc ^ 2 / S.eta) +
        ENNReal.ofReal (Real.exp (-S.L1) +
          (280 * S.c.C0 ^ 4 + 16 * (Fintype.card (DirApproxV3KLSlot (schedParams S h)) : ℝ) + 8) *
            Real.exp (-(dirKLMsRate S * S.L1))) := by
  set μ : Measure (EuclideanSpace ℝ ι) :=
    (Channel.outputLaw prior s).withDensity fun x => ENNReal.ofReal (w x) with hμ
  have hmu : μ ≤ Channel.outputLaw prior s := by
    conv_rhs => rw [← withDensity_one (μ := Channel.outputLaw prior s)]
    exact withDensity_mono (Filter.Eventually.of_forall fun x => by
      simpa using ENNReal.ofReal_le_one.2 (hw01 x).2)
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le _ hmu
  have hμ1 : μ univ ≤ 1 := by
    have := Measure.le_iff'.1 hmu univ
    simpa using this
  exact dirKLMs_exception_le_exp G hκ hκmix hκlow hF hhi prior hprior score hscore s umax εsc hass hu hs hd μ hmu hμ1

end Main

end SqrtDiffusion.Algorithm.DirectApprox
