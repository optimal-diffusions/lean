import SqrtDiffusion.Algorithm.V3ClaimAWireCallsProg
import SqrtDiffusion.Algorithm.V3SamplerCapFinal

/-!
# The corrector count, the lower bound on `C_loc`, and `thm:main` with the cap for the wired corrector

`docs/implementation/V3-corrector-calls.md`.  `corrKc_calls_le`: at most `(Kb + 1) 𝔏₁²` score evaluations per corrector call.
`EarlyChoiceV3B` (the table `EarlyChoiceV3A` plus `hCloc : clocMin … ≤ C_loc`), `EarlyChoiceV3B.ofEarly` (existence, raising only the
base of `C_loc`), `hAloc_of_table` (`256 C₀⁴ 𝔏₂ + B ≤ A_loc`), `main_theorem_v3_wired_with_cap`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024

noncomputable section
namespace SqrtDiffusion.Algorithm.V3ClaimAWire
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Parameters.V3Arith SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLParamTable SqrtDiffusion.Algorithm.DirectApprox.SchedExists

namespace EarlyChoice
variable (T : EarlyChoice)

theorem c_Cloc : T.c.Cloc = max T.c0.Cloc 5 := by
  simp [EarlyChoice.c, c3, c2, c1, calibrateDirectFineResidual, calibrateDirectCoarseResidual, calibrateCoarseTrajectory,
    calibratePrecorrector, calibrateFullReservation, calibrateRetained, preC]

theorem c_CL2 : T.c.CL2 = max T.c0.CL2 (max 4 (2 * (T.A.ml + T.A.COmega + 4))) := by
  show (c3 T.c0 T.A T.X).CL2 = _
  rw [c3_CL2, c1_CL2]

theorem c_CW_eq : T.c.CW = max T.c0.CW (T.c.Cloc + 4 * T.c.CL2 + 2) := by
  have h2 : T.c.CL2 = max T.c0.CL2 (max 4 (2 * (T.A.ml + T.A.COmega + 4))) := by
    show (c3 T.c0 T.A T.X).CL2 = _
    rw [c3_CL2, c1_CL2]
  rw [c_Cloc, h2]
  simp [EarlyChoice.c, c3, c2, c1, calibrateDirectFineResidual, calibrateDirectCoarseResidual, calibrateCoarseTrajectory,
    calibratePrecorrector, calibrateFullReservation, calibrateRetained, preC]


theorem c_CW_le : T.c.CW ≤ T.c0.CW + T.c.Cloc + 4 * T.c.CL2 + 2 := by
  rw [c_CW_eq]
  exact max_le (by omega) (by omega)

end EarlyChoice

/-- **The lower bound on `C_loc`** (`A_loc = 𝔏₁^{C_loc}` dominates the `256 C₀⁴ 𝔏₂` evaluations of the predictor and tests and the
`Kb 𝔏₁²` evaluations of the corrector): in terms of `C₀`, `C_tv`, `C_{𝔏₂}` and the base value `w₀` of `C_W`, all chosen before `C_loc`. -/
def clocMin (C0 : ℝ) (t q w0 : ℕ) : ℕ := ⌈256 * C0 ^ 4⌉₊ + 1 + (23 + t + 10 * q + 2 * w0) ^ 2 + 44 + 100 * q

/-- **The v3 table with the lower bound on `C_loc` of the corrector count.** -/
structure EarlyChoiceV3B extends EarlyChoiceV3A where
  hCloc : clocMin c0.C0 P.Ctv (c3 c0 A X).CL2 c0.CW ≤ (c3 c0 A X).Cloc

/-- **Existence over every T5 table**: only the base value of `C_loc` is raised (it enters the calibration before `C_W` and `C_{𝔏₁}`,
which are then computed from it; `C_0`, `C_{𝔏₂}`, the base of `C_W` and `C_tv = 1` do not depend on it). -/
def EarlyChoiceV3B.ofEarly (T0 : EarlyChoice) : EarlyChoiceV3B :=
  let K := clocMin T0.c0.C0 1 T0.c.CL2 T0.c0.CW
  let c0'' : Constants :=
    { T0.c0 with
      Cloc := max T0.c0.Cloc K
      one_le_Cloc := T0.c0.one_le_Cloc.trans (le_max_left _ _) }
  let T1 : EarlyChoice := T0.withBase c0'' T0.hCL1
  let V := EarlyChoiceV3A.ofEarly T1
  { toEarlyChoiceV3A := V
    hCloc := by
      have h1 : V.c.Cloc = max V.c0.Cloc 5 := EarlyChoice.c_Cloc V.toEarlyChoice
      have h2 : V.c.CL2 = T0.c.CL2 := by
        rw [EarlyChoice.c_CL2, EarlyChoice.c_CL2]
        rfl
      have h3 : V.c0.Cloc = max T0.c0.Cloc K := rfl
      show clocMin V.c0.C0 V.P.Ctv V.c.CL2 V.c0.CW ≤ V.c.Cloc
      rw [h2, h1, h3]
      exact (le_max_right T0.c0.Cloc K).trans (le_max_left _ _) }


section Calls
open MeasureTheory
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.Execution

variable (T : EarlyChoiceV3A) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- `B = Bcorr ≤ Kb 𝔏₁² + 1`. -/
theorem Bcorr_le : (Bcorr T data sched : ℝ) ≤ Kb T.P.Ctv T.c.CL2 T.c.CW * (T.S data sched).L1 ^ 2 + 1 :=
  (Nat.ceil_lt_add_one (by unfold Kb; have := (T.S data sched).L1_pos; positivity)).le

/-- **The corrector `corrKc` uses at most `𝔏₁^{e_corr}` score evaluations, `e_corr = 2`, on every execution**: for every item `c`, every
starting data `(z, seeds)` and every internal randomness `ω`, the program `corrProg` makes at most
`Bcorr = ⌈Kb 𝔏₁²⌉ ≤ (Kb + 1) 𝔏₁²` evaluations, with `Kb = 6 · 512⁴ (17 + C_tv + 2 C_{𝔏₂} + 2 C_W)²` (an absolute constant of the table). -/
theorem corrKc_calls_le (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched))
    (hscore : Measurable (Function.uncurry score)) (c : Item)
    (a : Pt (T.S data sched) × Seeds (T.S data sched))
    (ω : (corrCP (T := T) (data := data) (sched := sched) score hscore).Ω) :
    (((corrCP (T := T) (data := data) (sched := sched) score hscore).calls c a ω : ℕ) : ℝ) ≤
      (Kb T.P.Ctv T.c.CL2 T.c.CW + 1) * (T.S data sched).L1 ^ 2 := by
  have h1 : (((corrCP (T := T) (data := data) (sched := sched) score hscore).calls c a ω : ℕ) : ℝ) ≤
      Bcorr T data sched := by exact_mod_cast (corrCP (T := T) (data := data) (sched := sched) score hscore).calls_le_B c a ω
  have h2 := Bcorr_le T data sched
  have h3 : (1 : ℝ) ≤ (T.S data sched).L1 ^ 2 := one_le_pow₀ (T.S data sched).sched.common.one_lt_L1.le
  nlinarith

end Calls

section Final
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Algorithm.V3Comparison SqrtDiffusion.Algorithm.Execution
open scoped ENNReal

variable (T : EarlyChoiceV3B) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- **`A_loc` dominates a local step**: `256 C₀⁴ 𝔏₂ + B ≤ A_loc = 𝔏₁^{C_loc}` with `B = Bcorr`, from the lower bound `hCloc` on `C_loc`. -/
theorem hAloc_of_table :
    256 * (T.S data sched).c.C0 ^ 4 * (T.S data sched).L2 + (Bcorr T.toEarlyChoiceV3A data sched : ℝ) ≤
      (T.S data sched).sched.common.localAllowance := by
  have hx := (T.S data sched).ten_pow_54_le_L1
  have hq : 2 ≤ T.c.CL2 := by have := EarlyChoiceV3.CL2_ge T.toEarlyChoiceV3; omega
  have hn := T.hCloc
  unfold clocMin at hn
  have := aloc_dom ((T.S data sched).L1) (256 * T.c0.C0 ^ 4) hx T.c.CL2 T.c.Cloc T.P.Ctv T.c0.CW T.c.CW hq
    (EarlyChoice.c_CW_le T.toEarlyChoice) hn
  exact this

/-- **`thm:main` for the concrete v3 sampler with the wired corrector, termination and the cap `N`** (no corrector hypothesis).
The corrector is `corrKc`, realized as the score programs `corrCP` (at most `B = Bcorr` evaluations per call, `corrCP_kernel`);
`hCloc` of the table `T : EarlyChoiceV3B` gives `256 C₀⁴ 𝔏₂ + B ≤ A_loc`. -/
theorem main_theorem_v3_wired_with_cap
    (prior : Measure (Pt (T.S data sched))) [IsProbabilityMeasure prior]
    (hmem : MemLp id 2 prior) (hm : ∫ x, ‖x‖ ^ 2 ∂prior ≤ (data.d : ℝ))
    (score : ℝ → Pt (T.S data sched) → Pt (T.S data sched)) [hSH : SamplerHyp (T.S data sched) prior score]
    [hSM : ScoreMeasurable (T.S data sched) score]
    (εsc : ℝ) (hεsc : 0 ≤ εsc)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin data.d)) data.delta prior.support ≤ data.dstar)
    (N : ℕ) (hN : 1 ≤ N) :
    totalVariationDistance
      ((finiteHistoryLaw (X := fun _ : ℕ => Rec (T.S data sched)) (mu0 (T.S data sched))
        (kap (T.S data sched) prior score N
          (v3TF T.toEarlyChoiceV3 data sched prior (lintegral_sq_le prior hmem _ hm)) (corrKc T.toEarlyChoiceV3A data sched score) false)
        (nMax (T.S data sched))).map (outFun (nMax (T.S data sched))))
      ((prior.prod (stdGaussian (Pt (T.S data sched)))).map
        (fun q => q.1 + Real.sqrt data.delta • q.2)) ≤
      5 * data.xi + 4 * (Bof T.toEarlyChoiceV3 data sched * εsc) + 3 * (sched.n0 * Lc T.toEarlyChoiceV3 data sched) / N ∧
    (∀ (n : ℕ) (r : ℕ → Rec (T.S data sched)),
      IsChain prior score N n (fun i => (r i).erase) →
        (∀ i, nMax (T.S data sched) ≤ i → i ≤ n → (r i).phase = 4) ∧
        ∀ (ω : ℕ → (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score
            (scoreMeasurable_of_samplerHyp hSH).hscore).Ω) (i : ℕ), 1 ≤ i → i ≤ n →
          execCalls score N (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score
            (scoreMeasurable_of_samplerHyp hSH).hscore) r ω i ≤ N) ∧
    (∀ᵐ x ∂(implLaw prior score N (v3TF T.toEarlyChoiceV3 data sched prior (lintegral_sq_le prior hmem _ hm))
        (corrKc T.toEarlyChoiceV3A data sched score)),
      (rr x (nMax (T.S data sched))).phase = 4 ∧
        ∀ ω : ℕ → (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score
            (scoreMeasurable_of_samplerHyp hSH).hscore).Ω,
          execCalls score N (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score
            (scoreMeasurable_of_samplerHyp hSH).hscore) (rr x) ω (nMax (T.S data sched)) ≤ N) := by
  have hscore := (scoreMeasurable_of_samplerHyp hSH).hscore
  have hk : (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).kernel =
      corrKc T.toEarlyChoiceV3A data sched score := funext (corrCP_kernel score hscore)
  have hA : ClaimAHyp prior score (v3TF T.toEarlyChoiceV3 data sched prior (lintegral_sq_le prior hmem _ hm))
      (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore).kernel T.P.CA sched.eta
      (aLocOf T.toEarlyChoiceV3 data sched) := by
    have := claimAHyp_v3TF (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) prior
      (lintegral_sq_le prior hmem _ hm) score
    simp only [hk]
    exact this
  obtain ⟨h1, h2, h3⟩ := main_theorem_v3_with_cap T.toEarlyChoiceV3 data sched prior hmem hm score εsc hεsc hass hdim N hN
    _ (corrCP (T := T.toEarlyChoiceV3A) (data := data) (sched := sched) score hscore) hA (hAloc_of_table T data sched)
  simp only [hk] at h1 h3
  exact ⟨h1, h2, h3⟩

end Final

end SqrtDiffusion.Algorithm.V3ClaimAWire
