import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsWitness

/-! # The global parameter table of the v3 KL chain: universal calibration

`docs/implementation/T5-v3-paramtable.md`.  The committed calibration `DirKLSchedCal`, `κ ≤ 1/64`, `κ_mix ∈ [1/4 + 4/𝔏₁, 1]`, `DirKLSchedCalLast` was exhibited only for the families
`S2x`, `S64` (one problem data, `d⋆ = N²`).  Here it is proved for **every** problem data and every complexity parameter `n₀ ∈ [√d⋆, d⋆]`.

`EarlyChoice` lists the absolute constants of the manuscript in the order of choice of the order-of-constants paragraph of `app:parameters`:

1. `C_*`, `κ`, `κ_mix`, `c_cov`, the tail multipliers, `(c_m, C_m)` (`X : DirApproxConsts`);
2. the analysis constants `c_ρ`, `C_grid`, `C_L`, `C_est`, `K_est`, `C_res`, `C_poly`, the loss `K_l`, `m_l`, the fraction `θ`, `C_Ω` (`A : RetainedAnalysis`);
3. the base constants `c_a`, `C_0`, `C_T`, `C_clip` and the *base values* (monotone lower bounds) of `C_{𝔏₂}`, `C_W`, `C_loc`, `C_{𝔏₁}` (`c0 : Constants`);
4. `C_{𝔏₂}`, `C_W`, `C_loc`, `C_{𝔏₁}` are then the output `EarlyChoice.c = c3 c0 A X` of the calibration (`C_{𝔏₂}`, `C_loc` raised first, then `C_W`, and `C_{𝔏₁}` last, all only as lower bounds).

`EarlyChoice.cal` etc. are the universal statements; `exists_universal_table`/`earlyChoice64` is an explicit inhabitant at `κ = 1/64`, `κ_mix = 1`, `(c_m, C_m) = (1/32, 16)`. -/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards.Witness

/-- The lower bound `1/4 + c_rep + 10⁻⁵⁰` on `κ_mix`: `1/4 + c_rep + 8/𝔏₁ ≤ 1/4 + c_rep + 10⁻⁵⁰` because `𝔏₁ ≥ 10⁵⁴` for every calibrated schedule. -/
def kappaMixFloor : ℝ := 1 / 4 + dirKLRepConst + 1 / 10 ^ 50

/-- **The early absolute constants of the v3 KL chain, in the order of choice of the manuscript** (see the module docstring).  Every field is a hypothesis on constants chosen *before*
`C_{𝔏₂}`, `C_{𝔏₁}`; none involves the problem data. -/
structure EarlyChoice where
  /-- `c_a`, `C_0`, `C_T`, `C_clip` (preserved by the calibration) and base values of `C_{𝔏₂}`, `C_W`, `C_loc`, `C_{𝔏₁}` (raised, never lowered). -/
  c0 : Constants
  /-- `c_ρ`, `C_grid`, `C_L`, `C_est`, `K_est`, `C_res`, `C_poly`, `K_l`, `m_l`, `θ`, `C_Ω`. -/
  A : RetainedAnalysis
  /-- `C_*`, `κ`, `κ_mix`, `c_cov`, `κ_p`, `κ_A`, `c_m`, `C_m`. -/
  X : DirApproxConsts
  bounds : DirApproxAnalysisBounds A X
  /-- `C_L ≥ 1`, `K_est ≥ 1`, `C_res ≥ 2 C_est`, `2^{C_poly - 1} ≥` the prefactor of the exact residual. -/
  comp : DirApproxCompBounds A
  /-- `κ ≤ 1/64`. -/
  hκ : X.κ ≤ 1 / 64
  /-- `κ_mix ∈ [1/4 + c_rep + 10⁻⁵⁰, 1]`. -/
  hκmix_lo : kappaMixFloor ≤ X.κmix
  hκmix_hi : X.κmix ≤ 1
  /-- the fine moment constants of the starting event: `c_m = 1/32`, `C_m = 16`. -/
  hcm : X.cm = 1 / 32
  hCm : X.Cm = 16
  /-- the base of `C_{𝔏₁}` is above `32 √C(2)` (`DirApproxCompExtra`). -/
  hCL1 : 32 * Real.sqrt (Posterior.interpolationRemainderConstant 2) ≤ c0.CL1

namespace EarlyChoice
variable (T : EarlyChoice)

/-- **The calibrated constants** `C_{𝔏₂}, C_W, C_loc, C_{𝔏₁}` (the output of the order-of-choice calibration, `C_0, c_a, C_T, C_clip` preserved). -/
def c : Constants := c3 T.c0 T.A T.X

theorem c_C0 : T.c.C0 = T.c0.C0 := rfl
theorem c_ca : T.c.ca = T.c0.ca := rfl

/-- The schedule `eq:schedule` of a complexity parameter `√d⋆ ≤ n₀ ≤ d⋆`. -/
def sched (data : ProblemData) (n0 : ℝ) (h1 : Real.sqrt data.dstar ≤ n0) (h2 : n0 ≤ data.dstar) :
    ReferenceSchedule T.c data := ⟨n0, h1, h2⟩

/-- **`DirApproxSchedData` of the table at every problem data and every schedule.** -/
def schedData (data : ProblemData) (sched : ReferenceSchedule T.c data) : DirApproxSchedData where
  c := T.c
  data := data
  sched := sched
  A := T.A
  X := T.X
  cal := exists_calibration T.c0 T.A T.X
  bounds := T.bounds

variable (data : ProblemData) (sched : ReferenceSchedule T.c data)

theorem schedData_c : (T.schedData data sched).c = T.c := rfl
theorem schedData_X : (T.schedData data sched).X = T.X := rfl
theorem schedData_A : (T.schedData data sched).A = T.A := rfl
theorem schedData_data : (T.schedData data sched).data = data := rfl

theorem compExtra : DirApproxCompExtra T.c := by
  have h1 : (preC T.c0 T.A T.X).CL1 ≤ (c3 T.c0 T.A T.X).CL1 :=
    (calibrateRetained_ge (preC T.c0 T.A T.X) T.A).2.2.trans (c3_CL1_ge_c1 T.c0 T.A T.X)
  have h2 : T.c0.CL1 ≤ (preC T.c0 T.A T.X).CL1 := le_max_left _ _
  unfold DirApproxCompExtra
  show _ ≤ (c3 T.c0 T.A T.X).CL1
  linarith [T.hCL1]

/-- **`DirKLSchedCal` for every problem data and every schedule.** -/
theorem cal : DirKLSchedCal (T.schedData data sched) where
  compBounds := T.comp
  compExtra := T.compExtra
  κmix_lower := by
    have h := (T.schedData data sched).ten_pow_54_le_L1
    have hL : 0 < (T.schedData data sched).L1 := (T.schedData data sched).L1_pos
    have hk : kappaMixFloor ≤ (T.schedData data sched).X.κmix := T.hκmix_lo
    unfold kappaMixFloor at hk
    have hr := dirKLRepConst_pos
    have h4 : 8 / (T.schedData data sched).L1 ≤ 1 / 10 ^ 50 := by
      rw [div_le_div_iff₀ hL (by positivity)]
      nlinarith
    linarith

theorem calLast : DirKLSchedCalLast (T.schedData data sched) := ⟨T.hcm, T.hCm⟩

theorem kappa_le : (T.schedData data sched).X.κ ≤ 1 / 64 := T.hκ

theorem kappaMix_le : (T.schedData data sched).X.κmix ≤ 1 := T.hκmix_hi

/-- `κ_mix ≥ 1/4 + 4/𝔏₁` (the `hκlow` hypothesis of the capstones). -/
theorem kappaMix_ge : 1 / 4 + 4 / (T.schedData data sched).L1 ≤ (T.schedData data sched).X.κmix := by
  have h := (T.schedData data sched).ten_pow_54_le_L1
  have hL : 0 < (T.schedData data sched).L1 := (T.schedData data sched).L1_pos
  have hk : kappaMixFloor ≤ (T.schedData data sched).X.κmix := T.hκmix_lo
  unfold kappaMixFloor at hk
  have hr := dirKLRepConst_pos
  have h4 : 4 / (T.schedData data sched).L1 ≤ 1 / 10 ^ 50 := by
    rw [div_le_div_iff₀ hL (by positivity)]
    nlinarith
  linarith

/-- **Everything the T5 chain asks of the schedule constants**, for every problem data and every schedule. -/
theorem admissible :
    DirKLSchedCal (T.schedData data sched) ∧ DirKLSchedCalLast (T.schedData data sched) ∧
      (T.schedData data sched).X.κ ≤ 1 / 64 ∧
      1 / 4 + 4 / (T.schedData data sched).L1 ≤ (T.schedData data sched).X.κmix ∧
      (T.schedData data sched).X.κmix ≤ 1 :=
  ⟨T.cal data sched, T.calLast data sched, T.kappa_le data sched, T.kappaMix_ge data sched, T.kappaMix_le data sched⟩

/-- **The regime of 𝔏₀.**  No lower bound on `𝔏₀ = log(d/(√δ ξ))` beyond the one implied by the problem data (`d ≥ 2`, `ξ < 1/4`, `δ ≤ 1`, hence `𝔏₀ > 1`) is needed:
every calibration condition is a lower bound on `C_{𝔏₁}`, and `𝔏₁ = C_{𝔏₁} 𝔏₀ ≥ C_{𝔏₁}` gives `𝔏₁ ≥ 10⁵⁴`, `𝔏₂ ≥ 𝔏₁⁸ ≥ 10⁴³²`. -/
theorem regime : 1 < (T.schedData data sched).com.L0 ∧ (10 : ℝ) ^ 54 ≤ (T.schedData data sched).L1 ∧
    (T.schedData data sched).L1 ^ 8 ≤ (T.schedData data sched).L2 :=
  ⟨(T.schedData data sched).com.one_lt_L0, (T.schedData data sched).ten_pow_54_le_L1,
    (T.schedData data sched).L1_pow_eight_le_L2⟩

end EarlyChoice

/-! ### Existence: an explicit table at `κ = 1/64`, `κ_mix = 1` -/

/-- The explicit early choice: the constants `Xk (1/64)`, `AAx`, and the base `cBase` (`C_{𝔏₁} ≥ 32 √C(2)`) of the committed witnesses. -/
def earlyChoice64 : EarlyChoice where
  c0 := cBase
  A := AAx X64
  X := X64
  bounds := bndx X64
  comp := by
    have := compBounds_x X64
    exact this
  hκ := le_rfl
  hκmix_lo := by unfold kappaMixFloor dirKLRepConst; show _ ≤ (1 : ℝ); norm_num
  hκmix_hi := le_rfl
  hcm := rfl
  hCm := rfl
  hCL1 := le_max_right _ _

/-- **Existence.**  There is one table of absolute constants such that, for every problem data and every complexity parameter `n₀ ∈ [√d⋆, d⋆]`, the resulting `DirApproxSchedData`
satisfies `DirKLSchedCal`, `DirKLSchedCalLast`, `κ ≤ 1/64` and `κ_mix ∈ [1/4 + 4/𝔏₁, 1]`. -/
theorem exists_universal_table :
    ∃ T : EarlyChoice, ∀ (data : ProblemData) (sched : ReferenceSchedule T.c data),
      DirKLSchedCal (T.schedData data sched) ∧ DirKLSchedCalLast (T.schedData data sched) ∧
        (T.schedData data sched).X.κ ≤ 1 / 64 ∧
        1 / 4 + 4 / (T.schedData data sched).L1 ≤ (T.schedData data sched).X.κmix ∧
        (T.schedData data sched).X.κmix ≤ 1 :=
  ⟨earlyChoice64, fun data sched => earlyChoice64.admissible data sched⟩

/-! ### Re-choosing the base constants (the base `C_{𝔏₁}` and the base of `C_{𝔏₂}`, `C_W`, `C_loc` enter only as lower bounds in `c3`) -/

/-- Re-instantiating the structure with another base `c0'` satisfying the `C_{𝔏₁}` lower bound gives again an `EarlyChoice` (hence an admissible table): `C_0, c_a, C_T, C_clip` and the bases of `C_{𝔏₂}, C_W, C_loc` are free.  (This is a re-instantiation, not a theorem that every larger `C_{𝔏₁}`, `C_{𝔏₂}`, `C_W`, `C_loc` calibrates.) -/
def EarlyChoice.withBase (T : EarlyChoice) (c0' : Constants)
    (h : 32 * Real.sqrt (Posterior.interpolationRemainderConstant 2) ≤ c0'.CL1) : EarlyChoice :=
  { T with c0 := c0', hCL1 := h }

/-- The calibrated constants of every admissible table satisfy the calibration of `DirApproxSchedData` (restated). -/
theorem EarlyChoice.calibration (T : EarlyChoice) : DirApproxCalibration T.c T.A T.X :=
  exists_calibration T.c0 T.A T.X

end SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
