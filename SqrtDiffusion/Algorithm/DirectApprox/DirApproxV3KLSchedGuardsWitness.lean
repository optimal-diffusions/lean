import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLSchedGuardsAssembly
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLDomWireClsWitness
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLEulerMultWitness

/-! # Consistency of `DirKLSchedCal` and `dirKL_schedule_guards` with the committed witnesses, and a non-vacuity check at `κ = 1/64`

`docs/implementation/T5-v3-sched-guards.md`.

1. `DirKLSchedCal S2`, `DirKLSchedCalLast S2` for the committed schedule `S2` (`κ = 1/4`); the scalar hypotheses of the committed witnesses
   (`hδnodeW`, `hδauxW`, `hmarginSm`, `hCdom_cls`, `chainW`) are *recovered* from `dirKL_schedule_guards` (their statements are definitionally the fields of `DirKLScheduleGuards`).
2. **Non-vacuity at `κ = 1/64`, `κ_mix = 1`** (the regime of the propagation batch): the construction of `S2` is repeated for an arbitrary `DirApproxConsts XX` (`S2x XX`); for
   `XX = Xk (1/64)` (`κ = 1/64`, `c_cov = κ/12`, `κ_mix = 1`, `c_m = 1/32`, `C_m = 16`) the schedule has a non-empty coarse range `h_f < h_c` at a large `d⋆` (`d⋆ = N²`, `N` large),
   satisfies `DirKLSchedCal`, and `dirKL_schedule_guards` applies at `h = h_c`. -/

set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards.Witness
open SqrtDiffusion SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Algorithm.DirectApprox.CompExists SqrtDiffusion.Algorithm.DirectApprox.SchedExists SqrtDiffusion.Predictor SqrtDiffusion.Posterior
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

section Param

variable (XX : DirApproxConsts)

noncomputable def AAx : RetainedAnalysis :=
  { A0 XX with
    Cres := 352
    Cpoly := cpolyN
    one_le_Cres := by norm_num
    two_le_Cpoly := by unfold cpolyN; omega }

theorem bndx : DirApproxAnalysisBounds (AAx XX) XX where
  Kl_ge := (KLAsmWitness.boundsG XX).Kl_ge
  Kest_le := (KLAsmWitness.boundsG XX).Kest_le
  ml_ge := (KLAsmWitness.boundsG XX).ml_ge
  COmega_ge := (KLAsmWitness.boundsG XX).COmega_ge
  θ_le := (KLAsmWitness.boundsG XX).θ_le
  θ_le_fine := (KLAsmWitness.boundsG XX).θ_le_fine

noncomputable abbrev ccx : Constants := c3 cBase (AAx XX) XX

noncomputable def Nbigx : ℕ := Classical.choose (KLAsmWitness.exists_big (ccx XX).CL1 (ccx XX).one_le_CL1 (ccx XX).CL2)

theorem Nbig_specx : 8 ≤ (Nbigx XX) ∧ (3 * (ccx XX).CL1 * Real.log (Nbigx XX)) ^ (2 * (ccx XX).CL2) ≤ ((Nbigx XX) : ℝ) / 4 ∧
      (3 * (ccx XX).CL1 * Real.log (Nbigx XX)) ^ (2 * (ccx XX).CL2 + 1) ≤ ((Nbigx XX) : ℝ) ^ 2 / 2 :=
  Classical.choose_spec (KLAsmWitness.exists_big (ccx XX).CL1 (ccx XX).one_le_CL1 (ccx XX).CL2)

noncomputable def dataBx : ProblemData where
  d := (Nbigx XX) ^ 2
  delta := 1
  xi := 1 / 8
  dstar := (((Nbigx XX) ^ 2 : ℕ) : ℝ)
  two_le_d := by
    have := ((Nbig_specx XX)).1
    nlinarith
  delta_pos := by norm_num
  delta_le_one := le_rfl
  xi_pos := by norm_num
  xi_lt_quarter := by norm_num
  one_le_dstar := by
    have := ((Nbig_specx XX)).1
    have : 1 ≤ (Nbigx XX) ^ 2 := by nlinarith
    exact_mod_cast this
  dstar_le_d := le_rfl

noncomputable def schedBx : ReferenceSchedule (ccx XX) (dataBx XX) where
  n0 := ((Nbigx XX) : ℝ)
  sqrt_dstar_le := by
    show Real.sqrt (((Nbigx XX) ^ 2 : ℕ) : ℝ) ≤ (Nbigx XX)
    push_cast
    rw [Real.sqrt_sq (by positivity)]
  n0_le_dstar := by
    show ((Nbigx XX) : ℝ) ≤ (((Nbigx XX) ^ 2 : ℕ) : ℝ)
    have := ((Nbig_specx XX)).1
    have : (Nbigx XX) ≤ (Nbigx XX) ^ 2 := by nlinarith
    exact_mod_cast this

noncomputable def S2x : DirApproxSchedData where
  c := (ccx XX)
  data := (dataBx XX)
  sched := (schedBx XX)
  A := (AAx XX)
  X := XX
  cal := exists_calibration cBase (AAx XX) XX
  bounds := (bndx XX)

theorem S2x_hF_lt_hC : (S2x XX).hF < (S2x XX).hC := by
  obtain ⟨hN8, hA, hB⟩ := (Nbig_specx XX)
  set N : ℝ := ((Nbigx XX) : ℝ) with hNdef
  have hN : (8 : ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN8
  have hN0 : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  -- L0 ≤ 3 log N
  have hL0 : (S2x XX).sched.common.L0 ≤ 3 * Real.log N := by
    unfold Common.L0
    show Real.log ((((Nbigx XX) ^ 2 : ℕ) : ℝ) / (Real.sqrt 1 * (1 / 8))) ≤ 3 * Real.log N
    have e : (((Nbigx XX) ^ 2 : ℕ) : ℝ) / (Real.sqrt 1 * (1 / 8)) = 8 * N ^ 2 := by
      push_cast; rw [Real.sqrt_one]; field_simp; rfl
    rw [e]
    have h1 : 8 * N ^ 2 ≤ N ^ 3 := by nlinarith [sq_nonneg N]
    calc Real.log (8 * N ^ 2) ≤ Real.log (N ^ 3) := Real.log_le_log (by positivity) h1
      _ = 3 * Real.log N := by rw [Real.log_pow]; norm_num
  have hL0p : 0 < (S2x XX).sched.common.L0 := (S2x XX).sched.common.L0_pos
  have hc1 : (1 : ℝ) ≤ (ccx XX).CL1 := (ccx XX).one_le_CL1
  have hL1def : (S2x XX).sched.common.L1 = (ccx XX).CL1 * (S2x XX).sched.common.L0 := rfl
  have hL1p : 0 < (S2x XX).sched.common.L1 := (S2x XX).sched.common.L1_pos
  have hL1le : (S2x XX).sched.common.L1 ≤ 3 * (ccx XX).CL1 * Real.log N := by
    rw [hL1def]; nlinarith
  set L1 := (S2x XX).sched.common.L1 with hL1
  have hL2def : (S2x XX).sched.common.L2 = L1 ^ (ccx XX).CL2 := rfl
  have hL2sq : (S2x XX).sched.common.L2 ^ 2 ≤ N / 4 := by
    rw [hL2def, ← pow_mul, mul_comm]
    exact (pow_le_pow_left₀ hL1p.le hL1le _).trans hA
  have hL12 : L1 * (S2x XX).sched.common.L2 ^ 2 ≤ N ^ 2 / 2 := by
    have e : L1 * (S2x XX).sched.common.L2 ^ 2 = L1 ^ (2 * (ccx XX).CL2 + 1) := by rw [hL2def]; ring
    rw [e]
    exact (pow_le_pow_left₀ hL1p.le hL1le _).trans hB
  have hL2p : 0 < (S2x XX).sched.common.L2 := (S2x XX).sched.common.L2_pos
  have hd1 : (S2x XX).sched.common.d1 = N ^ 2 + L1 := by
    show (((Nbigx XX) ^ 2 : ℕ) : ℝ) + L1 = N ^ 2 + L1
    push_cast; rfl
  have hn0 : (S2x XX).sched.n0 = N := rfl
  show (S2x XX).sched.hF < (S2x XX).sched.hC
  unfold ReferenceSchedule.hF ReferenceSchedule.hC
  rw [hn0]
  have hd2 : (S2x XX).sched.common.d2 = (S2x XX).sched.common.L2 * (S2x XX).sched.common.d1 := rfl
  apply one_div_lt_one_div_of_lt (by positivity)
  rw [hd2]
  set L2 := (S2x XX).sched.common.L2
  have key : (N + L1) * L2 ^ 2 < (S2x XX).sched.common.d1 := by
    rw [hd1]
    have : (N + L1) * L2 ^ 2 = N * L2 ^ 2 + L1 * L2 ^ 2 := by ring
    have h2 : N * L2 ^ 2 ≤ N * (N / 4) := mul_le_mul_of_nonneg_left hL2sq hN0.le
    nlinarith
  have : (N + L1) * L2 ^ 7 = L2 ^ 5 * ((N + L1) * L2 ^ 2) := by ring
  rw [this]
  calc L2 ^ 5 * ((N + L1) * L2 ^ 2) < L2 ^ 5 * (S2x XX).sched.common.d1 :=
        mul_lt_mul_of_pos_left key (by positivity)
    _ = L2 ^ 4 * (L2 * (S2x XX).sched.common.d1) := by ring





end Param

/-- The test constants of the witness with a free critical factor `κ ∈ (0, 3/11]` (`c_cov = κ/12`, `κ_mix = 1`, `c_m = 1/32`, `C_m = 16`). -/
def Xk (κ : ℝ) (h0 : 0 < κ) (h1 : κ ≤ 3 / 11) : DirApproxConsts :=
  { X0 with
    κ := κ
    κ_pos := h0
    κ_le := h1
    cCov := κ / 12
    cCov_pos := by positivity
    cCov_le := le_rfl
    cm := 1 / 32
    Cm := 16
    cm_pos := by norm_num
    Cm_ge := by norm_num }

theorem Xk_kappa (κ : ℝ) (h0 : 0 < κ) (h1 : κ ≤ 3 / 11) : (Xk κ h0 h1).κ = κ := rfl
theorem Xk_kappaMix (κ : ℝ) (h0 : 0 < κ) (h1 : κ ≤ 3 / 11) : (Xk κ h0 h1).κmix = 1 := rfl

theorem compBounds_x (XX : DirApproxConsts) : DirApproxCompBounds (S2x XX).A where
  CL_ge := by show (1 : ℝ) ≤ 11; norm_num
  Kest_ge := by show (1 : ℝ) ≤ 1; norm_num
  Cres_ge := by show 2 * (176 : ℝ) ≤ 352; norm_num
  Cpoly_ge := prefactor_le_cpoly

theorem compExtra_x (XX : DirApproxConsts) : DirApproxCompExtra (S2x XX).c := by
  show DirApproxCompExtra (c3 cBase (AAx XX) XX)
  have h1 : (preC cBase (AAx XX) XX).CL1 ≤ (c3 cBase (AAx XX) XX).CL1 :=
    (calibrateRetained_ge (preC cBase (AAx XX) XX) (AAx XX)).2.2.trans (c3_CL1_ge_c1 cBase (AAx XX) XX)
  have h2 : cBase.CL1 ≤ (preC cBase (AAx XX) XX).CL1 := le_max_left _ _
  have h3 : 32 * Real.sqrt (Posterior.interpolationRemainderConstant 2) ≤ cBase.CL1 := le_max_right _ _
  unfold DirApproxCompExtra
  linarith

/-- **`DirKLSchedCal` holds for the constructed schedule at every `DirApproxConsts` with `κ_mix ≥ 1/4 + c_rep + 8/𝔏₁`** (here `κ_mix = 1`). -/
theorem cal_x (XX : DirApproxConsts) (hmix : 1 ≤ XX.κmix) : DirKLSchedCal (S2x XX) where
  compBounds := compBounds_x XX
  compExtra := compExtra_x XX
  κmix_lower := by
    have h := (S2x XX).L1_ge
    have hL : 0 < (S2x XX).L1 := (S2x XX).L1_pos
    show 1 / 4 + dirKLRepConst + 8 / (S2x XX).L1 ≤ XX.κmix
    have h8 : 8 / (S2x XX).L1 ≤ 1 / 2 := by
      rw [div_le_iff₀ hL]
      nlinarith
    have hr := dirKLRepConst_le
    linarith

/-- The committed schedule `S2` is the construction `S2x` at the committed constants `XX`. -/
theorem S2_eq : S2x KLAsmWitness.XX = KLAsmWitness.S2 := rfl

/-- The committed schedule satisfies `DirKLSchedCal` and `DirKLSchedCalLast`. -/
theorem cal_S2 : DirKLSchedCal KLAsmWitness.S2 := cal_x KLAsmWitness.XX (le_refl 1)

theorem calLast_S2 : DirKLSchedCalLast KLAsmWitness.S2 := ⟨rfl, rfl⟩

theorem calLast_x (κ : ℝ) (h0 : 0 < κ) (h1 : κ ≤ 3 / 11) : DirKLSchedCalLast (S2x (Xk κ h0 h1)) := ⟨rfl, rfl⟩

/-! ### Recovering the committed witness's scalar lemmas from `dirKL_schedule_guards` -/

section Recover

open KLAsmWitness KLAsmWitness.Small KLAsmWitness.Small.Cls

/-- The bundle at the committed schedule `S2`, `h = h_c`, `ϑ = 1/10400`, `L = 𝔏₁`, `c = 1`, `C_d = C_{cand} e²`. -/
theorem guards_S2 : DirKLScheduleGuards S2 S2.hC (1 / 10400) S2.L1 1 (dirKLCandConst S2 * Real.exp 2) :=
  dirKL_schedule_guards cal_S2 S2_hF_le_hC le_rfl (by norm_num) (by norm_num) S2.L1_pos one_pos
    le_rfl (by rw [div_le_one S2.L1_pos]; linarith [S2.L1_ge]) le_rfl

/-- `hδnodeW` (the committed witness) is the field `hδnode` of the general bundle. -/
example (s : ℝ) : type_of% (hδnodeW s) := guards_S2.hδnode

example (s : ℝ) : type_of% (hδauxW s) := guards_S2.hδaux

example (s : ℝ) : type_of% (hmarginSm s) := guards_S2.hmargin

example : type_of% (@hCdom_cls) := fun e he => guards_S2.hCdom e he

/-- The committed `chainW` is recovered from `guards_S2.chain` (at `klSched`, whose median tolerance is `c_rep/𝔏₂`): its certificate level `k₀` is at least that of `klSm` (median tolerance `1/(𝔏₁𝔏₂) ≤ c_rep/𝔏₂`). -/
example (s : ℝ) : type_of% (chainW s) :=
  have g := guards_S2.chain
  have hk : klSm.k0 Pc hc0 ≤ (klSched S2 S2.hC).k0 Pc hc0 := by
    unfold DirKLKLParams.k0
    have hL1 := S2.L1_ge
    have hL2 := S2.L2_pos
    have hη : klSm.η ≤ (klSched S2 S2.hC).η := by
      show (1 / S2.L1) / S2.L2 ≤ dirKLRepConst / S2.L2
      have h16 : 1 / S2.L1 ≤ 1 / 104 := one_div_le_one_div_of_le (by norm_num) hL1
      have hr : dirKLRepConst = 1 / 64 := rfl
      exact div_le_div_of_nonneg_right (by linarith) hL2.le
    have e3 : Tests.klDyadicLower klSm.κ klSm.K0 klSm.d1 hc0 =
        Tests.klDyadicLower (klSched S2 S2.hC).κ (klSched S2 S2.hC).K0 (klSched S2 S2.hC).d1 hc0 := rfl
    have e4 : klSm.δ = (klSched S2 S2.hC).δ := rfl
    rw [e3, e4]
    linarith
  ⟨g.hPJ, g.p, g.hC, g.hc0, g.hc1, g.hρ, g.hκ, g.hstart_exp, g.hexp_chain, g.hκn, g.hcn0, g.hcn, g.hEc, g.hδ,
    by have := g.hrate; linarith, g.hεn, g.hKn, g.hεnB⟩

example (s : ℝ) : type_of% (dispW s) := guards_S2.disp

end Recover

/-! ### Non-vacuity at `κ = 1/64`, `κ_mix = 1` -/

/-- The constants of the propagation regime: `κ = 1/64`, `κ_mix = 1`. -/
def X64 : DirApproxConsts := Xk (1 / 64) (by norm_num) (by norm_num)

/-- The schedule of `X64` at a large `d⋆`. -/
def S64 : DirApproxSchedData := S2x X64

theorem S64_kappa : S64.X.κ = 1 / 64 := rfl
theorem S64_kappaMix : S64.X.κmix = 1 := rfl

/-- The coarse range `h_f < h_c` of `S64` is non-empty (`d⋆ = N²` with `N` large). -/
theorem S64_hF_lt_hC : S64.hF < S64.hC := S2x_hF_lt_hC X64

theorem cal_S64 : DirKLSchedCal S64 := cal_x X64 (le_refl 1)

theorem calLast_S64 : DirKLSchedCalLast S64 := calLast_x _ _ _

theorem S64_one_lt_n0 : (1 : ℝ) ≤ S64.sched.n0 := S64.sched.retainedCal_one_le_n0

/-- `dirKL_schedule_guards` applies at `κ = 1/64`, `κ_mix = 1`, `h = h_c`, `ϑ = 1/10400`. -/
theorem guards_S64 : DirKLScheduleGuards S64 S64.hC (1 / 10400) S64.L1 1 (dirKLCandConst S64 * Real.exp 2) :=
  dirKL_schedule_guards cal_S64 S64_hF_lt_hC.le le_rfl (by norm_num) (by norm_num) S64.L1_pos one_pos
    le_rfl (by rw [div_le_one S64.L1_pos]; linarith [S64.L1_ge]) le_rfl

/-- ... and at `h = h_f` (the lower end of the coarse window). -/
theorem guards_S64_hF : DirKLScheduleGuards S64 S64.hF (1 / 10400) S64.L1 1 (dirKLCandConst S64 * Real.exp 2) :=
  dirKL_schedule_guards cal_S64 le_rfl S64_hF_lt_hC.le (by norm_num) (by norm_num) S64.L1_pos one_pos
    le_rfl (by rw [div_le_one S64.L1_pos]; linarith [S64.L1_ge]) le_rfl

end SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards.Witness
