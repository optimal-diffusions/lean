import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLParamTable
import SqrtDiffusion.Parameters.V3ArithBasic

/-! # The v3 parameter table: `EarlyChoiceV3`

`docs/implementation/V3-arith.md`.

`EarlyChoiceV3` extends the T5 table `EarlyChoice` (constants `C_*, κ, c_cov, ...`, analysis constants, `c_a, C_0, C_T, C_clip`, and the base values of
`C_{𝔏₂}, C_W, C_loc, C_{𝔏₁}`) by the constants of the claims that the T5 table does not collect, in the order of choice of `app:parameters`:

1. **before `C_{𝔏₂}`** (`V3Consts`): the virtual margin `c_v` (`hcv : c_v ≤ κ/32000`, the hypothesis of `rejection_of_virtual_certs`), the constant `C_A` of Claim A (`C_A/η`),
   the constant `C_a` of `a_loc = C_a(e^{-𝔏₁} + ξ²/(𝔏₁^{C_tv}W²))`, the exponent `C_tv`, the constant `C_x` of `ξ²/(C_x W)` in Claim C;
   the constant `C_M` of the prescribed cap (`thm:kl`);
2. **`C_{𝔏₁}` last**: `hCL1_v3 : v3CL1Min ... ≤ C_{𝔏₁}`, a single lower bound (a `max` of the explicit requirements `reqAux, reqExp, reqLoc, reqTail, reqLC, reqCA`) in terms of the already
   chosen `C_0, C_{𝔏₂}, C_W, C_T, c_a, C_*, κ_p, c_cov, c_v, C_A, C_a, C_x`, none of which depends on the base of `C_{𝔏₁}` (`CL1_free`, by `rfl`);
3. **after `C_{𝔏₁}`**: the exponent `𝖻` and the constant `C_B` of `B = C_B √(d⋆/n₀) 𝔏₀^𝖻` (`C_{𝔏₂}·13 ≤ 2𝖻`, `C_{𝔏₁}^{13 C_{𝔏₂}} ≤ C_B²`, `𝖻, C_B ≥ 1`).

`EarlyChoiceV3.ofEarly` builds such a table over every `EarlyChoice` by raising only the base of `C_{𝔏₁}` (`exists_universal_tableV3`).
-/

noncomputable section
namespace SqrtDiffusion.Parameters.V3Arith

open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
open SqrtDiffusion.Algorithm.DirectApprox.SchedExists

/-- The requirement `max (4e/θ) (3 log K/θ) (6m/θ)²` of `Common.arith_mul_exp_le` on `C_{𝔏₁}`. -/
def budgetReq (θ K : ℝ) (m e : ℕ) : ℝ :=
  max (4 * (e : ℝ) / θ) (max (3 * Real.log K / θ) ((6 * (m : ℝ) / θ) ^ 2))

/-- The absolute constants of the claims, chosen before `C_{𝔏₂}` (the document's generic `C` in `eq:local-error`, Claim C). -/
structure V3Consts where
  /-- the virtual margin `c_v` -/
  cv : ℝ
  /-- `C_A` of Claim A: `(C_A/η) 𝔼∫ ‖m̂-m‖²` -/
  CA : ℝ
  /-- `C_a` of `a_loc = C_a (e^{-𝔏₁} + ξ²/(𝔏₁^{C_tv} W²))` -/
  Caloc : ℝ
  /-- `C_x` of Claim C: `ξ²/(C_x W)` -/
  Cx : ℝ
  /-- `C_tv`: the local total variation accuracy is `ξ²/(𝔏₁^{C_tv}W²)` -/
  Ctv : ℕ
  cv_pos : 0 < cv
  CA_nonneg : 0 ≤ CA
  Caloc_nonneg : 0 ≤ Caloc
  one_le_Cx : 1 ≤ Cx
  one_le_Ctv : 1 ≤ Ctv

/-- `C_u = C_T + C_{𝔏₂} + C_W + 8`, the window constant `L_u ≤ C_u 𝔏₁` (`Common.reservation_window_le_linear`). -/
def Cu (c : Constants) : ℝ := c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8

/-- `K = 256 C₀⁴ C_dom/(c_cov² c_a) + 1152 e³ C₀/(c_a c_rep²)`, the coefficient `dirKLPredScoreConst` (an absolute constant). -/
def predConst (c : Constants) (X : DirApproxConsts) : ℝ :=
  256 * c.C0 ^ 4 * (Real.exp (1 + 624 * Posterior.interpolationRemainderConstant 2 * (c.C0 + 1) ^ 4) * Real.exp 2) /
      (X.cCov ^ 2 * c.ca) +
    1152 * Real.exp 3 * c.C0 / (c.ca * Algorithm.DirectApprox.KLSchedGuards.dirKLRepConst ^ 2)

/-- The exponential rate `c_* = min {1/16, log κ_p}` of the randomization tails (`dirKLMsRate`). -/
def rate (X : DirApproxConsts) : ℝ := min (1 / 16) (Real.log X.κp)

/-- The constant of the bound `τ ≤ K_τ 𝔏₂⁷ 𝔡₂ e^{-c_*𝔏₁}` of `exceptionTail`. -/
def tailConst (c : Constants) : ℝ := (2 * (c.CL2 : ℝ) + 5) * Cu c * (4513 * c.C0 ^ 4) + 5 + Cu c

/-- `A C_* J⁴ ≤ √(c_v 𝔏₂)/4` (`AuxDisplacementSmall`). -/
def reqAux (c : Constants) (X : DirApproxConsts) (P : V3Consts) : ℝ :=
  64 * Parameters.coarseTrajectoryA * X.Cstar * c.C0 ^ 4 / P.cv

/-- `e^{-𝔏₁} ≤ h_f²`: `𝔏₂⁸ 𝔡₂² e^{-𝔏₁} ≤ e² 𝔏₁^{10C_{𝔏₂}+2} e^{2𝔏₀} e^{-𝔏₁} ≤ 1`. -/
def reqExp (c : Constants) : ℝ := budgetReq 1 (Real.exp 2) (10 * c.CL2 + 2) 2

/-- `W a_loc ≤ ξ²`. -/
def reqLoc (c : Constants) (P : V3Consts) : ℝ :=
  max (2 * P.Caloc) (budgetReq 1 (4 * Real.exp 1 * (1 + P.Caloc)) (c.CL2 + c.CW + 1) 3)

/-- `τ ≤ ξ²/(C_x W)`. -/
def reqTail (c : Constants) (X : DirApproxConsts) (P : V3Consts) : ℝ :=
  budgetReq (rate X) (2 * P.Cx * tailConst c * Real.exp 2) (c.CW + 9 * c.CL2 + 2) 4

/-- `L_C ≤ 𝔏₂¹²` where `L_C = ((2C_{𝔏₂}+5) C_u K + 10 + 2C_u) 𝔏₂¹¹`. -/
def reqLC (c : Constants) (X : DirApproxConsts) : ℝ :=
  (2 * (c.CL2 : ℝ) + 5) * Cu c * predConst c X + 10 + 2 * Cu c

/-- `C_A C_u ≤ 𝔏₂` (the margin `C_A L_u/η ≤ B²`). -/
def reqCA (c : Constants) (P : V3Consts) : ℝ := P.CA * Cu c

/-- **The lower bound on `C_{𝔏₁}`** ("once `C_{𝔏₁}` is large"), in terms of the constants chosen before it. -/
def v3CL1Min (c : Constants) (X : DirApproxConsts) (P : V3Consts) : ℝ :=
  max (reqAux c X P) (max (reqExp c) (max (reqLoc c P) (max (reqTail c X P) (max (reqLC c X) (reqCA c P)))))

theorem reqAux_le (c : Constants) (X : DirApproxConsts) (P : V3Consts) : reqAux c X P ≤ v3CL1Min c X P := le_max_left _ _
theorem reqExp_le (c : Constants) (X : DirApproxConsts) (P : V3Consts) : reqExp c ≤ v3CL1Min c X P :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem reqLoc_le (c : Constants) (X : DirApproxConsts) (P : V3Consts) : reqLoc c P ≤ v3CL1Min c X P :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
theorem reqTail_le (c : Constants) (X : DirApproxConsts) (P : V3Consts) : reqTail c X P ≤ v3CL1Min c X P :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
theorem reqLC_le (c : Constants) (X : DirApproxConsts) (P : V3Consts) : reqLC c X ≤ v3CL1Min c X P :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
theorem reqCA_le (c : Constants) (X : DirApproxConsts) (P : V3Consts) : reqCA c P ≤ v3CL1Min c X P :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))

/-- **The v3 table**: the T5 table `EarlyChoice`, the constants of the claims (`P`), `c_v`, `C_M`, the lower bound on `C_{𝔏₁}`, and `𝖻, C_B` (chosen last). -/
structure EarlyChoiceV3 extends EarlyChoice where
  P : V3Consts
  /-- `c_v ≤ κ/32000` (`rejection_of_virtual_certs`) -/
  hcv : P.cv ≤ X.κ / 32000
  /-- the constant `C_M` of the prescribed cap -/
  CM : ℝ
  CM_pos : 0 < CM
  /-- `C_{𝔏₁}` large -/
  hCL1_v3 : v3CL1Min (c3 c0 A X) X P ≤ (c3 c0 A X).CL1
  /-- the exponent `𝖻` and the constant `C_B` of `B = C_B √(d⋆/n₀) 𝔏₀^𝖻` -/
  bexp : ℕ
  CB : ℝ
  one_le_bexp : 1 ≤ bexp
  one_le_CB : 1 ≤ CB
  hbexp : 13 * (c3 c0 A X).CL2 ≤ 2 * bexp
  hCB : (c3 c0 A X).CL1 ^ (13 * (c3 c0 A X).CL2) ≤ CB ^ 2

namespace EarlyChoiceV3

variable (T : EarlyChoiceV3)

/-- The calibrated constants (as in `EarlyChoice.c`). -/
abbrev c : Constants := T.toEarlyChoice.c

theorem c_eq : T.c = c3 T.c0 T.A T.X := rfl

/-- `C_{𝔏₂} ≥ 32` (`C_{𝔏₂} ≥ 2(m_l + C_Ω + 4)`, `m_l ≥ 4`, `C_Ω ≥ m_l + 4`). -/
theorem CL2_ge : 32 ≤ T.c.CL2 := by
  have h1 : T.c.CL2 = max T.c0.CL2 (max 4 (2 * (T.A.ml + T.A.COmega + 4))) := by
    show (c3 T.c0 T.A T.X).CL2 = _
    rw [c3_CL2, c1_CL2]
  have hb := T.bounds
  have h2 := hb.ml_ge
  have h3 := hb.COmega_ge
  rw [h1]
  exact le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))

theorem CL1_ge : v3CL1Min T.c T.X T.P ≤ T.c.CL1 := T.hCL1_v3

end EarlyChoiceV3

/-! ### Existence over every T5 table -/

section Exists

variable (T0 : EarlyChoice)

/-- The default constants of the claims (`C_A = C_a = C_x = 1`, `C_tv = 1`, `c_v = κ/32000`). -/
def defaultConsts (X : DirApproxConsts) : V3Consts where
  cv := X.κ / 32000
  CA := 1
  Caloc := 1
  Cx := 1
  Ctv := 1
  cv_pos := by have := X.κ_pos; positivity
  CA_nonneg := by norm_num
  Caloc_nonneg := by norm_num
  one_le_Cx := le_rfl
  one_le_Ctv := le_rfl

/-- The base constants with the base of `C_{𝔏₁}` raised to at least `K`. -/
def raiseBase (c0 : Constants) (K : ℝ) : Constants :=
  { c0 with CL1 := max c0.CL1 K, one_le_CL1 := c0.one_le_CL1.trans (le_max_left _ _) }

theorem c3_CL1_ge_base (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) :
    c0.CL1 ≤ (c3 c0 A X).CL1 := by
  have h1 : (preC c0 A X).CL1 ≤ (c3 c0 A X).CL1 :=
    (calibrateRetained_ge (preC c0 A X) A).2.2.trans (c3_CL1_ge_c1 c0 A X)
  exact (le_max_left _ _).trans h1

/-- The requirement only depends on the fields of the calibrated constants other than `C_{𝔏₁}`. -/
theorem CL1_free (c0 : Constants) (A : RetainedAnalysis) (X : DirApproxConsts) (K : ℝ) (P : V3Consts) :
    v3CL1Min (c3 (raiseBase c0 K) A X) X P = v3CL1Min (c3 c0 A X) X P := rfl

/-- **The v3 table over a T5 table, for arbitrary constants of the claims**: raise the base of `C_{𝔏₁}` above the requirement and choose `𝖻, C_B` last. -/
def EarlyChoiceV3.ofEarlyWith (P : V3Consts) (hcv : P.cv ≤ T0.X.κ / 32000) (CM : ℝ) (hCM : 0 < CM) : EarlyChoiceV3 :=
  let K := v3CL1Min (c3 T0.c0 T0.A T0.X) T0.X P
  let T1 : EarlyChoice := T0.withBase (raiseBase T0.c0 K) (T0.hCL1.trans (le_max_left _ _))
  have hCL1 : v3CL1Min (c3 T1.c0 T1.A T1.X) T1.X P ≤ (c3 T1.c0 T1.A T1.X).CL1 := by
    have e : v3CL1Min (c3 T1.c0 T1.A T1.X) T1.X P = K := rfl
    rw [e]
    exact (le_max_right _ _).trans (c3_CL1_ge_base (raiseBase T0.c0 K) T0.A T0.X)
  have h1 : 1 ≤ (c3 T1.c0 T1.A T1.X).CL1 := (c3 T1.c0 T1.A T1.X).one_le_CL1
  { toEarlyChoice := T1
    P := P
    hcv := hcv
    CM := CM
    CM_pos := hCM
    hCL1_v3 := hCL1
    bexp := 13 * (c3 T1.c0 T1.A T1.X).CL2
    CB := Real.sqrt ((c3 T1.c0 T1.A T1.X).CL1 ^ (13 * (c3 T1.c0 T1.A T1.X).CL2))
    one_le_bexp := by
      have := (c3 T1.c0 T1.A T1.X).one_le_CL2
      omega
    one_le_CB := Real.one_le_sqrt.2 (one_le_pow₀ h1)
    hbexp := by omega
    hCB := by rw [Real.sq_sqrt (by positivity)] }

/-- The v3 table over a T5 table with the default constants of the claims. -/
def EarlyChoiceV3.ofEarly : EarlyChoiceV3 :=
  EarlyChoiceV3.ofEarlyWith T0 (defaultConsts T0.X) le_rfl 1 one_pos

/-- **Existence of the v3 table over every T5 table and for arbitrary constants of the claims** (`c_v`, `C_A`, `C_a`, `C_x`, `C_tv`, `C_M`): only the base of `C_{𝔏₁}` is raised. -/
theorem exists_tableV3_with (P : V3Consts) (hcv : P.cv ≤ T0.X.κ / 32000) (CM : ℝ) (hCM : 0 < CM) :
    ∃ T : EarlyChoiceV3, T.P = P ∧ T.CM = CM ∧ T.X = T0.X ∧ T.A = T0.A :=
  ⟨EarlyChoiceV3.ofEarlyWith T0 P hcv CM hCM, rfl, rfl, rfl, rfl⟩

/-- **Existence of the v3 table**. -/
theorem exists_universal_tableV3 : Nonempty EarlyChoiceV3 := ⟨EarlyChoiceV3.ofEarly earlyChoice64⟩

end Exists

end SqrtDiffusion.Parameters.V3Arith
