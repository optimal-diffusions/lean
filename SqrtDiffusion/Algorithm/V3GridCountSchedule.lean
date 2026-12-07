import SqrtDiffusion.Algorithm.V3GridCount
import SqrtDiffusion.Algorithm.V3GridSchedule
import SqrtDiffusion.Parameters.DirApproxSchedScales

/-! # `prop:count`: `W_0 ≤ n₀ 𝔏₂^C` and `E (Q_good - W_0)² ≤ V_0 = d⋆ 𝔏₂^{C_V}` for the schedule `eq:schedule`

`docs/implementation/V3-grid.md`; `top_down_proof.tex`, proof of `prop:count`.

* `W0_le`: `W_0 ≤ n₀ 𝔏₂^{C_W0}` with the explicit `C_W0 = C_loc + 2 + 7C_{𝔏₂} + ⌈2B+5⌉`, `B = C_T + C_{𝔏₂} + C_W + 8`
  (`V3GridSchedule.W0_lt`, `L_u ≤ B 𝔏₁`).
* `Qgood_second_moment`: assuming the document's `eq:virtual-failures`,
  `E 𝓕_h ≤ 𝔏₂^{C_vf}(1+L_u)(d⋆ h + e^{-c𝔏₁}/h)` for every coarse length `h = h_c/2^i`, together with the condition
  `𝔡₂² 𝔏₂⁸ e^{-c𝔏₁} ≤ 1` of the document ("once `C_{𝔏₁}` is large", i.e. `e^{-c𝔏₁} ≤ h_f²`),
  `E (Q_good - W_0)² ≤ d⋆ 𝔏₂^{C_V}`, `C_V = 2C_loc + 4 + C_vf + ⌈72 B (1+B)⌉`.
-/

noncomputable section
open Finset MeasureTheory SqrtDiffusion.Parameters
open scoped Classical

namespace SqrtDiffusion.Algorithm
namespace V3GridCountSchedule

/-- The exponent `C_W0` of `W_0 ≤ n₀ 𝔏₂^{C_W0}`. -/
def CW0 (c : Constants) : ℕ :=
  c.Cloc + 2 + c.CL2 * 7 + ⌈2 * (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8) + 5⌉₊

/-- The exponent `C_V` of `V_0 = d⋆ 𝔏₂^{C_V}`, for the exponent `C_vf` of `eq:virtual-failures`. -/
def CV (c : Constants) (Cvf : ℕ) : ℕ :=
  2 * c.Cloc + 4 + Cvf +
    ⌈72 * (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8) * (1 + (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8))⌉₊

variable (S : DirApproxSchedData)

theorem two_le_L2 : (2 : ℝ) ≤ S.L2 := by have := S.sixteen_le_L2; linarith

theorem pow_L1_le_pow_L2 (k : ℕ) : S.L1 ^ k ≤ S.L2 ^ k :=
  pow_le_pow_left₀ S.L1_pos.le S.L1_le_L2 k

/-- A constant `K ≥ 0` is at most `𝔏₂^{⌈K⌉}`. -/
theorem const_le_L2_pow {K : ℝ} (_hK : 0 ≤ K) : K ≤ S.L2 ^ ⌈K⌉₊ := by
  have h1 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have h2 : (⌈K⌉₊ : ℝ) < 2 ^ ⌈K⌉₊ := by exact_mod_cast Nat.lt_two_pow_self
  have h3 : (2 : ℝ) ^ ⌈K⌉₊ ≤ S.L2 ^ ⌈K⌉₊ := pow_le_pow_left₀ (by norm_num) (two_le_L2 S) _
  linarith

/-- **`W_0 ≤ n₀ 𝔏₂^C`** (first paragraph of the proof of `prop:count`). -/
theorem W0_le :
    (V3Grid.ofReference S.sched).W0 S.sched.common.localAllowance ≤
      S.sched.n0 * S.L2 ^ CW0 S.c := by
  have h := (V3GridSchedule.W0_lt S.sched).le
  set K : ℝ := 2 * (S.c.CT + (S.c.CL2 : ℝ) + (S.c.CW : ℝ) + 8) + 5 with hK
  have hK0 : 0 ≤ K := by have := S.c.one_le_CT; positivity
  have h1 := const_le_L2_pow S hK0
  have h2 := pow_L1_le_pow_L2 S (S.c.Cloc + 2 + S.c.CL2 * 7)
  have hn := S.sched.n0_pos
  have hL := S.L2_pos
  have e : S.L2 ^ CW0 S.c = S.L2 ^ ⌈K⌉₊ * S.L2 ^ (S.c.Cloc + 2 + S.c.CL2 * 7) := by
    have hc : CW0 S.c = ⌈K⌉₊ + (S.c.Cloc + 2 + S.c.CL2 * 7) := by
      simp only [CW0, hK]; omega
    rw [hc, pow_add]
  rw [e]
  refine h.trans ?_
  have : K * S.sched.n0 * S.sched.common.L1 ^ (S.c.Cloc + 2 + S.c.CL2 * 7) ≤
      S.sched.n0 * (S.L2 ^ ⌈K⌉₊ * S.L2 ^ (S.c.Cloc + 2 + S.c.CL2 * 7)) := by
    have hp1 : 0 ≤ S.sched.common.L1 ^ (S.c.Cloc + 2 + S.c.CL2 * 7) := by
      have := S.L1_pos; positivity
    calc K * S.sched.n0 * S.sched.common.L1 ^ (S.c.Cloc + 2 + S.c.CL2 * 7)
        = S.sched.n0 * (K * S.sched.common.L1 ^ (S.c.Cloc + 2 + S.c.CL2 * 7)) := by ring
      _ ≤ S.sched.n0 * (S.L2 ^ ⌈K⌉₊ * S.L2 ^ (S.c.Cloc + 2 + S.c.CL2 * 7)) := by
        apply mul_le_mul_of_nonneg_left _ hn.le
        exact mul_le_mul h1 h2 hp1 (by positivity)
  exact this


/-- The document's condition `𝔡₂² 𝔏₂⁸ e^{-c𝔏₁} ≤ 1` ("once `C_{𝔏₁}` is large"), i.e. `e^{-c𝔏₁} ≤ h_f²`, in
logarithmic form: `8 log 𝔏₂ + 2 log 𝔡₂ ≤ c 𝔏₁` implies it. -/
theorem exp_le_hF_sq_of_log {cvf : ℝ}
    (h : 8 * Real.log S.L2 + 2 * Real.log S.d2 ≤ cvf * S.L1) :
    Real.exp (-cvf * S.L1) ≤ S.hF ^ 2 := by
  have hL2 := S.L2_pos
  have hd2 := S.d2_pos
  have hx : Real.exp (8 * Real.log S.L2 + 2 * Real.log S.d2) = (S.L2 ^ 4 * S.d2) ^ 2 := by
    rw [Real.exp_add]
    have e1 : (8 : ℝ) * Real.log S.L2 = ((8 : ℕ) : ℝ) * Real.log S.L2 := by norm_num
    have e2 : (2 : ℝ) * Real.log S.d2 = ((2 : ℕ) : ℝ) * Real.log S.d2 := by norm_num
    rw [e1, e2, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hL2, Real.exp_log hd2]
    ring
  have hF : S.hF = 1 / (S.L2 ^ 4 * S.d2) := rfl
  have hle : Real.exp (-cvf * S.L1) ≤ Real.exp (-(8 * Real.log S.L2 + 2 * Real.log S.d2)) :=
    Real.exp_le_exp.2 (by linarith)
  refine hle.trans (le_of_eq ?_)
  rw [Real.exp_neg, hx, hF, one_div, inv_pow]

/-- **`E (Q_good - W_0)² ≤ V_0 = d⋆ 𝔏₂^{C_V}`** (third paragraph of the proof of `prop:count`), assuming
`eq:virtual-failures` and the condition `e^{-c𝔏₁} ≤ h_f²`. -/
theorem Qgood_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (vf : Ω → (Σ _ : ℕ, ℕ) → Prop) (hmeas : ∀ p, MeasurableSet {ω | vf ω p})
    (Cvf : ℕ) (cvf : ℝ)
    (hexp : Real.exp (-cvf * S.L1) ≤ S.hF ^ 2)
    (hE : ∀ i < (V3Grid.ofReference S.sched).fineDepth,
      ∫ ω, (V3Grid.ofReference S.sched).failRV vf i ω ∂μ ≤
        S.L2 ^ Cvf * (1 + (V3Grid.ofReference S.sched).span) *
          (S.data.dstar * (V3Grid.ofReference S.sched).mesh i +
            Real.exp (-cvf * S.L1) / (V3Grid.ofReference S.sched).mesh i)) :
    ∫ ω, ((V3Grid.ofReference S.sched).Qgood S.sched.common.localAllowance (vf ω) -
        (V3Grid.ofReference S.sched).W0 S.sched.common.localAllowance) ^ 2 ∂μ ≤
      S.data.dstar * S.L2 ^ CV S.c Cvf := by
  set G := V3Grid.ofReference S.sched with hG
  set B : ℝ := S.c.CT + (S.c.CL2 : ℝ) + (S.c.CW : ℝ) + 8 with hB
  have hB0 : 0 < B := by have := S.c.one_le_CT; positivity
  have hL1 : 1 ≤ S.L1 := S.one_lt_L1.le
  have hL1p := S.L1_pos
  have hds : 1 ≤ S.data.dstar := S.data.one_le_dstar
  have hspan : G.span ≤ B * S.L1 := V3GridSchedule.span_le S.sched
  have hspan0 := G.span_pos
  have hD := V3GridSchedule.fineDepth_le S.sched
  have hD0 : (0 : ℝ) ≤ G.fineDepth := Nat.cast_nonneg _
  set A : ℝ := S.sched.common.localAllowance with hA
  have hA0 : 0 ≤ A := S.sched.common.localAllowance_pos.le
  have hΛ : 0 ≤ S.L2 ^ Cvf * (1 + G.span) := by have := S.L2_pos; positivity
  have hε : 0 ≤ Real.exp (-cvf * S.L1) := (Real.exp_pos _).le
  have hmain := G.integral_Qgood_sub_W0_sq_le vf μ hmeas A hΛ (by linarith : 0 ≤ S.data.dstar) hε hE
  refine hmain.trans ?_
  -- ε / h_f² ≤ 1
  have hF2 : 0 < G.hF ^ 2 := pow_pos G.hF_pos 2
  have hε1 : Real.exp (-cvf * S.L1) / G.hF ^ 2 ≤ 1 := by
    rw [div_le_one hF2]; exact hexp
  have hsum : S.data.dstar + Real.exp (-cvf * S.L1) / G.hF ^ 2 ≤ 2 * S.data.dstar := by linarith
  -- the factors
  have hA_eq : A = S.L1 ^ S.c.Cloc := rfl
  have h1span : 1 + G.span ≤ (1 + B) * S.L1 := by nlinarith
  have hD2 : (G.fineDepth : ℝ) ^ 2 ≤ 9 * S.L1 ^ 2 := by
    have := pow_le_pow_left₀ hD0 hD 2; nlinarith
  have hLam : S.L2 ^ Cvf * (1 + G.span) * G.span ≤ S.L2 ^ Cvf * ((1 + B) * S.L1 * (B * S.L1)) := by
    have hL2c : 0 ≤ S.L2 ^ Cvf := by have := S.L2_pos; positivity
    calc S.L2 ^ Cvf * (1 + G.span) * G.span = S.L2 ^ Cvf * ((1 + G.span) * G.span) := by ring
      _ ≤ S.L2 ^ Cvf * ((1 + B) * S.L1 * (B * S.L1)) := by
        apply mul_le_mul_of_nonneg_left _ hL2c
        exact mul_le_mul h1span hspan hspan0.le (by positivity)
  -- assemble
  have hA2 : A ^ 2 = S.L1 ^ (2 * S.c.Cloc) := by rw [hA_eq, ← pow_mul]; ring_nf
  have hstep : 4 * A ^ 2 * ((G.fineDepth : ℝ) ^ 2 *
        (S.L2 ^ Cvf * (1 + G.span) * G.span *
          (S.data.dstar + Real.exp (-cvf * S.L1) / G.hF ^ 2))) ≤
      4 * A ^ 2 * (9 * S.L1 ^ 2 * (S.L2 ^ Cvf * ((1 + B) * S.L1 * (B * S.L1)) *
        (2 * S.data.dstar))) := by
    have hnn1 : 0 ≤ S.L2 ^ Cvf * (1 + G.span) * G.span := by positivity
    have hinner : S.L2 ^ Cvf * (1 + G.span) * G.span *
          (S.data.dstar + Real.exp (-cvf * S.L1) / G.hF ^ 2) ≤
        S.L2 ^ Cvf * ((1 + B) * S.L1 * (B * S.L1)) * (2 * S.data.dstar) :=
      mul_le_mul hLam hsum (by positivity) (by have := S.L2_pos; positivity)
    have hinnerNN : 0 ≤ S.L2 ^ Cvf * (1 + G.span) * G.span *
          (S.data.dstar + Real.exp (-cvf * S.L1) / G.hF ^ 2) := by positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul hD2 hinner hinnerNN (by positivity)
  refine ((le_of_eq (by ring)).trans hstep).trans ?_
  -- final power counting
  set K : ℝ := 72 * B * (1 + B) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKle := const_le_L2_pow S hK0
  have hp : S.L1 ^ (2 * S.c.Cloc + 4) ≤ S.L2 ^ (2 * S.c.Cloc + 4) := pow_L1_le_pow_L2 S _
  have e1 : 4 * A ^ 2 * (9 * S.L1 ^ 2 * (S.L2 ^ Cvf * ((1 + B) * S.L1 * (B * S.L1)) *
        (2 * S.data.dstar))) = K * S.L1 ^ (2 * S.c.Cloc + 4) * S.L2 ^ Cvf * S.data.dstar := by
    rw [hA2, hK, pow_add]
    ring
  rw [e1]
  have e2 : S.L2 ^ CV S.c Cvf = S.L2 ^ ⌈K⌉₊ * S.L2 ^ (2 * S.c.Cloc + 4) * S.L2 ^ Cvf := by
    unfold CV
    rw [← pow_add, ← pow_add]
    congr 1
    simp only [hK, hB]
    ring
  rw [e2]
  have hL2p := S.L2_pos
  calc K * S.L1 ^ (2 * S.c.Cloc + 4) * S.L2 ^ Cvf * S.data.dstar
      ≤ (S.L2 ^ ⌈K⌉₊ * S.L2 ^ (2 * S.c.Cloc + 4) * S.L2 ^ Cvf) * S.data.dstar := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        apply mul_le_mul _ le_rfl (by positivity) (by positivity)
        exact mul_le_mul hKle hp (by positivity) (by positivity)
    _ = S.data.dstar * (S.L2 ^ ⌈K⌉₊ * S.L2 ^ (2 * S.c.Cloc + 4) * S.L2 ^ Cvf) := by ring

end V3GridCountSchedule
end SqrtDiffusion.Algorithm
