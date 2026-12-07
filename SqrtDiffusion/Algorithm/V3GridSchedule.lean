import SqrtDiffusion.Algorithm.V3GridAdaptive
import SqrtDiffusion.Parameters.ReservationLogBounds
import SqrtDiffusion.Parameters.FullReservationCalibration

/-! # The v3 grid for the schedule of `eq:schedule`: counts of the initial partition and of the coarse lengths

`docs/implementation/V3-grid.md`; `top_down_proof.tex`, proof of `prop:count`, paragraph *The initial
partition*, and Section 3.5 (`eq:schedule`).

For a `ReferenceSchedule` `p` (`h_c = 1/((n₀+𝔏₁)𝔏₂⁷)`, `h_f = 1/(𝔏₂⁴ 𝔡₂)`, `u_min = -½ log T`,
`u_max = -½ log δ`, `A_loc = 𝔏₁^{C_loc}`), `V3Grid.ofReference p` is the grid of `eq:grid`.

* `hC_div_hF_le`: `h_c/h_f = 𝔡₁/((n₀+𝔏₁)𝔏₂²) ≤ n₀` (this uses `d⋆ ≤ n₀²`);
* `initialCount_lt`: the initial partition has `< (2B+5) n₀ 𝔏₁² 𝔏₂⁷` intervals, `B = C_T + C_{𝔏₂} + C_W + 8`
  (`L_u ≤ B𝔏₁`, `Parameters.Common.reservation_window_le_linear`); the document's two cases are
  `h_f < h_c` (`≤ L_u/h_c` roots and `< 1 + 4h_c/h_f ≤ 1 + 4n₀` boundary intervals) and `h_c ≤ h_f`
  (the whole range, `< 1 + L_u/h_f ≤ 1 + L_u (n₀+𝔏₁)𝔏₂⁷` boundary intervals);
* `W0_lt`: `W_0 < (2B+5) n₀ 𝔏₁^{C_loc + 2 + 7C_{𝔏₂}}`, i.e. `W_0 ≤ n₀ 𝔏₂^C`;
* `fineDepth_le`: the number of coarse lengths is at most `3𝔏₁` (`2^{i} < h_c/h_f ≤ n₀ ≤ d`).
-/

noncomputable section
open SqrtDiffusion.Parameters

namespace SqrtDiffusion.Algorithm

/-- The deterministic grid of `eq:grid` for the schedule `eq:schedule`. -/
def V3Grid.ofReference {c : Constants} {data : ProblemData} (p : ReferenceSchedule c data) : V3Grid where
  uMin := p.common.uMin
  uMax := p.common.uMax
  hC := p.hC
  hF := p.hF
  uMin_lt_uMax := p.common.uMin_lt_uMax
  hC_pos := p.hC_pos
  hF_pos := p.hF_pos

namespace V3GridSchedule

variable {c : Constants} {data : ProblemData} (p : ReferenceSchedule c data)

/-- The window `L_u ≤ B 𝔏₁`. -/
theorem span_le : (V3Grid.ofReference p).span ≤
    (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8) * p.common.L1 :=
  p.common.reservation_window_le_linear

theorem span_pos : 0 < (V3Grid.ofReference p).span := (V3Grid.ofReference p).span_pos

theorem one_le_n0 : 1 ≤ p.n0 :=
  (Real.one_le_sqrt.mpr data.one_le_dstar).trans p.sqrt_dstar_le

theorem n0_le_d : p.n0 ≤ (data.d : ℝ) := p.n0_le_dstar.trans data.dstar_le_d

theorem dstar_le_n0_sq : data.dstar ≤ p.n0 ^ 2 := (Real.sqrt_le_iff.mp p.sqrt_dstar_le).2

theorem hC_div_hF : p.hC / p.hF =
    p.common.d1 / ((p.n0 + p.common.L1) * p.common.L2 ^ 2) := by
  have hL := p.common.L2_pos
  have hn := add_pos p.n0_pos p.common.L1_pos
  unfold ReferenceSchedule.hC ReferenceSchedule.hF
  have hd2 : p.common.d2 = p.common.L2 * p.common.d1 := rfl
  rw [hd2]
  field_simp

/-- `h_c/h_f ≤ n₀`. -/
theorem hC_div_hF_le : p.hC / p.hF ≤ p.n0 := by
  have hn1 := one_le_n0 p
  have hds := dstar_le_n0_sq p
  have hL1 : 1 ≤ p.common.L1 := p.common.one_lt_L1.le
  have hL2 : 1 ≤ p.common.L2 := p.common.one_lt_L2.le
  have hd1 : p.common.d1 ≤ p.n0 * (p.n0 + p.common.L1) := by
    have hmul := mul_le_mul_of_nonneg_right hn1 p.common.L1_pos.le
    change data.dstar + p.common.L1 ≤ p.n0 * (p.n0 + p.common.L1)
    nlinarith
  rw [hC_div_hF]
  apply (div_le_iff₀ (mul_pos (add_pos p.n0_pos p.common.L1_pos)
    (pow_pos p.common.L2_pos 2))).2
  have hm := mul_le_mul_of_nonneg_left
    (one_le_pow₀ hL2 : (1 : ℝ) ≤ p.common.L2 ^ 2)
    (mul_nonneg p.n0_pos.le (add_pos p.n0_pos p.common.L1_pos).le)
  nlinarith

/-- When `h_c ≤ h_f`: `𝔏₂⁴ 𝔡₂ ≤ (n₀ + 𝔏₁) 𝔏₂⁷`, i.e. `1/h_f ≤ (n₀+𝔏₁)𝔏₂⁷`. -/
theorem inv_hF_le_of_not (h : ¬ p.hF < p.hC) : 1 / p.hF ≤ (p.n0 + p.common.L1) * p.common.L2 ^ 7 := by
  have hle : p.hC ≤ p.hF := not_lt.1 h
  have : 1 / p.hF ≤ 1 / p.hC := one_div_le_one_div_of_le p.hC_pos hle
  refine this.trans ?_
  unfold ReferenceSchedule.hC
  simp

/-- `n₀ + 𝔏₁ ≤ 2 n₀ 𝔏₁`. -/
theorem n0_add_L1_le : p.n0 + p.common.L1 ≤ 2 * p.n0 * p.common.L1 := by
  have hn1 := one_le_n0 p
  have hL1 : 1 ≤ p.common.L1 := p.common.one_lt_L1.le
  have hleft := mul_le_mul_of_nonneg_right hn1 p.common.L1_pos.le
  have hright := mul_le_mul_of_nonneg_left hL1 p.n0_pos.le
  nlinarith

/-- **The initial partition** (`prop:count`, first paragraph). -/
theorem initialCount_lt :
    ((V3Grid.ofReference p).initialCount : ℝ) <
      (2 * (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8) + 5) *
        (p.n0 * (p.common.L1 ^ 2 * p.common.L2 ^ 7)) := by
  set G := V3Grid.ofReference p with hG
  set B : ℝ := c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8 with hB
  have hB0 : 0 ≤ B := by have := c.one_le_CT; positivity
  have hn1 := one_le_n0 p
  have hL1 : 1 ≤ p.common.L1 := p.common.one_lt_L1.le
  have hL2 : 1 ≤ p.common.L2 := p.common.one_lt_L2.le
  set t : ℝ := p.n0 * (p.common.L1 ^ 2 * p.common.L2 ^ 7) with ht
  have hmul : 1 ≤ p.common.L1 ^ 2 * p.common.L2 ^ 7 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hL2)
  have ht1 : p.n0 ≤ t := by
    have := mul_le_mul_of_nonneg_left hmul p.n0_pos.le
    nlinarith
  have ht2 : 1 ≤ t := hn1.trans ht1
  have hspan : G.span ≤ B * p.common.L1 := span_le p
  have hspan_t : G.span * ((p.n0 + p.common.L1) * p.common.L2 ^ 7) ≤ 2 * B * t := by
    have hnn : 0 ≤ (p.n0 + p.common.L1) * p.common.L2 ^ 7 :=
      (mul_pos (add_pos p.n0_pos p.common.L1_pos) (pow_pos p.common.L2_pos 7)).le
    calc G.span * ((p.n0 + p.common.L1) * p.common.L2 ^ 7)
        ≤ (B * p.common.L1) * ((p.n0 + p.common.L1) * p.common.L2 ^ 7) :=
          mul_le_mul_of_nonneg_right hspan hnn
      _ ≤ (B * p.common.L1) * ((2 * p.n0 * p.common.L1) * p.common.L2 ^ 7) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (n0_add_L1_le p) (pow_pos p.common.L2_pos 7).le)
            (mul_nonneg hB0 p.common.L1_pos.le)
      _ = 2 * B * t := by rw [ht]; ring
  by_cases hf : p.hF < p.hC
  · have hroot : (G.rootCount : ℝ) ≤ G.span * ((p.n0 + p.common.L1) * p.common.L2 ^ 7) := by
      have h1 := G.rootCount_le
      have h2 : G.span / G.hC = G.span * ((p.n0 + p.common.L1) * p.common.L2 ^ 7) := by
        show G.span / p.hC = _
        unfold ReferenceSchedule.hC
        simp only [one_div, div_inv_eq_mul]
      rwa [h2] at h1
    have hbd := G.boundaryCount_lt_of_lt hf
    have hr : 4 * G.hC / G.hF ≤ 4 * p.n0 := by
      have := hC_div_hF_le p
      show 4 * p.hC / p.hF ≤ _
      rw [mul_div_assoc]
      nlinarith
    have : (G.initialCount : ℝ) = G.rootCount + G.boundaryCount := by
      unfold V3Grid.initialCount; push_cast; ring
    rw [this]
    nlinarith
  · have hroot : G.rootCount = 0 := G.rootCount_eq_zero_of_not hf
    have hbd := G.boundaryCount_lt_of_not hf
    have hinv := inv_hF_le_of_not p hf
    have h1 : G.span / G.hF ≤ G.span * ((p.n0 + p.common.L1) * p.common.L2 ^ 7) := by
      show G.span / p.hF ≤ _
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv G.span_pos.le
    have : (G.initialCount : ℝ) = G.boundaryCount := by
      unfold V3Grid.initialCount; rw [hroot]; simp
    rw [this]
    nlinarith

/-- **`W_0 = A_loc × (number of intervals of the initial partition) ≤ n₀ 𝔏₂^C`** (in the exact form
`(2B+5) n₀ 𝔏₁^{C_loc + 2 + 7C_{𝔏₂}}`). -/
theorem W0_lt :
    (V3Grid.ofReference p).W0 p.common.localAllowance <
      (2 * (c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8) + 5) * p.n0 *
        p.common.L1 ^ (c.Cloc + 2 + c.CL2 * 7) := by
  unfold V3Grid.W0
  have h := mul_lt_mul_of_pos_left (initialCount_lt p) p.common.localAllowance_pos
  refine h.trans_le (le_of_eq ?_)
  simp only [Parameters.Common.localAllowance, Parameters.Common.L2]
  have e1 : p.common.constants.Cloc = c.Cloc := rfl
  have e2 : p.common.constants.CL2 = c.CL2 := rfl
  rw [← pow_mul, pow_add, pow_add, e1, e2]
  ring

/-- The number of coarse lengths is at most `3𝔏₁`. -/
theorem fineDepth_le : ((V3Grid.ofReference p).fineDepth : ℝ) ≤ 3 * p.common.L1 := by
  set G := V3Grid.ofReference p with hG
  have hL1 := p.common.one_lt_L1
  by_cases h0 : G.fineDepth = 0
  · rw [h0]; simp; linarith
  · have hpos : 0 < G.fineDepth := Nat.pos_of_ne_zero h0
    set i := G.fineDepth - 1 with hi
    have hlt : i < G.fineDepth := by omega
    have hF := (G.lt_fineDepth_iff i).1 hlt
    have hpow : (2 : ℝ) ^ i < (data.d : ℝ) := by
      have h1 : p.hF < p.hC / 2 ^ i := hF
      have h2 : (2 : ℝ) ^ i < p.hC / p.hF := by
        rw [lt_div_iff₀ p.hF_pos]
        rw [lt_div_iff₀ (by positivity)] at h1
        linarith
      exact lt_of_lt_of_le h2 ((hC_div_hF_le p).trans (n0_le_d p))
    have hlog : (i : ℝ) * Real.log 2 < Real.log data.d := by
      rw [← Real.log_pow]
      exact Real.log_lt_log (by positivity) hpow
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this ⊢
      linarith
    have hL0 : Real.log (data.d : ℝ) ≤ p.common.L0 := p.common.reservation_log_inputs.1
    have hL01 := p.common.reservation_L0_le_L1
    have hi2 : (i : ℝ) < 2 * p.common.L1 := by
      by_contra hc
      have hc' : 2 * p.common.L1 ≤ (i : ℝ) := not_lt.1 hc
      have := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (α := ℝ) i)
      linarith
    have : (G.fineDepth : ℝ) = i + 1 := by
      rw [hi]; rw [Nat.cast_sub hpos]; simp
    rw [this]
    linarith

theorem sum_two_pow_add_one (n : ℕ) : (∑ i ∈ Finset.range n, (2 : ℕ) ^ i) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- **The number of all potential intervals**: `< 2 L_u/h_f + 4n₀ + 1`. -/
theorem potential_count_lt :
    ((V3Grid.ofReference p).boundaryCount : ℝ) + ((V3Grid.ofReference p).coarse.card : ℝ) <
      2 * (V3Grid.ofReference p).span / p.hF + 4 * p.n0 + 1 := by
  set G := V3Grid.ofReference p with hG
  have hn1 := one_le_n0 p
  have hs := G.span_pos
  have hF0 := p.hF_pos
  have hsF : 0 < G.span / p.hF := div_pos hs hF0
  by_cases hf : p.hF < p.hC
  · have hbd := G.boundaryCount_lt_of_lt hf
    have hr : 4 * G.hC / G.hF ≤ 4 * p.n0 := by
      have := hC_div_hF_le p
      show 4 * p.hC / p.hF ≤ _
      rw [mul_div_assoc]; nlinarith
    have hcoarse : (G.coarse.card : ℝ) ≤ 2 * G.span / p.hF := by
      by_cases h0 : G.fineDepth = 0
      · have : G.coarse.card = 0 := by simp [V3Grid.card_coarse, h0]
        rw [this]; simp; positivity
      · have hpos : 0 < G.fineDepth := Nat.pos_of_ne_zero h0
        have hlt : G.fineDepth - 1 < G.fineDepth := by omega
        have hF := (G.lt_fineDepth_iff _).1 hlt
        have hp2 : (2 : ℝ) ^ (G.fineDepth - 1) < p.hC / p.hF := by
          have h1 : p.hF < p.hC / 2 ^ (G.fineDepth - 1) := hF
          rw [lt_div_iff₀ (by positivity)] at h1
          rw [lt_div_iff₀ hF0]; linarith
        have hsum := sum_two_pow_add_one G.fineDepth
        have hsum' : (∑ i ∈ Finset.range G.fineDepth, (2 : ℝ) ^ i) + 1 = 2 ^ G.fineDepth := by
          exact_mod_cast hsum
        have hcard : (G.coarse.card : ℝ) = G.rootCount * ∑ i ∈ Finset.range G.fineDepth, (2 : ℝ) ^ i := by
          rw [V3Grid.card_coarse]; push_cast; rw [Finset.mul_sum]
        have hpd : (2 : ℝ) ^ G.fineDepth = 2 * 2 ^ (G.fineDepth - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hrc := G.rootCount_mul_le
        have hrc0 : (0 : ℝ) ≤ G.rootCount := Nat.cast_nonneg _
        have hsum0 : (∑ i ∈ Finset.range G.fineDepth, (2 : ℝ) ^ i) ≤ 2 ^ G.fineDepth := by linarith
        calc (G.coarse.card : ℝ) = G.rootCount * ∑ i ∈ Finset.range G.fineDepth, (2 : ℝ) ^ i := hcard
          _ ≤ G.rootCount * (2 * (p.hC / p.hF)) := by
              apply mul_le_mul_of_nonneg_left _ hrc0
              linarith
          _ = (G.rootCount * G.hC) * (2 / p.hF) := by
              show _ = (G.rootCount * p.hC) * (2 / p.hF)
              field_simp
          _ ≤ G.span * (2 / p.hF) := mul_le_mul_of_nonneg_right hrc (by positivity)
          _ = 2 * G.span / p.hF := by ring
    have : 2 * G.span / p.hF = 2 * (G.span / p.hF) := by ring
    linarith
  · have hbd := G.boundaryCount_lt_of_not hf
    have h0 := G.fineDepth_eq_zero_of_not hf
    have : G.coarse.card = 0 := by simp [V3Grid.card_coarse, h0]
    rw [this]
    have hbd' : (G.boundaryCount : ℝ) < G.span / p.hF + 1 := hbd
    have : 2 * G.span / p.hF = 2 * (G.span / p.hF) := by ring
    simp only [Nat.cast_zero, add_zero]
    linarith

/-- **The full allowance `W` exceeds `A_loc` times the number of all intervals the grid can produce**, so that
with `N ≥ W` the cap is never reached (Section 3.5).  The hypotheses are the source-ordered constants
`C_loc + 4C_{𝔏₂} + 2 ≤ C_W` and `8(C_T + C_W + C_{𝔏₂} + 10) ≤ C_{𝔏₁}` (`FullReservationCalibration`). -/
theorem full_allowance_le (hcal : FullReservationCalibration c) :
    p.common.localAllowance * (((V3Grid.ofReference p).boundaryCount : ℝ) +
        ((V3Grid.ofReference p).coarse.card : ℝ)) ≤ (p.common.W : ℝ) := by
  set G := V3Grid.ofReference p with hG
  obtain ⟨hW, hL⟩ := hcal
  have hn1 := one_le_n0 p
  have hL1 : 1 < p.common.L1 := p.common.one_lt_L1
  have hL0 : 1 < p.common.L0 := p.common.one_lt_L0
  have hCL1 : 8 * (c.CT + (c.CW : ℝ) + (c.CL2 : ℝ) + 10) ≤ p.common.L1 := by
    have : p.common.L1 = c.CL1 * p.common.L0 := rfl
    have h1 : c.CL1 ≤ p.common.L1 := by
      rw [this]; nlinarith [c.one_le_CL1]
    exact hL.trans h1
  set B : ℝ := c.CT + (c.CL2 : ℝ) + (c.CW : ℝ) + 8 with hB
  have hB0 : 0 < B := by have := c.one_le_CT; positivity
  have hBL : 3 * B + 5 ≤ p.common.L1 := by
    have := c.one_le_CT; nlinarith
  have hcount := potential_count_lt p
  have hspan : G.span ≤ B * p.common.L1 := span_le p
  have h1F : 1 / p.hF = p.common.L2 ^ 4 * p.common.d2 := by
    unfold ReferenceSchedule.hF; simp
  have hF0 := p.hF_pos
  have hd1 : data.dstar + p.common.L1 = p.common.d1 := rfl
  have hn0_le : p.n0 ≤ p.common.d2 := by
    have h1 : p.n0 ≤ data.dstar := p.n0_le_dstar
    have h2 : data.dstar ≤ p.common.d1 := by
      have := p.common.L1_pos; linarith
    have h3 : p.common.d1 ≤ p.common.d2 := by
      have : p.common.d2 = p.common.L2 * p.common.d1 := rfl
      have hL2 : 1 ≤ p.common.L2 := p.common.one_lt_L2.le
      have := p.common.d1_pos
      nlinarith
    linarith
  have hd2pos := p.common.d2_pos
  have hL2 : 1 ≤ p.common.L2 := p.common.one_lt_L2.le
  have hL2p : 0 < p.common.L2 := p.common.L2_pos
  -- N_tot < 2 span L2^4 d2 + 4 d2 + 1 ≤ (2 B + 5) L1 L2^4 d2
  have hN : ((G.boundaryCount : ℝ) + (G.coarse.card : ℝ)) ≤
      (3 * B + 5) * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2)) := by
    have e : 2 * G.span / p.hF = 2 * G.span * (p.common.L2 ^ 4 * p.common.d2) := by
      rw [div_eq_mul_one_div, h1F]
    rw [e] at hcount
    have hq : 1 ≤ p.common.L2 ^ 4 := one_le_pow₀ hL2
    have hX : 1 ≤ p.common.L1 * (p.common.L2 ^ 4 * p.common.d2) := by
      have : 1 ≤ p.common.L2 ^ 4 * p.common.d2 := by nlinarith [p.common.one_lt_d2]
      nlinarith
    have hY : 0 ≤ p.common.L2 ^ 4 * p.common.d2 := by positivity
    have h2 : 2 * G.span * (p.common.L2 ^ 4 * p.common.d2) ≤
        2 * B * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2)) := by
      have := mul_le_mul_of_nonneg_right hspan hY
      nlinarith
    have h3 : 4 * p.n0 + 1 ≤ 5 * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2)) := by
      have : p.n0 ≤ p.common.L1 * (p.common.L2 ^ 4 * p.common.d2) := by nlinarith
      nlinarith
    nlinarith
  have hWb := (p.common.W_bounds).1
  have hA0 := p.common.localAllowance_pos
  calc p.common.localAllowance * ((G.boundaryCount : ℝ) + (G.coarse.card : ℝ))
      ≤ p.common.localAllowance * ((3 * B + 5) * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2))) :=
        mul_le_mul_of_nonneg_left hN hA0.le
    _ ≤ p.common.localAllowance * (p.common.L1 * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2))) := by
        apply mul_le_mul_of_nonneg_left _ hA0.le
        have : 0 ≤ p.common.L1 * (p.common.L2 ^ 4 * p.common.d2) := by positivity
        nlinarith
    _ ≤ p.common.d2 * p.common.L1 ^ c.CW := by
        have hexp : c.Cloc + 1 + 4 * c.CL2 + 1 ≤ c.CW := by omega
        have e : p.common.localAllowance * (p.common.L1 * (p.common.L1 * (p.common.L2 ^ 4 * p.common.d2))) =
            p.common.d2 * p.common.L1 ^ (c.Cloc + 1 + 4 * c.CL2 + 1) := by
          simp only [Parameters.Common.localAllowance, Parameters.Common.L2]
          have e1 : p.common.constants.Cloc = c.Cloc := rfl
          have e2 : p.common.constants.CL2 = c.CL2 := rfl
          rw [e1, e2, pow_add, pow_add, pow_add, pow_mul]
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1.le hexp) hd2pos.le
    _ ≤ (p.common.W : ℝ) := hWb

end V3GridSchedule

end SqrtDiffusion.Algorithm
