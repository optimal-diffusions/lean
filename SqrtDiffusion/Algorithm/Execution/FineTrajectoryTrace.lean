import SqrtDiffusion.Algorithm.Execution.FineTrajectorySignedTrace
import SqrtDiffusion.Posterior.OperatorTraceFrobenius

/-! # The nodal trace bound `eq:fine-trace-bound` and its transport (T4 / F3)

Source: `lem:single-panel-fine`, density paragraph.  Under the explicit regime `FineDensityRegime`
(an extension of `FineRegime` by the two numerical conditions used below), for every real
`t ∈ (s, s+h]`,

`|r_s·ζ_t - tr D_zζ_t| ≤ G (t-s) d₁²`,   `G = fineTraceConstant c C N`,

obtained from the exact identity `canonicalFineField_signedTrace` and the bounds of
`FineTrajectoryReal` (displacement, mean offset, covariance, Jacobian) together with the Jeffreys bound
`fineEuler_jeffreys_le`.  Transporting through the stored fine operator with the real Lebesgue
bound (the nodal data vanish at the starting node), for every `u ∈ [s,s+h]` and every `k`,

`|r_s·Δ^{[k]}_u - tr D_zΔ^{[k]}_u| ≤ Λ G (u-s) h d₁²`,   `Λ = lebesgueLog N = 6 + 2 log N`.

(The manuscript has `J² log²(J+1) (u-s)² d₁²`: it applies a Markov inequality to the interpolant, which
is not in the library.  The form here is weaker for `u - s ≪ h` but is `≤ Λ G (h d₁)²` and suffices for
`≪ 1`.) -/
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The numerical regime of the density estimates: `FineRegime` for `J = N + 1` nodes and the two
explicit conditions `c (K h d₁)² ≤ 3 C` (the displacement is small against the Euler tilt, used by
`fineEuler_jeffreys_le`) and `10 Λ h D d₁ ≤ 1` (Jacobian margin, `Λ = 6 + 2 log N`). -/
structure FineDensityRegime (c C d1 h : ℝ) (N : ℕ) : Prop extends FineRegime c C d1 h (N + 1) where
  kappa : c * (fineDisplacementConstant c C (N + 1) * (h * d1)) ^ 2 ≤ 3 * C
  jac : 10 * lebesgueLog N * h * (fineLocalCovConstant c C * d1) ≤ 1

/-- The explicit trace constant `G`. -/
def fineTraceConstant (c C : ℝ) (N : ℕ) : ℝ :=
  560000 * (C / c) ^ 2 + fineLocalMeanTimeConstant c C ^ 2 +
    2 * fineLocalMeanTimeConstant c C * (1 + 3 * (C / c)) +
    (72 * (18 + c) + 3) * C / (2 * c) +
    7 * lebesgueLog N * fineLocalCovConstant c C ^ 2

section Numerics
variable {c C d1 h : ℝ} {J : ℕ}

theorem fine_hd1_le_quarter (reg : FineRegime c C d1 h J) : h * d1 ≤ 1 / 4 := by
  have := fineLocalRadius_le_half reg.c_pos reg.C_one
  linarith [reg.margin]

theorem fine_h_le_quarter (reg : FineRegime c C d1 h J) : h ≤ 1 / 4 := by
  have h1 := fine_hd1_le_quarter reg
  have := reg.d1_one
  have := reg.h_pos
  nlinarith

theorem fine_eps_margin (reg : FineRegime c C d1 h J) : 800 * C * (h * d1) ≤ c := by
  have hr : fineLocalRadius c C ≤ c / (4608 * C) := by
    rw [fineLocalRadius_eq]
    have hC : 0 < C := by linarith [reg.C_one]
    have h1 : eulerTiltCommonRadius c ≤ c / 2304 := by
      unfold eulerTiltCommonRadius
      exact (min_le_right _ _).trans (min_le_left _ _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hC : 0 < C := by linarith [reg.C_one]
  have h2 : h * d1 ≤ c / (9216 * C) := by
    have := reg.margin
    calc h * d1 ≤ fineLocalRadius c C / 2 := this
      _ ≤ c / (4608 * C) / 2 := by linarith
      _ = c / (9216 * C) := by field_simp; ring
  have h3 : 800 * C * (h * d1) ≤ 800 * C * (c / (9216 * C)) := by gcongr
  have h4 : 800 * C * (c / (9216 * C)) ≤ c := by
    have : 800 * C * (c / (9216 * C)) = c * (800 / 9216) := by field_simp
    rw [this]
    have := reg.c_pos
    nlinarith
  linarith

end Numerics

/-- Elementary exponential facts for `0 < τ ≤ 1/4`, `v = e^τ`. -/
theorem fine_exp_facts {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 4) :
    1 + τ ≤ Real.exp τ ∧ Real.exp τ ≤ 1 + 2 * τ ∧ 2 * τ ≤ Real.exp τ ^ 2 - 1 ∧
      Real.exp τ ^ 2 - 1 ≤ 5 * τ ∧ Real.exp τ ≤ 3 / 2 ∧ Real.exp τ ^ 2 ≤ 9 / 4 ∧
      Real.exp τ * (1 - τ) ≤ 1 := by
  have a1 : 1 + τ ≤ Real.exp τ := by linarith [Real.add_one_le_exp τ]
  have a2 : Real.exp τ ≤ 1 + 2 * τ := exp_le_one_add_two_mul h0.le (by linarith)
  have hsq : Real.exp τ ^ 2 = Real.exp (2 * τ) := by
    rw [← Real.exp_nat_mul]; norm_num
  have a3 : 2 * τ ≤ Real.exp τ ^ 2 - 1 := by
    rw [hsq]; linarith [Real.add_one_le_exp (2 * τ)]
  have a4 : Real.exp τ ^ 2 - 1 ≤ 5 * τ := by nlinarith
  have a5 : Real.exp τ ≤ 3 / 2 := by linarith
  have a6 : Real.exp τ ^ 2 ≤ 9 / 4 := by nlinarith [Real.exp_pos τ]
  have a7 : Real.exp τ * (1 - τ) ≤ 1 := by
    have h2 := Real.add_one_le_exp (-τ)
    have h3 : Real.exp τ * Real.exp (-τ) = 1 := by rw [← Real.exp_add]; simp
    have h4 : Real.exp τ * (1 - τ) ≤ Real.exp τ * Real.exp (-τ) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos τ).le
    linarith
  exact ⟨a1, a2, a3, a4, a5, a6, a7⟩

theorem fine_le_half_one_add_sq (x : ℝ) : x ≤ (1 + x ^ 2) / 2 := by
  nlinarith [sq_nonneg (x - 1)]

/-- Triangle inequality for the five terms of the trace data. -/
theorem abs_five_le (x1 x2 x3 x4 x5 : ℝ) :
    |x1 + x2 - x3 - x4 - x5| ≤ |x1| + |x2| + |x3| + |x4| + |x5| := by
  have := abs_nonneg x1
  rw [abs_le]
  constructor <;> nlinarith [neg_abs_le x1, neg_abs_le x2, neg_abs_le x3, neg_abs_le x4,
    neg_abs_le x5, le_abs_self x1, le_abs_self x2, le_abs_self x3, le_abs_self x4, le_abs_self x5]

section Trace
variable {c C d1 h : ℝ} {N : ℕ} (hJ : 2 ≤ N + 1) (s : ℝ) (z : EuclideanSpace ℝ ι)

set_option maxHeartbeats 1600000 in
/-- **`eq:fine-trace-bound` for the actual canonical fine iterates**: for every `k` and every real
`t ∈ (s, s+h]`, `|r_s·ζ_t - tr D_zζ_t| ≤ G (t-s) d₁²`. -/
theorem fineTrace_abs_le (hp : MemLp id 2 prior) (hN : 0 < N)
    (reg : FineDensityRegime c C d1 h N) (hm : LocalMoments prior s z c C d1) (k : ℕ)
    {t : ℝ} (ht : t ∈ Ioc s (s + h)) :
    |canonicalFineTraceData prior hJ s h k t z| ≤
      fineTraceConstant c C N * (t - s) * d1 ^ 2 := by
  have reg0 := reg.toFineRegime
  have hc := reg.c_pos
  have hC := reg.C_one
  have hd1 := reg.d1_one
  have hh := reg.h_pos
  have ht' : t ∈ Icc s (s + h) := ⟨ht.1.le, ht.2⟩
  set τ := t - s with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith [ht.1]
  have hτh : τ ≤ h := by rw [hτ]; linarith [ht.2]
  have hhq := fine_h_le_quarter reg0
  have hτq : τ ≤ 1 / 4 := hτh.trans hhq
  have hhd := fine_hd1_le_quarter reg0
  have hτd : τ * d1 ≤ 1 / 4 := by
    calc τ * d1 ≤ h * d1 := by gcongr
      _ ≤ 1 / 4 := hhd
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := fine_exp_facts hτ0 hτq
  have hd0 : 0 < d1 := by linarith
  have hb := fineTrajectory_real_bounds prior hJ s z reg0 hm k ht'
  obtain ⟨hΔ, hζ, hcov, hmo⟩ := hb
  have hJac := (fineTrajectory_jacobian prior hJ s z hp hN reg0 hm (by linarith)
    (by have := reg.jac; nlinarith) k ht').2
  -- notation
  set Λ := lebesgueLog N with hΛ
  set K := fineDisplacementConstant c C (N + 1) with hK
  set A := fineLocalMeanTimeConstant c C with hA
  set D := fineLocalCovConstant c C with hD
  have hA0 : 0 < A := fineLocalMeanTimeConstant_pos hc hC
  have hD0 : 0 ≤ D := fineLocalCovConstant_nonneg hc hC
  have hK0 : 0 ≤ K := fineDisplacementConstant_nonneg hc hC _
  have hΛ0 : 0 ≤ Λ := lebesgueLog_nonneg N
  have hsd : 0 ≤ Real.sqrt d1 := Real.sqrt_nonneg _
  have hss : Real.sqrt d1 * Real.sqrt d1 = d1 := Real.mul_self_sqrt hd0.le
  -- unfold the trace data
  unfold canonicalFineTraceData
  have hts : t - s = τ := rfl
  rw [hts]
  set v := Real.exp τ with hv
  set Δ := finePicardPerturbation prior hJ s h k t z with hΔdef
  set ζ := canonicalFineField prior hJ s h k t z with hζdef
  set Zt := canonicalFinePicard prior hJ s h k t z with hZt
  -- Jeffreys bound
  have hpt : channelEulerPoint prior s τ z Δ = Zt := by
    rw [hΔdef, hZt]
    unfold channelEulerPoint finePicardPerturbation eulerMap
    rw [hτ]
    abel
  have hκJ : c * (Real.exp τ * ‖Δ‖) ^ 2 ≤ 2 * C * d1 * (Real.exp τ ^ 2 - 1) ^ 2 := by
    -- ‖Δ‖ ≤ K τ² d1 √d1, v² ≤ 9/4, ε ≥ 2τ, c (K h d1)² ≤ 3 C
    have h1 : ‖Δ‖ ≤ K * τ ^ 2 * (d1 * Real.sqrt d1) := hΔ
    have h2 : (Real.exp τ * ‖Δ‖) ^ 2 ≤ (9 / 4) * (K * τ ^ 2 * (d1 * Real.sqrt d1)) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul e6 (pow_le_pow_left₀ (norm_nonneg _) h1 2) (sq_nonneg _) (by norm_num)
    have h3 : (K * τ ^ 2 * (d1 * Real.sqrt d1)) ^ 2 = (K * τ * d1) ^ 2 * τ ^ 2 * d1 := by
      have : (K * τ ^ 2 * (d1 * Real.sqrt d1)) ^ 2 =
          (K * τ * d1) ^ 2 * τ ^ 2 * (Real.sqrt d1 * Real.sqrt d1) := by ring
      rw [this, hss]
    have h4 : c * (K * τ * d1) ^ 2 ≤ 3 * C := by
      have : K * τ * d1 ≤ K * (h * d1) := by
        calc K * τ * d1 = K * (τ * d1) := by ring
          _ ≤ K * (h * d1) := by gcongr
      calc c * (K * τ * d1) ^ 2 ≤ c * (K * (h * d1)) ^ 2 := by
            gcongr
        _ ≤ 3 * C := reg.kappa
    have h5 : (2 * τ) ^ 2 ≤ (Real.exp τ ^ 2 - 1) ^ 2 := pow_le_pow_left₀ (by linarith) e3 2
    calc c * (Real.exp τ * ‖Δ‖) ^ 2 ≤ c * ((9 / 4) * (K * τ ^ 2 * (d1 * Real.sqrt d1)) ^ 2) := by
          gcongr
      _ = (9 / 4) * (c * (K * τ * d1) ^ 2) * τ ^ 2 * d1 := by rw [h3]; ring
      _ ≤ (9 / 4) * (3 * C) * τ ^ 2 * d1 := by gcongr
      _ ≤ 2 * C * d1 * (2 * τ) ^ 2 := by nlinarith [mul_pos hd0 (sq_pos_of_pos hτ0)]
      _ ≤ 2 * C * d1 * (Real.exp τ ^ 2 - 1) ^ 2 := by gcongr
  have hεJ : 160 * (Real.exp τ ^ 2 - 1) * C * d1 ≤ c := by
    have := fine_eps_margin reg0
    have h1 : 160 * (Real.exp τ ^ 2 - 1) * C * d1 ≤ 160 * (5 * τ) * C * d1 := by gcongr
    have h2 : 160 * (5 * τ) * C * d1 = 800 * C * (τ * d1) := by ring
    have h3 : 800 * C * (τ * d1) ≤ 800 * C * (h * d1) := by
      have : τ * d1 ≤ h * d1 := by gcongr
      gcongr
    linarith
  obtain ⟨hJfin, hJle⟩ := fineEuler_jeffreys_le prior s τ z Δ hc hC hd1 hm hτ0 hκJ hεJ
  have hst : s + τ = t := by rw [hτ]; ring
  rw [hpt, hst] at hJle
  set Jf := (jeffreysDiv (Channel.posterior prior s z) (Channel.posterior prior t Zt)).toReal
    with hJf
  have hJ0 : 0 ≤ Jf := ENNReal.toReal_nonneg
  -- Term 1
  have hv1 : 0 < v - 1 := by linarith
  have hvdiv : v / (v - 1) ≤ 2 / τ := by
    calc v / (v - 1) ≤ (3 / 2) / τ := by
          apply div_le_div₀ (by norm_num) e5 hτ0 (by linarith)
      _ ≤ 2 / τ := by gcongr; norm_num
  have hJbound : Jf ≤ 280000 * (τ * C * d1 / c) ^ 2 := by
    refine hJle.trans ?_
    have h1 : (Real.exp τ ^ 2 - 1) * ((5 / 2) * C * d1) / c ≤ 5 * τ * ((5 / 2) * C * d1) / c := by
      gcongr
    have h2 : ((Real.exp τ ^ 2 - 1) * ((5 / 2) * C * d1) / c) ^ 2 ≤
        (5 * τ * ((5 / 2) * C * d1) / c) ^ 2 := by
      apply pow_le_pow_left₀ (by have : 0 < Real.exp τ ^ 2 - 1 := by linarith
                                 positivity) h1
    calc 1792 * ((Real.exp τ ^ 2 - 1) * ((5 / 2) * C * d1) / c) ^ 2
        ≤ 1792 * (5 * τ * ((5 / 2) * C * d1) / c) ^ 2 := by gcongr
      _ = 280000 * (τ * C * d1 / c) ^ 2 := by ring
  have hT1 : |v / (v - 1) * Jf| ≤ 560000 * (C / c) ^ 2 * τ * d1 ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hJ0]
    calc v / (v - 1) * Jf ≤ (2 / τ) * (280000 * (τ * C * d1 / c) ^ 2) := by
          gcongr
      _ = 560000 * (C / c) ^ 2 * τ * d1 ^ 2 := by field_simp; norm_num
  -- Term 2
  have hζn : ‖ζ‖ ≤ 2 * A * τ * (d1 * Real.sqrt d1) := hζ
  have hT2 : |(v + 1) / (2 * v) * ‖ζ‖ ^ 2| ≤ A ^ 2 * τ * d1 ^ 2 := by
    have hv0 : 0 < v := Real.exp_pos τ
    have h1 : (v + 1) / (2 * v) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    have h2 : ‖ζ‖ ^ 2 ≤ (2 * A * τ * (d1 * Real.sqrt d1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hζn 2
    have h3 : (2 * A * τ * (d1 * Real.sqrt d1)) ^ 2 = 4 * A ^ 2 * (τ * d1) * (τ * d1 ^ 2) := by
      have : (2 * A * τ * (d1 * Real.sqrt d1)) ^ 2 =
          4 * A ^ 2 * τ ^ 2 * d1 ^ 2 * (Real.sqrt d1 * Real.sqrt d1) := by ring
      rw [this, hss]; ring
    calc (v + 1) / (2 * v) * ‖ζ‖ ^ 2 ≤ 1 * (4 * A ^ 2 * (τ * d1) * (τ * d1 ^ 2)) := by
          rw [← h3]; exact mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ ≤ 1 * (4 * A ^ 2 * (1 / 4) * (τ * d1 ^ 2)) := by gcongr
      _ = A ^ 2 * τ * d1 ^ 2 := by ring
  -- Term 3
  have hT3 : |v / (v - 1) * ⟪Δ, ζ⟫| ≤ 2 * A * (1 + 3 * (C / c)) * τ * d1 ^ 2 := by
    have hM0 : K * τ * d1 ≤ K * (h * d1) := by
      calc K * τ * d1 = K * (τ * d1) := by ring
        _ ≤ K * (h * d1) := by gcongr
    have hM2 : (K * τ * d1) ^ 2 ≤ 3 * (C / c) := by
      have h1 : c * (K * τ * d1) ^ 2 ≤ 3 * C := by
        calc c * (K * τ * d1) ^ 2 ≤ c * (K * (h * d1)) ^ 2 := by
              gcongr
          _ ≤ 3 * C := reg.kappa
      rw [← mul_div_assoc, le_div_iff₀ hc]
      linarith
    have hKd : K * τ * d1 ≤ (1 + (K * τ * d1) ^ 2) / 2 := fine_le_half_one_add_sq _
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have hinner : |⟪Δ, ζ⟫| ≤ ‖Δ‖ * ‖ζ‖ := abs_real_inner_le_norm _ _
    have hΔn : ‖Δ‖ ≤ K * τ ^ 2 * (d1 * Real.sqrt d1) := hΔ
    have hprod : ‖Δ‖ * ‖ζ‖ ≤ (K * τ ^ 2 * (d1 * Real.sqrt d1)) *
        (2 * A * τ * (d1 * Real.sqrt d1)) :=
      mul_le_mul hΔn hζn (norm_nonneg _) (by positivity)
    have hrw : (K * τ ^ 2 * (d1 * Real.sqrt d1)) * (2 * A * τ * (d1 * Real.sqrt d1)) =
        2 * A * (K * τ * d1) * (τ * d1 ^ 2) * τ := by
      have : (K * τ ^ 2 * (d1 * Real.sqrt d1)) * (2 * A * τ * (d1 * Real.sqrt d1)) =
          2 * A * K * τ ^ 3 * d1 ^ 2 * (Real.sqrt d1 * Real.sqrt d1) := by ring
      rw [this, hss]; ring
    calc v / (v - 1) * |⟪Δ, ζ⟫| ≤ (2 / τ) * ((K * τ ^ 2 * (d1 * Real.sqrt d1)) *
          (2 * A * τ * (d1 * Real.sqrt d1))) := by
          gcongr
          exact hinner.trans hprod
      _ = 4 * A * (K * τ * d1) * (τ * d1 ^ 2) := by
          rw [hrw]; field_simp; ring
      _ ≤ 4 * A * ((1 + (K * τ * d1) ^ 2) / 2) * (τ * d1 ^ 2) := by gcongr
      _ ≤ 4 * A * ((1 + 3 * (C / c)) / 2) * (τ * d1 ^ 2) := by gcongr
      _ = 2 * A * (1 + 3 * (C / c)) * τ * d1 ^ 2 := by ring
  -- Term 4
  have hT4 : |(v - 1) / (2 * v) *
      (Channel.operatorTrace (Channel.posteriorCovariance prior t Zt) +
        v ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z))| ≤
      (72 * (18 + c) + 3) * C / (2 * c) * τ * d1 ^ 2 := by
    have hv0 : 0 < v := Real.exp_pos τ
    obtain ⟨tc0, tc1⟩ := posteriorTrace_le_of_expMoment prior (by positivity : 0 < c / 72) hmo
    obtain ⟨ts0, ts1⟩ := posteriorTrace_le_of_expMoment prior hc hm
    have hf1 : (v - 1) / (2 * v) ≤ τ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hf0 : 0 ≤ (v - 1) / (2 * v) := by positivity
    have htc : Channel.operatorTrace (Channel.posteriorCovariance prior t Zt) ≤
        72 * (18 + c) * C * d1 / c := by
      refine tc1.trans (le_of_eq ?_)
      field_simp
    have hsum : Channel.operatorTrace (Channel.posteriorCovariance prior t Zt) +
        v ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z) ≤
        (72 * (18 + c) + 3) * C * d1 / c := by
      have h1 : v ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z) ≤
          3 * (C * d1 / c) := by
        calc v ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z)
            ≤ 3 * Channel.operatorTrace (Channel.posteriorCovariance prior s z) := by
              gcongr; linarith
          _ ≤ 3 * (C * d1 / c) := by gcongr
      calc _ ≤ 72 * (18 + c) * C * d1 / c + 3 * (C * d1 / c) := add_le_add htc h1
        _ = (72 * (18 + c) + 3) * C * d1 / c := by ring
    rw [abs_mul, abs_of_nonneg hf0, abs_of_nonneg (by positivity)]
    calc (v - 1) / (2 * v) * _ ≤ (τ / 2) * ((72 * (18 + c) + 3) * C * d1 / c) := by
          apply mul_le_mul hf1 hsum (by positivity) (by positivity)
      _ = (72 * (18 + c) + 3) * C / (2 * c) * τ * d1 := by field_simp
      _ ≤ (72 * (18 + c) + 3) * C / (2 * c) * τ * d1 ^ 2 := by
          have : d1 ≤ d1 ^ 2 := by nlinarith
          gcongr
  -- Term 5
  have hT5 : |Channel.operatorTrace ((Channel.posteriorCovariance prior t Zt).comp
      (canonicalFineJacobian prior hJ s h k t z - ContinuousLinearMap.id ℝ _))| ≤
      7 * Λ * D ^ 2 * τ * d1 ^ 2 := by
    refine (abs_operatorTrace_comp_le_frobenius _ _).trans ?_
    have hCF : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior t Zt)) ≤ D * d1 := by
      rw [clmFrobeniusSq_posteriorCovariance]; exact hcov
    have hJF : Real.sqrt (clmFrobeniusSq (canonicalFineJacobian prior hJ s h k t z -
        ContinuousLinearMap.id ℝ _)) ≤ 7 * Λ * τ * (D * d1) := hJac
    calc _ ≤ (D * d1) * (7 * Λ * τ * (D * d1)) :=
          mul_le_mul hCF hJF (Real.sqrt_nonneg _) (by positivity)
      _ = 7 * Λ * D ^ 2 * τ * d1 ^ 2 := by ring
  -- assemble
  refine (abs_five_le _ _ _ _ _).trans ?_
  unfold fineTraceConstant
  calc _ ≤ 560000 * (C / c) ^ 2 * τ * d1 ^ 2 + A ^ 2 * τ * d1 ^ 2 +
        2 * A * (1 + 3 * (C / c)) * τ * d1 ^ 2 +
        (72 * (18 + c) + 3) * C / (2 * c) * τ * d1 ^ 2 + 7 * Λ * D ^ 2 * τ * d1 ^ 2 := by
        linarith
    _ = _ := by ring

end Trace

end SqrtDiffusion.Algorithm.Execution
