import SqrtDiffusion.Parameters.DirApproxV3BndScales
import SqrtDiffusion.Posterior.FineLocalEllipse

/-! # `lem:approximate-boundary-step`: the Euler predictor certificate and residual

Manuscript: `main_upper_v3_sections/predictor_approximate_scores.tex` l. 692-705.  On a prescribed boundary
interval `[s, s+h]`, `h ≤ h_f`, the predictor is the Euler curve of the raw cache,
`Z^P(u) = Z^E(u) = z + (e^{u-s} - 1) m̂_s^cache`, with no test and no Picard iteration.

`dirApproxV3Bnd_euler_certificate` (generic in the local moment constants `(c, C)`, the cache allowance `E` and the
interval length `h`) proves, from the starting moment event `LocalMoments prior s z c C d₁` (`eq:local-moments`) and
`|m̂_s^cache - m_s(z)| ≤ E`, at every real `u ∈ [s, s+h]`:

* the covariance of the posterior at `Z^E(u)` is at most `D d₁` (`D = fineLocalCovConstant c C`);
* the own-centered exponential moment bound holds at `Z^E(u)` with exponent `c/72` and level `(18+c) C d₁`
  (this is `lem:forward-posterior-moments` for `0 ≤ τ ≤ h`, `|Δ| ≲ 1/√d₁`: it is the local posterior lemma and needs no
  other forward moment lemma);
* the residual `|Ż^P(u) - m_u(Z^P(u))| = |e^{u-s} m̂ - m_u(Z^E(u))|` is at most `3E + A h d₁^{3/2}`
  (`A = fineLocalMeanTimeConstant c C`), the manuscript's `C(h d₁^{3/2} + E_b)`.

`dirApproxSchedData_bnd_certificate` instantiates it at `S : DirApproxSchedData`, `E = E_b`, `h ≤ h_f`, `(c, C) = (c_m, C_m)`
(the constants of the starting moment event of the fine step, `DirApproxConsts`), with every numerical hypothesis discharged
from the schedule, and bounds the residual by `4 E_b` (`≪ √d₂`).
-/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor

section Generic
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **Euler predictor certificate on a boundary interval** (generic form). -/
theorem dirApproxV3Bnd_euler_certificate (s h : ℝ) (z mhat : EuclideanSpace ℝ ι)
    {c C d1 E : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hd1 : 1 ≤ d1) (hh : 0 < h) (h3 : 3 * h ≤ 1)
    (hm : LocalMoments prior s z c C d1)
    (hE : ‖mhat - Channel.posteriorMean prior s z‖ ≤ E) (hE0 : 0 ≤ E)
    (hmargin : h * d1 ≤ fineLocalRadius c C)
    (hΔ : 3 * h * E * Real.sqrt d1 ≤ fineLocalRadius c C)
    (hB : 3 * fineLocalMeanSpaceConstant c C * (h * d1) ≤ 1)
    {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (z + (Real.exp (u - s) - 1) • mhat))) ≤ fineLocalCovConstant c C * d1 ∧
    LocalMoments prior u (z + (Real.exp (u - s) - 1) • mhat) (c / 72) ((18 + c) * C) d1 ∧
    ‖Real.exp (u - s) • mhat - Channel.posteriorMean prior u
        (z + (Real.exp (u - s) - 1) • mhat)‖ ≤
      3 * E + fineLocalMeanTimeConstant c C * h * (d1 * Real.sqrt d1) := by
  have hd10 : 0 < d1 := by linarith
  have hτ0 : 0 ≤ u - s := by linarith [hu.1]
  have hτh : u - s ≤ h := by linarith [hu.2]
  have hexp : Real.exp (u - s) - 1 ≤ 3 * (u - s) :=
    exp_sub_one_le_three_mul hτ0 (by linarith)
  have hexp0 : 0 ≤ Real.exp (u - s) - 1 := by linarith [Real.one_le_exp hτ0]
  have hexp2 : Real.exp (u - s) ≤ 2 := by nlinarith
  obtain ⟨Δ, hΔdef⟩ : ∃ Δ : EuclideanSpace ℝ ι,
      Δ = (Real.exp (u - s) - 1) • (mhat - Channel.posteriorMean prior s z) := ⟨_, rfl⟩
  have hΔn : ‖Δ‖ ≤ 3 * h * E := by
    rw [hΔdef, norm_smul, Real.norm_of_nonneg hexp0]
    calc (Real.exp (u - s) - 1) * ‖mhat - Channel.posteriorMean prior s z‖
        ≤ (3 * (u - s)) * E := mul_le_mul hexp hE (norm_nonneg _) (by linarith)
      _ ≤ 3 * h * E := by nlinarith
  have hsd : 0 < Real.sqrt d1 := Real.sqrt_pos.2 hd10
  have hΔr : ‖Δ‖ ≤ fineLocalRadius c C / Real.sqrt d1 := by
    rw [le_div_iff₀ hsd]
    calc ‖Δ‖ * Real.sqrt d1 ≤ 3 * h * E * Real.sqrt d1 := by gcongr
      _ ≤ _ := hΔ
  have hx : channelEulerPoint prior s (u - s) z Δ = z + (Real.exp (u - s) - 1) • mhat := by
    unfold channelEulerPoint
    rw [hΔdef]
    module
  obtain ⟨hb1, hb2⟩ := fineLocal_interval_real_bounds prior s u z Δ hc hC hd1 hm hu hmargin hΔr
  rw [hx] at hb1 hb2
  refine ⟨hb2, ?_, ?_⟩
  · have hτr : |u - s| ≤ fineLocalRadius c C / d1 := by
      rw [abs_of_nonneg hτ0, le_div_iff₀ hd10]
      nlinarith
    have hmo := fineLocal_real_time_moment prior s (u - s) z Δ hc hC hd1 hm hτr hΔr
    rw [hx, show s + (u - s) = u by ring] at hmo
    exact hmo
  · have hsplit : Real.exp (u - s) • mhat - Channel.posteriorMean prior u
        (z + (Real.exp (u - s) - 1) • mhat) =
        Real.exp (u - s) • (mhat - Channel.posteriorMean prior s z) -
          (Channel.posteriorMean prior u (z + (Real.exp (u - s) - 1) • mhat) -
            Real.exp (u - s) • Channel.posteriorMean prior s z) := by
      module
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖Real.exp (u - s) • (mhat - Channel.posteriorMean prior s z)‖ ≤ 2 * E := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul hexp2 hE (norm_nonneg _) (by norm_num)
    have hA : 0 ≤ fineLocalMeanTimeConstant c C := (Algorithm.Execution.fineLocalMeanTimeConstant_pos hc hC).le
    have hBn : 0 ≤ fineLocalMeanSpaceConstant c C := Algorithm.Execution.fineLocalMeanSpaceConstant_nonneg hc hC
    have h2 : fineLocalMeanSpaceConstant c C * ‖Δ‖ * d1 ≤ E := by
      have e1 : fineLocalMeanSpaceConstant c C * ‖Δ‖ * d1 ≤
          fineLocalMeanSpaceConstant c C * (3 * h * E) * d1 := by gcongr
      have e2 : fineLocalMeanSpaceConstant c C * (3 * h * E) * d1 =
          (3 * fineLocalMeanSpaceConstant c C * (h * d1)) * E := by ring
      have e3 : (3 * fineLocalMeanSpaceConstant c C * (h * d1)) * E ≤ 1 * E :=
        mul_le_mul_of_nonneg_right hB hE0
      linarith
    linarith

end Generic

namespace DirApproxV3Bnd

variable (S : DirApproxSchedData) (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior]

/-- **The boundary Euler predictor under `eq:schedule`** (`lem:approximate-boundary-step`, certificate and residual).
For `0 < h ≤ h_f`, `LocalMoments prior s z c_m C_m d₁` and `|m̂ - m_s(z)| ≤ E_b`, at every `u ∈ [s,s+h]`:
covariance `≤ D d₁`, own-centered exponential moment `(c_m/72, (18+c_m) C_m d₁)`, and residual `≤ 4 E_b`. -/
theorem bnd_certificate (s h : ℝ) (z mhat : EuclideanSpace ℝ (Fin S.data.d))
    (hh : 0 < h) (hf : h ≤ S.hF)
    (hm : LocalMoments prior s z S.X.cm S.X.Cm S.d1)
    (hE : ‖mhat - Channel.posteriorMean prior s z‖ ≤ S.bndE)
    {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (z + (Real.exp (u - s) - 1) • mhat))) ≤ fineLocalCovConstant S.X.cm S.X.Cm * S.d1 ∧
    LocalMoments prior u (z + (Real.exp (u - s) - 1) • mhat) (S.X.cm / 72) ((18 + S.X.cm) * S.X.Cm)
        S.d1 ∧
    ‖Real.exp (u - s) • mhat - Channel.posteriorMean prior u
        (z + (Real.exp (u - s) - 1) • mhat)‖ ≤
      3 * S.bndE + fineLocalMeanTimeConstant S.X.cm S.X.Cm * h * (S.d1 * Real.sqrt S.d1) := by
  have hd1 : 1 ≤ S.d1 := S.sched.common.one_lt_d1.le
  have hd10 : 0 < S.d1 := S.d1_pos
  have hr := S.thousand_h_d1_le_radius hh hf
  have hmargin : h * S.d1 ≤ fineLocalRadius S.X.cm S.X.Cm := by nlinarith [mul_pos hh hd10]
  have hΔ : 3 * h * S.bndE * Real.sqrt S.d1 ≤ fineLocalRadius S.X.cm S.X.Cm := by
    have h1 := S.bndE_mul_sqrt_d1_le
    calc 3 * h * S.bndE * Real.sqrt S.d1 = 3 * h * (S.bndE * Real.sqrt S.d1) := by ring
      _ ≤ 3 * h * S.d1 := by gcongr
      _ ≤ _ := by nlinarith [mul_pos hh hd10]
  exact dirApproxV3Bnd_euler_certificate prior s h z mhat S.X.cm_pos S.X.Cm_ge hd1 hh
    (S.three_h_le_one hh hf) hm hE S.bndE_nonneg hmargin hΔ (S.three_B_h_d1_le_one hh hf) hu

/-- The residual margin of the boundary predictor: for `0 < h ≤ h_f`,
`3 E_b + A h d₁^{3/2} ≤ 4 E_b` (`A = fineLocalMeanTimeConstant`), i.e. `ε_res ≤ 4 ε_b/𝔏₂ ≪ √d₂`. -/
theorem bnd_residual_le_four_E {h : ℝ} (hh : 0 < h) (hf : h ≤ S.hF) :
    3 * S.bndE + fineLocalMeanTimeConstant S.X.cm S.X.Cm * h * (S.d1 * Real.sqrt S.d1) ≤ 4 * S.bndE := by
  have hd10 := S.d1_pos
  have hs : 0 < Real.sqrt S.d1 := Real.sqrt_pos.2 hd10
  have hss : Real.sqrt S.d1 * Real.sqrt S.d1 = S.d1 := Real.mul_self_sqrt hd10.le
  have hL2 := S.L2_pos
  have hbig := S.L2_ge_big
  have hA := S.locA_le
  have hA0 := (Algorithm.Execution.fineLocalMeanTimeConstant_pos S.X.cm_pos S.X.Cm_ge).le
  have hL12 := S.L1_le_L2
  have hhd := S.h_mul_d1_le hf
  -- A h d1 √d1 ≤ L2 · L2⁻⁵ √d1 ≤ √d1 / L2⁴
  have h1 : fineLocalMeanTimeConstant S.X.cm S.X.Cm * h * (S.d1 * Real.sqrt S.d1) ≤
      S.L2 * (1 / S.L2 ^ 5) * Real.sqrt S.d1 := by
    have : fineLocalMeanTimeConstant S.X.cm S.X.Cm * h * (S.d1 * Real.sqrt S.d1) =
        fineLocalMeanTimeConstant S.X.cm S.X.Cm * (h * S.d1) * Real.sqrt S.d1 := by ring
    rw [this]
    have hh0 : 0 ≤ h * S.d1 := by positivity
    have := mul_le_mul (by linarith : fineLocalMeanTimeConstant S.X.cm S.X.Cm ≤ S.L2) hhd hh0 hL2.le
    exact mul_le_mul_of_nonneg_right this hs.le
  -- E_b ≥ √d₁ / (2 √L2) ≥ √d₁ / (2 L2)
  have hE : Real.sqrt S.d1 / (2 * S.L2) ≤ S.bndE := by
    apply (sq_le_sq₀ (by positivity) S.bndE_nonneg).mp
    rw [S.bndE_sq, div_pow, Real.sq_sqrt hd10.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ S.L2 := by linarith
    exact mul_le_mul_of_nonneg_left (by nlinarith) hd10.le
  have h2 : S.L2 * (1 / S.L2 ^ 5) * Real.sqrt S.d1 ≤ S.bndE := by
    have h4 : S.L2 * (1 / S.L2 ^ 5) ≤ 1 / (2 * S.L2) := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (2 : ℝ) * S.L2 ^ 2 ≤ S.L2 ^ 5 := by
        have : (2 : ℝ) ≤ S.L2 ^ 3 := by
          have : (1 : ℝ) ≤ S.L2 := by linarith
          nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 147460) hbig 3,
            (by norm_num : (2:ℝ) ≤ 147460 ^ 3)]
        calc 2 * S.L2 ^ 2 ≤ S.L2 ^ 3 * S.L2 ^ 2 := by nlinarith [pow_pos hL2 2]
          _ = S.L2 ^ 5 := by ring
      nlinarith
    calc S.L2 * (1 / S.L2 ^ 5) * Real.sqrt S.d1 ≤ 1 / (2 * S.L2) * Real.sqrt S.d1 :=
          mul_le_mul_of_nonneg_right h4 hs.le
      _ = Real.sqrt S.d1 / (2 * S.L2) := by ring
      _ ≤ S.bndE := hE
  linarith

end DirApproxV3Bnd

end SqrtDiffusion.Algorithm.DirectApprox
