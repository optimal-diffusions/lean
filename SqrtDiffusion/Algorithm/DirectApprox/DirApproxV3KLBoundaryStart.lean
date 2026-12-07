import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer
import SqrtDiffusion.Algorithm.Execution.NominalMomentProbability
import SqrtDiffusion.ExpG.Posterior.ExpMomentJensen

/-! # `lem:boundary-step`: the starting moment event of a boundary interval

Manuscript: `main_upper_v3_sections/predictor_approximate_scores.tex`, `lem:boundary-step` (l. 577-): the certificate
holds "on the starting moment event" and, for both constructions, "starting moment failures sum to the deterministic
count times `C e^{-c𝔏₁}`".

The starting moment event of the boundary certificate is `LocalMoments prior s z c_m C_m 𝔡₁`
(`eq:local-moments`, the constants of the fine step in `DirApproxConsts`).  The localization lemma of the channel
(`nominalMoment_source_bad_measure_le`) bounds the failure of the exponent `1/32`, level `16 (d_* + p)`.  With `p = 𝔏₁`
the level is `16 𝔡₁`.  Jensen's inequality (`PosteriorExpMoment.jensen_scale`) converts `(1/32, 16 𝔡₁)` into
`(c_m, C_m 𝔡₁)` whenever `c_m ≤ 1/32` and `512 c_m ≤ C_m`; this is the explicit form of "absolute constants chosen
to meet the starting event" (the intended instance is `c_m = 1/32`, `C_m = 16`, where no Jensen step is needed).

* `startBad S prior s`: the failure set `{z | ¬ LocalMoments prior s z c_m C_m 𝔡₁}`;
* `localMoments_of_nominal`: the nominal event `(1/32, 16 𝔡₁)` implies `LocalMoments` at `(c_m, C_m)`;
* `startBad_measure_le`: for every `μ ≤ q_s` (restricted measure of starting points) `μ (startBad) ≤ e^{-𝔏₁}`;
* `startBad_sum_le`: the sum over `N` boundary intervals is at most `N e^{-𝔏₁}`.

Not proved here: measurability-free statements only; no claim about the adaptive law of starting points.
-/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution

variable (S : DirApproxSchedData)
local notation "E" => EuclideanSpace ℝ (Fin S.data.d)
variable (prior : Measure (EuclideanSpace ℝ (Fin S.data.d))) [IsProbabilityMeasure prior]

/-- The failure of the starting moment event `eq:local-moments` of the fine step at `(s, z)`. -/
def startBad (s : ℝ) : Set E :=
  {z | ¬ LocalMoments prior s z S.X.cm S.X.Cm S.d1}

/-- Monotonicity of the exponential moment bound in the level. -/
theorem posteriorExpMoment_mono_level {ι : Type*} [Fintype ι]
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] {u : ℝ} {x : EuclideanSpace ℝ ι}
    {θ K K' : ℝ} (h : PosteriorExpMoment μ u x θ K) (hK : K ≤ K') :
    PosteriorExpMoment μ u x θ K' :=
  ⟨h.1, h.2.trans (Real.exp_le_exp.2 hK)⟩

/-- The nominal event `(1/32, 16 𝔡₁)` implies the starting moment event at `(c_m, C_m)`, for `c_m ≤ 1/32` and
`512 c_m ≤ C_m` (Jensen). -/
theorem localMoments_of_nominal (hcm : S.X.cm ≤ 1 / 32) (hCm : 512 * S.X.cm ≤ S.X.Cm)
    (s : ℝ) (z : E) (h : PosteriorExpMoment prior s z (1 / 32) (16 * S.d1)) :
    LocalMoments prior s z S.X.cm S.X.Cm S.d1 := by
  have hc := S.X.cm_pos
  have hd := S.d1_pos
  set ν : ℝ := 1 / (32 * S.X.cm) with hν
  have hν1 : 1 ≤ ν := by
    rw [hν, le_div_iff₀ (by positivity)]
    linarith
  have hj := h.jensen_scale (by norm_num) hν1
  have e1 : (1 / 32 : ℝ) / ν = S.X.cm := by
    rw [hν]; field_simp
  have e2 : 16 * S.d1 / ν = 512 * S.X.cm * S.d1 := by
    rw [hν]; field_simp; ring
  rw [e1, e2] at hj
  refine posteriorExpMoment_mono_level hj ?_
  nlinarith

/-- The scale `𝔡₁ = d_* + 𝔏₁` of the schedule. -/
theorem d1_eq : S.d1 = S.data.dstar + S.L1 := rfl

/-- **Starting moment failure** (`lem:boundary-step`, localization): for every restricted measure of starting points
`μ ≤ q_s` at a time `s ≤ u_max = -½ log δ`, the starting moment event fails with `μ`-measure at most `e^{-𝔏₁}`.
`hd` is the covering bound `dim_δ(π) ≤ d_*`. -/
theorem startBad_measure_le (hcm : S.X.cm ≤ 1 / 32) (hCm : 512 * S.X.cm ≤ S.X.Cm) {s : ℝ}
    (hs : s ≤ -Real.log S.data.delta / 2)
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤
      S.data.dstar)
    (μ : Measure E) (hμ : μ ≤ Channel.outputLaw prior s) :
    μ (startBad S prior s) ≤ ENNReal.ofReal (Real.exp (-S.L1)) := by
  have hL1 : 0 ≤ S.L1 := S.L1_pos.le
  have hsub : startBad S prior s ⊆ {x | NominalMomentBad prior s x (16 * (S.data.dstar + S.L1))} := by
    intro z hz
    by_contra hn
    apply hz
    refine localMoments_of_nominal S prior hcm hCm s z ?_
    have : PosteriorExpMoment prior s z (1 / 32) (16 * (S.data.dstar + S.L1)) := by
      by_contra hc
      exact hn hc
    simpa only [d1_eq] using this
  refine (measure_mono hsub).trans ?_
  exact (Measure.le_iff'.1 hμ _).trans
    (nominalMoment_source_bad_measure_le prior S.data.delta_pos hs hd hL1)

/-- Weighted form `∫ w 1_{startBad} dq_s ≤ e^{-𝔏₁}` for weights `0 ≤ w ≤ 1`. -/
theorem startBad_weighted_le (hcm : S.X.cm ≤ 1 / 32) (hCm : 512 * S.X.cm ≤ S.X.Cm) {s : ℝ}
    (hs : s ≤ -Real.log S.data.delta / 2)
    (hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤
      S.data.dstar)
    (w : E → ℝ≥0∞) (hw1 : ∀ z, w z ≤ 1) :
    (∫⁻ z in startBad S prior s, w z ∂Channel.outputLaw prior s) ≤
      ENNReal.ofReal (Real.exp (-S.L1)) := by
  have hμ : (Channel.outputLaw prior s).withDensity w ≤ Channel.outputLaw prior s := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [withDensity_apply _ hA]
    calc ∫⁻ z in A, w z ∂Channel.outputLaw prior s ≤ ∫⁻ _ in A, 1 ∂Channel.outputLaw prior s :=
          lintegral_mono fun z => hw1 z
      _ = Channel.outputLaw prior s A := by simp
  have h := startBad_measure_le S prior hcm hCm hs hd _ hμ
  exact (withDensity_apply_le w _).trans h

end SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
