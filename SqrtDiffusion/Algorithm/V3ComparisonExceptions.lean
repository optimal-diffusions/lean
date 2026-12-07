import SqrtDiffusion.Algorithm.V3ComparisonStepBounds
import SqrtDiffusion.Algorithm.V3ComparisonCounts
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLParamTableTime

/-! # `cor:first-exception` on the v3 grid

`top_down_proof.tex`, Section 6.1 (*Corollary* `cor:first-exception`, Claim `claim:exceptions`);
`docs/implementation/V3-comparison.md`.

*The first exception occurs during some local step, on an interval of the grid that the comparison process reaches.
By `lem:comparison-exact` the event of reaching a given interval satisfies the hypothesis of
`prop:certificate`(ii).  Sum over all intervals the grid can produce.*

`firstException_prob_le` sums the T5 per-step bounds (`stepBound_coarse`, `stepBound_boundary`) over the potential
intervals of a `V3Grid` (`G.coarse` and the `G.boundaryCount` boundary intervals), against the law `Pc` of the recorded
history of the comparison process.  The run enters through `reach_I`, the event that the interval `I` is reached, the
readout `st_I` of its starting state, and the seeds `sd_I` of its tests:

* `hstart`: the restricted measure of starting states on `reach_I` is dominated by `q_{s_I}`
  (`eq:restricted-start`, `ComparisonRun.restrictedStart_le`);
* `hfresh`: on `reach_I` the seeds are fresh, i.e. the joint law of (starting state, seeds) is the product of the
  restricted law of starting states and the seed law (the tests use their own randomness, drawn after the interval is
  reached); boundary steps have no seeds;
* `hFE`: the first exception is contained in the union of the per-step exceptions of the reached intervals.

The conclusion is the explicit sum
`D L_u α + (D L_u/h_f) a + N_b (2𝔏₂²ε_sc²/𝔡₂ + e^{-𝔏₁})`
with `α = K 𝔏₂⁹ ε_sc²/η`, `a` the tail of `coarseTail`, `D = G.fineDepth`, `L_u = G.span`, `N_b = G.boundaryCount`.
`firstException_prob_le'` collects it into `Cε ε_sc²/η + τ`, `Cε = D L_u K 𝔏₂⁹ + N_b 2𝔏₂²/𝔡₂`, using `η ≤ 1/2`.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3Comparison

open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.Execution
  SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards DirApproxSchedData
  SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLBoundary
  SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3BndConsumer SqrtDiffusion.Algorithm.DirectApprox.KLParamTable

/-- The hypotheses of the approximate-score per-step layer (T5) at the time horizon `umax`: the schedule calibration
and test factors of `predictor_certificate_approx_firstExc`, the finite second moment of the prior, a jointly
measurable approximate score satisfying the score error assumption `eq:score-assumption-normalized`, the covering bound
`dim_δ(π) ≤ d⋆`, and the boundary moment constants. -/
structure ApproxLayer (S : DirApproxSchedData) (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
    [IsProbabilityMeasure prior]
    (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d))
    (umax εsc : ℝ) : Prop where
  cal : DirKLSchedCal S
  hκ : S.X.κ ≤ 1 / 64
  hκmix : S.X.κmix ≤ 1
  hκlow : 1 / 4 + 4 / S.L1 ≤ S.X.κmix
  hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞
  hscore : Measurable (Function.uncurry score)
  hass : ScoreErrorAssumption prior (Oracle.normalizedField score) umax εsc
  hd : Channel.intrinsicDimension (Fintype.card (Fin S.data.d)) S.data.delta prior.support ≤ S.data.dstar
  hcm : S.X.cm ≤ 1 / 32
  hCm : 512 * S.X.cm ≤ S.X.Cm

theorem map_prodMk_unit {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    (μ : Measure Ω) [SFinite μ] (f : Ω → E) (hf : Measurable f) :
    μ.map (fun x => (f x, PUnit.unit)) = (μ.map f).prod (Measure.dirac PUnit.unit) := by
  rw [Measure.prod_dirac, Measure.map_map (measurable_prodMk_right) hf]
  rfl

variable (S : DirApproxSchedData) (prior : Measure (EuclideanSpace ℝ (Fin S.data.d)))
  [IsProbabilityMeasure prior]
  (score : ℝ → EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d)) (εsc : ℝ)
  (G : V3Grid) (hGc : G.hC = S.hC) (hGf : G.hF = S.hF) (hGu : G.uMax = -Real.log S.data.delta / 2)
  (L : ApproxLayer S prior score G.uMax εsc)

include hGc hGf hGu L in
/-- **`cor:first-exception`** (the union bound over the potential intervals of the grid; see the module header). -/
theorem firstException_prob_le {Ω : Type*} [MeasurableSpace Ω] (Pc : Measure Ω) [SFinite Pc]
    (reachC : (Σ _ : ℕ, ℕ) → Set Ω) (stC : (Σ _ : ℕ, ℕ) → Ω → EuclideanSpace ℝ (Fin S.data.d))
    (hstC : ∀ p, Measurable (stC p))
    (sdC : (p : Σ _ : ℕ, ℕ) → Ω → DirApproxV3KLFlat (schedParams S (G.mesh p.1)) (Fin S.data.d))
    (hsdC : ∀ p, Measurable (sdC p))
    (hstartC : ∀ p ∈ G.coarse,
      (Pc.restrict (reachC p)).map (stC p) ≤ Channel.outputLaw prior (G.start p))
    (hfreshC : ∀ p ∈ G.coarse,
      (Pc.restrict (reachC p)).map (fun x => (stC p x, sdC p x)) =
        ((Pc.restrict (reachC p)).map (stC p)).prod
          (dirApproxV3KLSeedLaw (schedParams S (G.mesh p.1)) (Fin S.data.d)))
    (reachB : ℕ → Set Ω) (stB : ℕ → Ω → EuclideanSpace ℝ (Fin S.data.d))
    (hstB : ∀ j, Measurable (stB j))
    (hstartB : ∀ j ∈ range G.boundaryCount,
      (Pc.restrict (reachB j)).map (stB j) ≤ Channel.outputLaw prior (G.boundaryPiece j).left)
    (FE : Set Ω)
    (hFE : FE ⊆
      (⋃ p ∈ G.coarse, reachC p ∩
        {x | (stC p x, sdC p x) ∈ dirKLMsException S (G.mesh p.1) prior score (G.start p)}) ∪
      (⋃ j ∈ range G.boundaryCount, reachB j ∩
        {x | stB j x ∈ boundaryException S prior score (G.boundaryPiece j).left
          (G.boundaryPiece j).length})) :
    Pc FE ≤ ENNReal.ofReal (G.fineDepth * (G.span * coarseSlope S εsc) +
      G.fineDepth * (G.span / G.hF * coarseTail S) +
      G.boundaryCount * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1))) := by
  have hq : ∀ u, Channel.outputLaw prior u Set.univ ≤ 1 := fun u => by
    have : IsProbabilityMeasure (Channel.outputLaw prior u) := inferInstance
    exact (measure_univ).le
  set UC := ⋃ p ∈ G.coarse, reachC p ∩
    {x | (stC p x, sdC p x) ∈ dirKLMsException S (G.mesh p.1) prior score (G.start p)} with hUC
  set UB := ⋃ j ∈ range G.boundaryCount, reachB j ∩
    {x | stB j x ∈ boundaryException S prior score (G.boundaryPiece j).left
      (G.boundaryPiece j).length} with hUB
  -- the coarse intervals
  have hC : Pc UC ≤ ENNReal.ofReal (G.fineDepth * (G.span * coarseSlope S εsc) +
      G.fineDepth * (G.span / G.hF * coarseTail S)) := by
    have h1 := firstException_le_sum (Sd := fun p : Σ _ : ℕ, ℕ =>
        DirApproxV3KLFlat (schedParams S (G.mesh p.1)) (Fin S.data.d)) Pc (Channel.outputLaw prior)
      G.coarse (fun p => G.start p) reachC stC hstC sdC hsdC
      (fun p => dirApproxV3KLSeedLaw (schedParams S (G.mesh p.1)) (Fin S.data.d))
      (fun p => dirKLMsException S (G.mesh p.1) prior score (G.start p))
      (fun p => ENNReal.ofReal (coarseSlope S εsc * G.mesh p.1 + coarseTail S)) hq hstartC hfreshC
      (fun p hp => by
        have hF : S.hF < G.mesh p.1 := hGf ▸ G.hF_lt_mesh hp
        have hhi : G.mesh p.1 ≤ S.hC := hGc ▸ G.mesh_le_hC p.1
        have h4 := G.start_add_four_le hp
        have hu := hu_of_four S hF.le (umax := G.uMax) h4
        have hs : G.start p ≤ -Real.log S.data.delta / 2 := hGu ▸ (G.start_lt_uMax hp).le
        exact stepBound_coarse L.cal L.hκ L.hκmix L.hκlow hF hhi prior L.hprior score L.hscore
          (G.start p) G.uMax εsc L.hass hu hs L.hd)
      UC hUC.subset
    exact h1.trans (coarse_ofReal_sum_le G (coarseSlope_nonneg S εsc) (coarseTail_nonneg S))
  -- the boundary intervals
  have hB : Pc UB ≤ ENNReal.ofReal (G.boundaryCount *
      (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1))) := by
    have hbb : 0 ≤ 2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1) := by
      have := S.d2_pos
      positivity
    have h1 := firstException_le_sum (Sd := fun _ : ℕ => PUnit.{1}) Pc (Channel.outputLaw prior)
      (range G.boundaryCount) (fun j => (G.boundaryPiece j).left) reachB stB hstB
      (fun _ _ => PUnit.unit.{1}) (fun _ => measurable_const) (fun _ => Measure.dirac PUnit.unit.{1})
      (fun j => boundaryException S prior score (G.boundaryPiece j).left (G.boundaryPiece j).length ×ˢ
        Set.univ)
      (fun _ => ENNReal.ofReal (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + ENNReal.ofReal (Real.exp (-S.L1)))
      hq hstartB
      (fun j hj => map_prodMk_unit _ _ (hstB j))
      (fun j hj => by
        have hlt := boundaryPiece_left_lt G (Finset.mem_range.1 hj)
        exact stepBound_boundary S prior score L.hscore _ L.hass (hlt.le) L.hcm L.hCm
          (hGu ▸ hlt.le) L.hd)
      UB (by
        intro x hx
        simp only [hUB, Set.mem_iUnion] at hx ⊢
        obtain ⟨j, hj, hx1, hx2⟩ := hx
        exact ⟨j, hj, hx1, by simpa using hx2⟩)
    refine h1.trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_add
      (by have := S.d2_pos; positivity) (Real.exp_pos _).le,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  calc Pc FE ≤ Pc (UC ∪ UB) := measure_mono hFE
    _ ≤ Pc UC + Pc UB := measure_union_le _ _
    _ ≤ _ := by
      refine (add_le_add hC hB).trans ?_
      rw [← ENNReal.ofReal_add (by
        have := coarseSlope_nonneg S εsc
        have := coarseTail_nonneg S
        have := G.span_pos
        have := G.hF_pos
        positivity) (by
        have := S.d2_pos
        positivity)]

/-- The score-error coefficient and the tail of `firstException_prob_le`: `Cε = D L_u K 𝔏₂⁹ + N_b 2𝔏₂²/𝔡₂`,
`τ = D (L_u/h_f) a + N_b e^{-𝔏₁}`. -/
def exceptionCoef : ℝ :=
  G.fineDepth * G.span * (dirKLPredScoreConst S * S.L2 ^ 9) + G.boundaryCount * (2 * S.L2 ^ 2 / S.d2)

def exceptionTail : ℝ :=
  G.fineDepth * (G.span / G.hF * coarseTail S) + G.boundaryCount * Real.exp (-S.L1)

include hGc hGf hGu L in
/-- **`cor:first-exception` in the form `Cε ε_sc²/η + τ`** (the document's `𝔏₂^C ε_sc²/η + ξ²/(CW)` after bounding the
counts `D, L_u, N_b` and the tail `τ`; `η ≤ 1/2` turns `ε_sc²` into `ε_sc²/η`). -/
theorem firstException_prob_le' {Ω : Type*} [MeasurableSpace Ω] (Pc : Measure Ω) [SFinite Pc]
    (reachC : (Σ _ : ℕ, ℕ) → Set Ω) (stC : (Σ _ : ℕ, ℕ) → Ω → EuclideanSpace ℝ (Fin S.data.d))
    (hstC : ∀ p, Measurable (stC p))
    (sdC : (p : Σ _ : ℕ, ℕ) → Ω → DirApproxV3KLFlat (schedParams S (G.mesh p.1)) (Fin S.data.d))
    (hsdC : ∀ p, Measurable (sdC p))
    (hstartC : ∀ p ∈ G.coarse,
      (Pc.restrict (reachC p)).map (stC p) ≤ Channel.outputLaw prior (G.start p))
    (hfreshC : ∀ p ∈ G.coarse,
      (Pc.restrict (reachC p)).map (fun x => (stC p x, sdC p x)) =
        ((Pc.restrict (reachC p)).map (stC p)).prod
          (dirApproxV3KLSeedLaw (schedParams S (G.mesh p.1)) (Fin S.data.d)))
    (reachB : ℕ → Set Ω) (stB : ℕ → Ω → EuclideanSpace ℝ (Fin S.data.d))
    (hstB : ∀ j, Measurable (stB j))
    (hstartB : ∀ j ∈ range G.boundaryCount,
      (Pc.restrict (reachB j)).map (stB j) ≤ Channel.outputLaw prior (G.boundaryPiece j).left)
    (FE : Set Ω)
    (hFE : FE ⊆
      (⋃ p ∈ G.coarse, reachC p ∩
        {x | (stC p x, sdC p x) ∈ dirKLMsException S (G.mesh p.1) prior score (G.start p)}) ∪
      (⋃ j ∈ range G.boundaryCount, reachB j ∩
        {x | stB j x ∈ boundaryException S prior score (G.boundaryPiece j).left
          (G.boundaryPiece j).length})) :
    Pc FE ≤ ENNReal.ofReal (exceptionCoef S G * εsc ^ 2 / S.eta + exceptionTail S G) := by
  refine (firstException_prob_le S prior score εsc G hGc hGf hGu L Pc reachC stC hstC sdC hsdC
    hstartC hfreshC reachB stB hstB hstartB FE hFE).trans (ENNReal.ofReal_le_ofReal ?_)
  have hη := S.sched.eta_pos
  have hη1 : S.eta ≤ 1 := (eta_le_half S).trans (by norm_num)
  have hd := S.d2_pos
  have hL2 := S.L2_pos
  have hε : 0 ≤ εsc ^ 2 := sq_nonneg εsc
  have hK := dirKLPredScoreConst_nonneg S
  have hNb : 0 ≤ (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) := by positivity
  have h1 : (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) ≤
      (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 / S.eta := by
    have e : (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) =
        (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 := by ring
    rw [e, le_div_iff₀ hη]
    have : 0 ≤ (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 := by positivity
    nlinarith
  have e2 : (G.fineDepth : ℝ) * (G.span * coarseSlope S εsc) =
      (G.fineDepth * G.span * (dirKLPredScoreConst S * S.L2 ^ 9)) * εsc ^ 2 / S.eta := by
    unfold coarseSlope
    ring
  unfold exceptionCoef exceptionTail
  have e3 : (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2 + Real.exp (-S.L1)) =
      (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 * εsc ^ 2 / S.d2) + G.boundaryCount * Real.exp (-S.L1) := by
    ring
  have e4 : (G.fineDepth * G.span * (dirKLPredScoreConst S * S.L2 ^ 9) +
      G.boundaryCount * (2 * S.L2 ^ 2 / S.d2)) * εsc ^ 2 / S.eta =
      (G.fineDepth * G.span * (dirKLPredScoreConst S * S.L2 ^ 9)) * εsc ^ 2 / S.eta +
      (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) * εsc ^ 2 / S.eta := by ring
  rw [e3, e4, e2]
  linarith

include hGc hGf in
/-- **`Cε ≤ C 𝔏₂¹¹`**: with `L_u ≤ C_u 𝔏₁` (`Common.reservation_window_le_linear`) the coefficient of `ε_sc²/η` is at most
`((2 C_{𝔏₂} + 5) C_u K + 10 + 2 C_u) 𝔏₂¹¹` (`fineDepth_le`, `boundaryCount_le`, `𝔏₁ ≤ 𝔏₂`, `𝔡₂ ≥ 1`). -/
theorem exceptionCoef_le (Cu : ℝ) (hCu : 0 ≤ Cu) (hspan : G.span ≤ Cu * S.L1) :
    exceptionCoef S G ≤
      ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S + 10 + 2 * Cu) * S.L2 ^ 11 := by
  have hD := fineDepth_le S G hGc hGf
  have hN := boundaryCount_le S G hGc hGf
  have hL1 := S.one_lt_L1
  have hL2 : 1 ≤ S.L2 := S.L2_ge_one
  have hL12 := S.L1_le_L2
  have hd1 := S.sched.common.one_lt_d2
  have hd : 0 < S.d2 := S.d2_pos
  have hK := dirKLPredScoreConst_nonneg S
  have hspanp := G.span_pos
  have hCL : 0 ≤ 2 * (S.c.CL2 : ℝ) + 5 := by positivity
  unfold exceptionCoef
  -- the coarse part
  have h1 : (G.fineDepth : ℝ) * G.span * (dirKLPredScoreConst S * S.L2 ^ 9) ≤
      (2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S * S.L2 ^ 11 := by
    have hDL : (G.fineDepth : ℝ) * G.span ≤ ((2 * (S.c.CL2 : ℝ) + 5) * S.L1) * (Cu * S.L1) :=
      mul_le_mul hD hspan hspanp.le (by positivity)
    have hLL : S.L1 * S.L1 ≤ S.L2 ^ 2 := by nlinarith
    have : (2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S * S.L2 ^ 11 =
        ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S) * (S.L2 ^ 2 * S.L2 ^ 9) := by ring
    rw [this]
    calc (G.fineDepth : ℝ) * G.span * (dirKLPredScoreConst S * S.L2 ^ 9)
        ≤ (((2 * (S.c.CL2 : ℝ) + 5) * S.L1) * (Cu * S.L1)) * (dirKLPredScoreConst S * S.L2 ^ 9) :=
          mul_le_mul_of_nonneg_right hDL (by positivity)
      _ = ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S) * (S.L1 * S.L1 * S.L2 ^ 9) := by ring
      _ ≤ ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S) * (S.L2 ^ 2 * S.L2 ^ 9) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hLL (by positivity)) (by positivity)
  -- the boundary part
  have h2 : (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) ≤ (10 + 2 * Cu) * S.L2 ^ 11 := by
    have e : (G.boundaryCount : ℝ) * (2 * S.L2 ^ 2 / S.d2) ≤
        (4 * S.d2 + G.span * S.L2 ^ 4 * S.d2 + 1) * (2 * S.L2 ^ 2 / S.d2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have e2 : (4 * S.d2 + G.span * S.L2 ^ 4 * S.d2 + 1) * (2 * S.L2 ^ 2 / S.d2) =
        8 * S.L2 ^ 2 + 2 * G.span * S.L2 ^ 6 + 2 * S.L2 ^ 2 / S.d2 := by
      field_simp
      ring
    have e3 : 2 * S.L2 ^ 2 / S.d2 ≤ 2 * S.L2 ^ 2 := by
      rw [div_le_iff₀ hd]; nlinarith [sq_nonneg S.L2]
    have e4 : G.span * S.L2 ^ 6 ≤ Cu * S.L2 ^ 7 := by
      calc G.span * S.L2 ^ 6 ≤ (Cu * S.L1) * S.L2 ^ 6 :=
            mul_le_mul_of_nonneg_right hspan (by positivity)
        _ ≤ (Cu * S.L2) * S.L2 ^ 6 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL12 hCu) (by positivity)
        _ = Cu * S.L2 ^ 7 := by ring
    have e5 : S.L2 ^ 2 ≤ S.L2 ^ 11 := pow_le_pow_right₀ hL2 (by norm_num)
    have e6 : S.L2 ^ 7 ≤ S.L2 ^ 11 := pow_le_pow_right₀ hL2 (by norm_num)
    have e7 : 0 ≤ Cu * S.L2 ^ 7 := by positivity
    nlinarith
  nlinarith

include hGc hGf hGu L in
/-- **Claim C (`claim:exceptions`)**: under the comparison process the first exception has probability at most
`LC ε_sc²/η + τ`, `LC = ((2 C_{𝔏₂} + 5) C_u K + 10 + 2 C_u) 𝔏₂¹¹`, `τ` the tail of `exceptionTail`
(`τ ≤ ξ²/(C W)` is the choice of `C_{𝔏₁}`: `htail`). -/
theorem firstException_claimC {Ω : Type*} [MeasurableSpace Ω] (Pc : Measure Ω) [SFinite Pc]
    (reachC : (Σ _ : ℕ, ℕ) → Set Ω) (stC : (Σ _ : ℕ, ℕ) → Ω → EuclideanSpace ℝ (Fin S.data.d))
    (hstC : ∀ p, Measurable (stC p))
    (sdC : (p : Σ _ : ℕ, ℕ) → Ω → DirApproxV3KLFlat (schedParams S (G.mesh p.1)) (Fin S.data.d))
    (hsdC : ∀ p, Measurable (sdC p))
    (hstartC : ∀ p ∈ G.coarse,
      (Pc.restrict (reachC p)).map (stC p) ≤ Channel.outputLaw prior (G.start p))
    (hfreshC : ∀ p ∈ G.coarse,
      (Pc.restrict (reachC p)).map (fun x => (stC p x, sdC p x)) =
        ((Pc.restrict (reachC p)).map (stC p)).prod
          (dirApproxV3KLSeedLaw (schedParams S (G.mesh p.1)) (Fin S.data.d)))
    (reachB : ℕ → Set Ω) (stB : ℕ → Ω → EuclideanSpace ℝ (Fin S.data.d))
    (hstB : ∀ j, Measurable (stB j))
    (hstartB : ∀ j ∈ range G.boundaryCount,
      (Pc.restrict (reachB j)).map (stB j) ≤ Channel.outputLaw prior (G.boundaryPiece j).left)
    (FE : Set Ω)
    (hFE : FE ⊆
      (⋃ p ∈ G.coarse, reachC p ∩
        {x | (stC p x, sdC p x) ∈ dirKLMsException S (G.mesh p.1) prior score (G.start p)}) ∪
      (⋃ j ∈ range G.boundaryCount, reachB j ∩
        {x | stB j x ∈ boundaryException S prior score (G.boundaryPiece j).left
          (G.boundaryPiece j).length}))
    (Cu : ℝ) (hCu : 0 ≤ Cu) (hspan : G.span ≤ Cu * S.L1) (τ : ℝ) (htail : exceptionTail S G ≤ τ) :
    Pc FE ≤ ENNReal.ofReal
      (((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S + 10 + 2 * Cu) * S.L2 ^ 11 *
        εsc ^ 2 / S.eta + τ) := by
  refine (firstException_prob_le' S prior score εsc G hGc hGf hGu L Pc reachC stC hstC sdC hsdC
    hstartC hfreshC reachB stB hstB hstartB FE hFE).trans (ENNReal.ofReal_le_ofReal ?_)
  have hη := S.sched.eta_pos
  have hcoef := exceptionCoef_le S G hGc hGf Cu hCu hspan
  have hε : 0 ≤ εsc ^ 2 := sq_nonneg εsc
  have : exceptionCoef S G * εsc ^ 2 / S.eta ≤
      ((2 * (S.c.CL2 : ℝ) + 5) * Cu * dirKLPredScoreConst S + 10 + 2 * Cu) * S.L2 ^ 11 *
        εsc ^ 2 / S.eta :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hε) hη.le
  linarith

end SqrtDiffusion.Algorithm.V3Comparison
