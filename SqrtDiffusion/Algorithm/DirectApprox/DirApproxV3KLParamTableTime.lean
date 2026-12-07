import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLParamTable
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLFirstExc
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLLastCoarseMs

/-! # The time-room hypothesis `hu` from the grid, the non-empty coarse range, and the table-instantiated capstones

`docs/implementation/T5-v3-paramtable.md`.

* `hu_of_four`: for a coarse step `[s, s + h]` with `h_f ≤ h`, the time room `s + 3h + log b ≤ u_max` of the capstones (`b = √(1 + a_h)`) follows from `s + 4h ≤ u_max`, because
  `log b ≤ a_h/2 ≤ h/2` (`a_h = c_a η h`, `c_a < 1/10`, `η ≤ 1/𝔏₂`).
* `hu_of_manuscript_root`: the manuscript's root intervals `[S, S + h_c] ⊆ [u_min, u_max - 3h_c]` (`S + 4h_c ≤ u_max`, `appendix_algorithmic_details.tex`, `eq:approximate-deterministic-grid`) and
  all their dyadic descendants satisfy it with `u_max = -½ log δ` exactly: **no extension of the score error assumption beyond `u_max` is needed**.
* `hu_of_referenceDescendant`: the same for the dyadic descendants of the roots of the Lean `ShiftedGrid` (`referenceRoot`, margin 6: `s + 5h ≤ terminal`), `terminal = u_max`.
* `hF_lt_hC_iff`, `hF_lt_hC_of_regime`: the coarse range `h_f < h_c` is non-empty iff `(n₀ + 𝔏₁) 𝔏₂² < 𝔡₁`.
* `firstExc_of_table`, `lastCoarse_of_table`: the capstones `predictor_certificate_approx_firstExc`, `lastCoarse_acceptance_approx_ms` with `DirKLSchedCal`, `κ ≤ 1/64`,
  `κ_mix ∈ [1/4 + 4/𝔏₁, 1]`, `DirKLSchedCalLast` and `hu` derived from an `EarlyChoice` and the grid. -/

open scoped ENNReal
set_option maxHeartbeats 6400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.defProp false

noncomputable section
namespace SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
open MeasureTheory
open SqrtDiffusion SqrtDiffusion.Parameters SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.DirectApprox.KLSchedGuards

section Time

variable (S : DirApproxSchedData)

/-- `a_h ≤ h` for `h ≥ h_f` (`a_h = c_a η h`, `c_a < 1/10`, `η ≤ 1/𝔏₂ ≤ 1`). -/
theorem prec_le_self {h : ℝ} (hF : S.hF ≤ h) : S.prec h ≤ h := by
  have hη := S.sched.retainedCal_eta_le_inv_L2
  have hL : (1 : ℝ) ≤ S.L2 := by have := L2_huge S; linarith
  have hη1 : S.sched.eta ≤ 1 := by
    refine hη.trans ?_
    rw [div_le_one (by linarith)]; exact hL
  have hca := S.c.ca_lt_tenth
  have hca0 := S.c.ca_pos
  have hη0 := S.sched.eta_pos
  have hh : 0 < h := lt_of_lt_of_le S.sched.hF_pos hF
  show S.sched.precision h ≤ h
  unfold ReferenceSchedule.precision ReferenceSchedule.barH
  rw [max_eq_left hF]
  have : S.sched.common.constants.ca * S.sched.eta ≤ 1 := by
    show S.c.ca * S.sched.eta ≤ 1
    nlinarith
  nlinarith

/-- `log b ≤ a_h / 2` for `b = √(1 + a_h)`. -/
theorem log_queryScale_le {h : ℝ} :
    Real.log (Oracle.queryScale (S.prec h)) ≤ S.prec h / 2 := by
  have ha := S.prec_pos h
  unfold Oracle.queryScale
  rw [Real.log_sqrt (by linarith)]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + S.prec h by linarith)
  linarith

/-- **Time room from four step sizes.**  A coarse step `[s, s + h]`, `h_f ≤ h`, with `s + 4h ≤ u_max` satisfies the hypothesis `hu : s + 3h + log b ≤ u_max` of the capstones. -/
theorem hu_of_four {h s umax : ℝ} (hF : S.hF ≤ h) (hs : s + 4 * h ≤ umax) :
    s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax := by
  have h1 := log_queryScale_le S (h := h)
  have h2 := prec_le_self S hF
  have hh : 0 < h := lt_of_lt_of_le S.sched.hF_pos hF
  linarith

/-- **The manuscript's root intervals** `[S₀, S₀ + h_c] ⊆ [u_min, u_max - 3h_c]` (that is `S₀ + 4h_c ≤ u_max`) and all coarse intervals `[s, s + h] ⊆ [S₀, S₀ + h_c]` of step size
`h_f ≤ h ≤ h_c` inside them satisfy `hu` with the *unextended* `u_max`. -/
theorem hu_of_manuscript_root {h s S0 umax : ℝ} (hF : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hsub : s + h ≤ S0 + S.hC) (hroot : S0 + 4 * S.hC ≤ umax) :
    s + 3 * h + Real.log (Oracle.queryScale (S.prec h)) ≤ umax :=
  hu_of_four S hF (by linarith)

/-- ... and the starting time is at most `u_max` (the hypothesis `s ≤ -½ log δ` of part (ii) when `u_max = -½ log δ`). -/
theorem s_le_umax_of_manuscript_root {h s S0 umax : ℝ} (hF : S.hF ≤ h) (hhi : h ≤ S.hC)
    (hsub : s + h ≤ S0 + S.hC) (hroot : S0 + 4 * S.hC ≤ umax) : s ≤ umax := by
  have hh : 0 < h := lt_of_lt_of_le S.sched.hF_pos hF
  linarith

theorem uMax_eq' : S.sched.common.uMax = -Real.log S.data.delta / 2 := by
  show -(1 / 2) * Real.log S.data.delta = -Real.log S.data.delta / 2
  ring

/-- **Dyadic descendants of the roots of the Lean reference grid** (`ShiftedGrid`, `referenceRoot`, margin 6, `s + 5h ≤ terminal`) satisfy `hu` with `u_max = terminal = -½ log δ`. -/
theorem hu_of_referenceDescendant (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ S.hC) {root : ℤ} {n j : ℕ}
    (hd : (Algorithm.referenceGrid S.sched x hx0 hx1).referenceDescendant S.hF root n j)
    (hF : S.hF ≤ (Algorithm.referenceGrid S.sched x hx0 hx1).mesh n) :
    (Algorithm.referenceGrid S.sched x hx0 hx1).descendantStart root n j +
        3 * (Algorithm.referenceGrid S.sched x hx0 hx1).mesh n +
        Real.log (Oracle.queryScale (S.prec ((Algorithm.referenceGrid S.sched x hx0 hx1).mesh n))) ≤
      -Real.log S.data.delta / 2 := by
  have h5 := (Algorithm.referenceGrid S.sched x hx0 hx1).referenceDescendant_geometry hd
  have hm := (Algorithm.referenceGrid S.sched x hx0 hx1).mesh_pos n
  have hterm : (Algorithm.referenceGrid S.sched x hx0 hx1).terminal = -Real.log S.data.delta / 2 :=
    uMax_eq' S
  rw [← hterm]
  exact hu_of_four S hF (by linarith [h5.2])

end Time

/-! ### The non-empty coarse range -/

section Range

variable {c : Constants} {data : ProblemData} (p : ReferenceSchedule c data)

/-- **`h_f < h_c` iff `(n₀ + 𝔏₁) 𝔏₂² < 𝔡₁`.** -/
theorem hF_lt_hC_iff : p.hF < p.hC ↔ (p.n0 + p.common.L1) * p.common.L2 ^ 2 < p.common.d1 := by
  have hL : 0 < p.common.L2 := p.common.L2_pos
  have hd1 : 0 < p.common.d1 := p.common.d1_pos
  have hn : 0 < p.n0 + p.common.L1 := add_pos p.n0_pos p.common.L1_pos
  unfold ReferenceSchedule.hF ReferenceSchedule.hC
  have hd2 : p.common.d2 = p.common.L2 * p.common.d1 := rfl
  have hq1 : 0 < (p.n0 + p.common.L1) * p.common.L2 ^ 7 := mul_pos hn (pow_pos hL _)
  have hq2 : 0 < p.common.L2 ^ 4 * p.common.d2 := mul_pos (pow_pos hL _) p.common.d2_pos
  rw [one_div_lt_one_div hq2 hq1, hd2]
  constructor
  · intro h
    have : p.common.L2 ^ 5 * ((p.n0 + p.common.L1) * p.common.L2 ^ 2) < p.common.L2 ^ 5 * p.common.d1 := by
      nlinarith [h]
    exact lt_of_mul_lt_mul_left this (by positivity)
  · intro h
    have : p.common.L2 ^ 5 * ((p.n0 + p.common.L1) * p.common.L2 ^ 2) < p.common.L2 ^ 5 * p.common.d1 :=
      mul_lt_mul_of_pos_left h (by positivity)
    nlinarith [this]

/-- **A regime for a non-empty coarse range**: `2 n₀ 𝔏₂² ≤ d⋆` and `2 𝔏₁ 𝔏₂² ≤ d⋆` (`𝔏₁, 𝔏₂` are logarithmic in `d/(√δ ξ)`). -/
theorem hF_lt_hC_of_regime (h1 : 2 * p.n0 * p.common.L2 ^ 2 ≤ data.dstar)
    (h2 : 2 * p.common.L1 * p.common.L2 ^ 2 ≤ data.dstar) : p.hF < p.hC := by
  rw [hF_lt_hC_iff]
  have hL1 := p.common.L1_pos
  have : p.common.d1 = data.dstar + p.common.L1 := rfl
  rw [this]
  nlinarith

end Range

/-! ### The capstones instantiated from the table -/

section Capstones

open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly

variable (T : EarlyChoice) (data : ProblemData) (sched : ReferenceSchedule T.c data)

/-- **`predictor_certificate_approx_firstExc` for the table**: the schedule hypotheses `DirKLSchedCal`, `κ ≤ 1/64`, `κ_mix ≤ 1`, `κ_mix ≥ 1/4 + 4/𝔏₁` and the time room `hu` are derived from
`T` and the single grid condition `s + 4h ≤ u_max`, `u_max = -½ log δ`. -/
theorem firstExc_of_table {h s : ℝ} (hF : (T.schedData data sched).hF < h) (hhi : h ≤ (T.schedData data sched).hC)
    (prior : Measure (EuclideanSpace ℝ (Fin (T.schedData data sched).data.d))) [IsProbabilityMeasure prior]
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    (score : ℝ → EuclideanSpace ℝ (Fin (T.schedData data sched).data.d) → EuclideanSpace ℝ (Fin (T.schedData data sched).data.d))
    (hscore : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hgrid : s + 4 * h ≤ -Real.log data.delta / 2) :
    type_of% (predictor_certificate_approx_firstExc (S := T.schedData data sched) (T.cal data sched)
      (T.kappa_le data sched) (T.kappaMix_le data sched) (T.kappaMix_ge data sched) hF hhi prior hprior score
      hscore s (-Real.log data.delta / 2) εsc hass
      (hu_of_four (T.schedData data sched) hF.le hgrid)) :=
  predictor_certificate_approx_firstExc (S := T.schedData data sched) (T.cal data sched)
      (T.kappa_le data sched) (T.kappaMix_le data sched) (T.kappaMix_ge data sched) hF hhi prior hprior score
      hscore s (-Real.log data.delta / 2) εsc hass
      (hu_of_four (T.schedData data sched) hF.le hgrid)

/-- **`lem:last-coarse-acceptance` (approximate scores) for the table**, `h_f < h ≤ min{h_c, 2h_f}`. -/
theorem lastCoarse_of_table {h s : ℝ} (hF : (T.schedData data sched).hF < h) (hhi : h ≤ (T.schedData data sched).hC)
    (h2 : h ≤ 2 * (T.schedData data sched).hF)
    (prior : Measure (EuclideanSpace ℝ (Fin (T.schedData data sched).data.d))) [IsProbabilityMeasure prior]
    (hprior : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≠ ∞)
    (score : ℝ → EuclideanSpace ℝ (Fin (T.schedData data sched).data.d) → EuclideanSpace ℝ (Fin (T.schedData data sched).data.d))
    (hscore : Measurable (Function.uncurry score)) (εsc : ℝ)
    (hass : ScoreErrorAssumption prior (Oracle.normalizedField score) (-Real.log data.delta / 2) εsc)
    (hgrid : s + 4 * h ≤ -Real.log data.delta / 2) :
    type_of% (lastCoarse_acceptance_approx_ms (S := T.schedData data sched) (T.cal data sched) prior
      (T.calLast data sched) hhi h2 hprior score hscore s (-Real.log data.delta / 2) εsc hass
      (hu_of_four (T.schedData data sched) hF.le hgrid) hF) :=
  lastCoarse_acceptance_approx_ms (S := T.schedData data sched) (T.cal data sched) prior
      (T.calLast data sched) hhi h2 hprior score hscore s (-Real.log data.delta / 2) εsc hass
      (hu_of_four (T.schedData data sched) hF.le hgrid) hF

end Capstones

end SqrtDiffusion.Algorithm.DirectApprox.KLParamTable
