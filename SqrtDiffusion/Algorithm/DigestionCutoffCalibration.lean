import SqrtDiffusion.Algorithm.DigestionRealQueryDomain
import SqrtDiffusion.Algorithm.DigestionNativeTerminalLedger
import SqrtDiffusion.Digestion.HeatInterface

/-! Exact score domain of the revised right sampler and the deterministic-time
translation of the caller's heat score risk to the native reverse law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.NovemberGridPadding.SinglePath SqrtDiffusion.Digestion
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

theorem selector_precision_clock_le_grid {T σ D ℓ : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hD : 0 < D) (hℓ : 1 ≤ ℓ)
    (hStart : σ ≤ T*D) :
    let N := ⌈T*D/σ⌉₊
    0 < N ∧ Real.log (Real.sqrt (1+selectorPrecision σ ℓ D)) ≤ T/(N:ℝ) := by
  intro N
  let x := T*D/σ
  have hx : 1 ≤ x := (le_div_iff₀ hσ).2 (by simpa only [one_mul] using hStart)
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hNx : x ≤ (N:ℝ) := Nat.le_ceil _
  have hN' : 0 < (N:ℝ) := zero_lt_one.trans_le (hx.trans hNx)
  have hN : 0 < N := Nat.cast_pos.mp hN'
  have hUp : (N:ℝ) ≤ 2*x := by
    have h := (Nat.ceil_lt_add_one hx0).le
    change (N:ℝ) ≤ x+1 at h
    linarith only [h,hx]
  have hh : σ/(2*D) ≤ T/(N:ℝ) := by
    calc
      _ = T/(2*x) := by
        dsimp only [x]
        field_simp [hD.ne',hT.ne']
      _ ≤ _ := div_le_div_of_nonneg_left hT.le hN' hUp
  refine ⟨hN,?_⟩
  let p := selectorPrecision σ ℓ D
  have hℓ0 : 0 < ℓ := zero_lt_one.trans_le hℓ
  have hp : 0 ≤ p := by unfold p selectorPrecision; positivity
  have hp1 : 0 < 1+p := by positivity
  have hlog := Real.log_le_sub_one_of_pos hp1
  change Real.log (Real.sqrt (1+p)) ≤ _
  rw [Real.log_sqrt hp1.le]
  calc
    _ ≤ p/2 := by linarith only [hlog]
    _ = σ/(2*(ℓ*D)) := by unfold p selectorPrecision; ring
    _ ≤ σ/(2*D) := div_le_div_of_nonneg_left hσ.le (by positivity)
      (by nlinarith only [mul_le_mul_of_nonneg_right hℓ hD.le])
    _ ≤ _ := hh

theorem Parameters.native_selector_clock_margin (p : Parameters) (d : ℕ)
    (hT : (p.config d).a < (p.config d).b)
    (hσ : 0 < (p.config d).sigma) (hD : 0 < (p.config d).D) (hℓ : 1 ≤ p.ell d)
    (hStart : (p.config d).sigma ≤ ((p.config d).b-(p.config d).a)*(p.config d).D) :
    0 < p.gridCount d ∧
      Real.log (Real.sqrt (1+(p.config d).precision)) ≤ (p.config d).hf (p.gridCount d) :=
  selector_precision_clock_le_grid (sub_pos.mpr hT) hσ hD hℓ hStart

/-- The probability proof on the actual normalized history uses no global
oracle quality premise at variances below δ. -/
theorem posteriorScoreError_le_of_heatScoreRisk {d : ℕ} {prior : Measure (V[d])}
    [IsProbabilityMeasure prior] {δ εsc t : ℝ} {score : ℝ → V[d] → V[d]}
    (hδ : 0 < δ) (hT : t ≤ heatClock δ) (h : HeatScoreRisk prior δ score εsc) :
    (∫⁻ z,posteriorScoreError prior (Oracle.normalizedField score) (t,z) ∂Channel.outputLaw prior t)
      ≤ ENNReal.ofReal (εsc^2) := by
  have hv : δ ≤ Oracle.noiseVariance t := by
    rw [← noiseVariance_heatClock hδ]
    exact Real.exp_le_exp.mpr (by unfold heatClock at hT ⊢; linarith only [hT])
  exact (Oracle.normalized_score_error_lintegral prior score t).le.trans (h.at_time hv)

end SqrtDiffusion.Algorithm.Digestion
