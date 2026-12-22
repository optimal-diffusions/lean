import DiffusionLower.CurrentManuscript.WrappedUniformWindow
import DiffusionLower.CurrentManuscript.PreprocessingPointwiseFloor

/-! The complete current-logarithm pointwise preprocessing lower rate, with an absolute floor. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 600000

theorem current_pointwise_original_unit_rate :
    ∃ d₀ : ℕ, ∃ cpre c C : ℝ, 1≤d₀ ∧ 0<cpre ∧ 0<c ∧ 1≤C ∧
      ∀ {d N : ℕ}, d₀≤d → (N:ℝ)≤exp (cpre*d) →
      ∀ {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
      (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
      (off : Measure Ω) [IsProbabilityMeasure off] (fresh : Measure Λ) [IsProbabilityMeasure fresh]
      {esc risk : ℝ} {q : ℝ≥0∞}, 0<esc → esc≤1 → risk≤49/100 →
      CurrentPointwiseGuarantees d N esc C A F .clean off fresh risk q →
      ENNReal.ofReal (c*max 1 (sqrt ((d:ℝ)/currentScoreLog esc)))≤q := by
  obtain ⟨dw,C,cw,cpw,c₃,hC,hcw,hcpw,hc₃,hWindow⟩ := current_wrapped_uniform_window
  obtain ⟨cpf,hcpf,df,hFloor⟩ := current_pointwise_exact_floor
  let c := min (1/8) (min cw (sqrt c₃/8))
  have hc : 0<c := lt_min (by norm_num) (lt_min hcw (by positivity))
  refine ⟨max 1 (max dw df),min cpw cpf,c,C,le_max_left _ _,lt_min hcpw hcpf,hc,hC,?_⟩
  intro d N hd hN Ω Λ S _ _ _ A F off _ fresh _ esc risk q he he1 hrisk HG
  have hdw : dw≤d := (le_max_left _ _).trans ((le_max_right 1 _).trans hd)
  have hdf : df≤d := (le_max_right _ _).trans ((le_max_right 1 _).trans hd)
  have hNw : (N:ℝ)≤exp (cpw*d) := hN.trans (exp_le_exp.2
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg d)))
  have hNf : (N:ℝ)≤exp (cpf*d) := hN.trans (exp_le_exp.2
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg d)))
  have hBase := hFloor hdf hNf A F off fresh he.le hC hrisk HG
  have hOne : ENNReal.ofReal c≤q :=
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans hBase
  have hL : 0<currentScoreLog esc := by
    dsimp [currentScoreLog]
    linarith [log_nonpos he.le he1]
  have hRoot : ENNReal.ofReal (c*sqrt ((d:ℝ)/currentScoreLog esc))≤q := by
    by_cases hBranch : currentScoreLog esc≤c₃*d
    · apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((min_le_right (1/8) _).trans (min_le_left _ _)) (sqrt_nonneg _))).trans
      exact hWindow d N hdw A F off fresh esc risk he he1 hrisk q hNw hBranch HG
    · have hDR : (d:ℝ)/currentScoreLog esc≤1/c₃ := by
        apply (div_le_div_iff₀ hL hc₃).2
        linarith [not_le.mp hBranch]
      have hR : sqrt c₃*sqrt ((d:ℝ)/currentScoreLog esc)≤1 := by
        rw [← sqrt_mul hc₃.le,← sqrt_one]
        apply sqrt_le_sqrt
        have hh := mul_le_mul_of_nonneg_left hDR hc₃.le
        simpa only [mul_one_div_cancel hc₃.ne'] using hh
      have hSmall : c*sqrt ((d:ℝ)/currentScoreLog esc)≤1/8 := by
        have hcc : c≤sqrt c₃/8 := (min_le_right (1/8) _).trans (min_le_right _ _)
        have hh := mul_le_mul_of_nonneg_right hcc (sqrt_nonneg ((d:ℝ)/currentScoreLog esc))
        nlinarith
      exact (ENNReal.ofReal_le_ofReal hSmall).trans hBase
  rw [mul_max_of_nonneg _ _ hc.le,ENNReal.ofReal_max]
  simpa only [mul_one] using max_le hOne hRoot

end DiffusionLower.CurrentManuscript
