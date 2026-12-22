import DiffusionLower.CurrentManuscript.PreprocessingSmallVariance

/-! The actual routed labeled oracle has the current all-positive-time score promise. -/

noncomputable section
open MeasureTheory ProbabilityTheory InnerProductSpace Set
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 2200000
variable {I : Type*} [Fintype I] [Nonempty I] {r m M : ℕ}

theorem current_labeled_all_variance_score_bound (hm : 0<m) (hM : 1≤M)
    (books : I → Dense.Revised.Book m M) (c : I → Euc r)
    {T β K E a R C : ℝ}
    (hβ0 : 0≤β) (hβ1 : β≤1/2) (hK : 0<K) (hE : 0<E)
    (hT : 1≤T) (ha : 32≤a) (hR : 0≤R) (hC0 : 0≤C)
    (hC : ∀ i, ‖c i‖≤C) (hDiameter : ∀ i j, ‖c i-c j‖≤R)
    (hSep : ∀ j i, i≠j → a≤‖c i-c j‖^2)
    (hSmall : (Fintype.card I:ℝ)*Real.exp (-a/(4*T))≤1/4)
    (ψ ζ : ℝ → ℝ) (hψm : Measurable ψ) (hζm : Measurable ζ)
    (hψ0 : ∀ w≤1/2, ψ w=0) (hψ1 : ∀ w≥3/4, ψ w=1) (hψ : ∀ w, ψ w∈Icc (0:ℝ) 1)
    (hζ : ∀ t, ζ t∈Icc (0:ℝ) 1) (hζ1 : ∀ t≤2*T, ζ t=1) (hζ0 : ∀ t≥4*T, ζ t=0)
    {H : ℝ≥0∞} (hH : H≠∞) (hKeep : ∀ i, denseBookHighEnergy T β (books i)≤H)
    (hLocalBudget : ∀ i t, 0<t → ENNReal.ofReal t*(∫⁻ x, ENNReal.ofReal
      (‖Dense.Revised.oracle (books i) β K E t x-exactScore (Dense.Revised.prior (books i) β) t x‖^2)
      ∂smoothed (Dense.Revised.prior (books i) β) t) ≤ ENNReal.ofReal (17*E))
    {t : ℝ} (ht : 0<t) :
    ENNReal.ofReal t *
      (∫⁻ y, ENNReal.ofReal (‖actualLabeledDenseField books c T β K E ψ ζ t y-
          exactScore (ambientLabeledDensePrior c books β) t y‖^2)
        ∂smoothed (ambientLabeledDensePrior c books β) t) ≤
      max (9*labeledEarlyUniformError m (Fintype.card I) a R T E)
        (2*(ENNReal.ofReal (R^2/(2*T))*H+2*H)) := by
  have hT0 : 0<T := by linarith
  have ha0 : 0<a := by linarith
  have hEarly9 : labeledEarlyUniformError m (Fintype.card I) a R T (17*E/2) ≤
      9*labeledEarlyUniformError m (Fintype.card I) a R T E := by
    unfold labeledEarlyUniformError
    rw [show 2*(17*E/2)=17*E by ring]
    conv_rhs => rw [mul_add,mul_add]
    apply add_le_add (add_le_add _ _) _
    · exact le_mul_of_one_le_left bot_le (by norm_num : (1:ℝ≥0∞)≤9)
    · rw [show (9:ℝ≥0∞)=ENNReal.ofReal 9 by norm_num,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤9)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · exact le_mul_of_one_le_left bot_le (by norm_num : (1:ℝ≥0∞)≤9)
  by_cases ht1 : 1≤t
  · have hh := actual_labeled_all_variance_score_bound hm hM books c hβ0 hβ1 hK hE hT0 ha0 hR hC0
      hC hDiameter hSep hSmall ψ ζ hψm hζm hψ0 hψ1 hψ hζ hζ1 hζ0 hH hKeep ht1
    apply hh.trans
    apply max_le_max _ le_rfl
    exact le_mul_of_one_le_left bot_le (by norm_num : (1:ℝ≥0∞)≤9)
  · have hζt : ζ t=1 := hζ1 t (by linarith)
    have hh := current_labeled_low_joint_score_bound hm hM books c hβ0 hβ1 ht hT0 ha0 hR
      (fun i => hLocalBudget i t ht) ψ ζ hψ0 hψ1 hψ hζt hψm hζm hSmall hDiameter hSep
    exact (hh.trans ((current_labeled_small_variance_uniform m (Fintype.card I) ha hT ht
      (le_of_not_ge ht1)).trans hEarly9)).trans (le_max_left _ _)

end DiffusionLower.CurrentManuscript
