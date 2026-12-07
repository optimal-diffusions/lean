import SqrtDiffusion.Algorithm.DigestionCalibration
import SqrtDiffusion.Algorithm.NovemberGridGaussianInitialization

/-! The actual initializer is the exact manuscript horizon T₀=4d/ϵ². -/

noncomputable section
open MeasureTheory ProbabilityTheory
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion
local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)

theorem Parameters.start_clock_eq_half_accuracy (p : Parameters) (d : ℕ)
    (hε : 0 < p.epsilon) :
    (p.config d).a = -(1/2:ℝ)*Real.log ((d:ℝ)/(p.epsilon/2)^2) := by
  change -Real.log (4*(d:ℝ)/p.epsilon^2)/2 =
    -(1/2:ℝ)*Real.log ((d:ℝ)/(p.epsilon/2)^2)
  have hh : 4*(d:ℝ)/p.epsilon^2 = (d:ℝ)/(p.epsilon/2)^2 := by
    field_simp [hε.ne']
    ring
  rw [hh]
  ring

theorem Parameters.native_horizon_pos (p : Parameters) {d : ℕ} (hd : 1 ≤ d)
    (hε : 0 < p.epsilon) (hε1 : p.epsilon < 1) (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1) :
    (p.config d).a < (p.config d).b := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hhalf : 0 < p.epsilon/2 := by positivity
  have hhalf1 : p.epsilon/2 < 1 := by linarith
  have H := paper_initialClock_lt_terminalClock hD hδ hδ1 hhalf hhalf1
  rw [p.start_clock_eq_half_accuracy d hε]
  change -(1/2:ℝ)*Real.log ((d:ℝ)/(p.epsilon/2)^2) < -Real.log p.delta/2
  linarith only [H]

private theorem initialHellinger_congr {X : Type*} [MeasurableSpace X]
    (P Q R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (h : P = Q) : squaredHellinger P R = squaredHellinger Q R := by
  subst Q
  rfl

theorem Parameters.native_initializer_square_bound (p : Parameters) {d N : ℕ}
    (hd : 0 < d) (hN : 0 < N) (hε : 0 < p.epsilon) (hη : 0 ≤ p.eta)
    (hab : (p.config d).a ≤ (p.config d).b)
    (prior : Measure (V[d])) [IsProbabilityMeasure prior]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal (d:ℝ)) :
    4*squaredHellinger (initialMarginal (analyticPanelGridLaw prior (Nat.cast_nonneg d) hm hη hab N))
      (stdGaussian V[d]) ≤ p.epsilon^2/4 := by
  let a := (p.config d).a
  let b := (p.config d).b
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have he : 0 < p.epsilon/2 := by positivity
  have ha : -(1/2:ℝ)*Real.log ((d:ℝ)/(p.epsilon/2)^2) ≤ b :=
    p.start_clock_eq_half_accuracy d hε ▸ hab
  have H := four_mul_squaredHellinger_analyticPanelGrid_paper_initial_le prior hD he
    hm hη ha hN
  have hc : (p.epsilon/2)^2 = p.epsilon^2/4 := by ring
  have hh : initialMarginal (analyticPanelGridLaw prior (Nat.cast_nonneg d) hm hη hab N) =
      initialMarginal (analyticPanelGridLaw prior hD.le hm hη ha N) := by
    rw [analyticPanelGrid_initialMarginal prior (Nat.cast_nonneg d) hm hη hab hN,
      analyticPanelGrid_initialMarginal prior hD.le hm hη ha hN,p.start_clock_eq_half_accuracy d hε]
  rw [initialHellinger_congr _ _ _ hh]
  exact H.trans_eq hc

end SqrtDiffusion.Algorithm.Digestion
