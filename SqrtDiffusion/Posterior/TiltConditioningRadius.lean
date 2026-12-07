import SqrtDiffusion.Posterior.TiltConditioningRecentering

/-! Scalar radius/precision ledgers, including the logarithmic cost of division by sqrt(a). -/
noncomputable section
namespace SqrtDiffusion.Posterior

/-- The enlarged fine-precision conditioning radius squared. -/
def conditioningFineRadiusSq (C D p a : ℝ) : ℝ := C * (D + p + Real.log (1 / a))

/-- The fixed coarse-precision conditioning radius squared. -/
def conditioningCoarseRadiusSq (C D p : ℝ) : ℝ := C * (D + p)

theorem log_inverse_precision_nonneg {a : ℝ} (ha : 0 < a) (haone : a ≤ 1) :
    0 ≤ Real.log (1 / a) := by
  apply Real.log_nonneg
  exact (le_div_iff₀ ha).2 (by simpa using haone)

/-- Elementary universal control, without a lower precision bound. -/
theorem sqrt_mul_log_inverse_precision_le_two {a : ℝ} (ha : 0 < a) :
    Real.sqrt a * Real.log (1 / a) ≤ 2 := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr hs)
  have heq : Real.log (1 / a) = 2 * Real.log (1 / Real.sqrt a) := by
    rw [Real.log_div (by norm_num) ha.ne', Real.log_div (by norm_num) hs.ne',
      Real.log_one, Real.log_sqrt ha.le]
    ring
  rw [heq]
  have h := mul_le_mul_of_nonneg_left hlog hs.le
  have he : Real.sqrt a * (1 / Real.sqrt a - 1) = 1 - Real.sqrt a := by
    field_simp
  rw [he] at h
  nlinarith

/-- The actual fine precision condition controls all three terms of the enlarged radius. -/
theorem conditioningFineRadiusSq_precision_le {C D p a ε : ℝ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hp : 2 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hprec : a * p ^ 2 * D ≤ ε) :
    a * p * conditioningFineRadiusSq C D p a ≤ C * (3 * ε / 2 + 2 * Real.sqrt ε) := by
  have hp₀ : 0 ≤ p := by linarith
  have hD₀ : 0 ≤ D := by linarith
  have hapD : 0 ≤ a * p * D := by positivity
  have hap2 : 0 ≤ a * p ^ 2 := by positivity
  have hε : 0 ≤ ε := le_trans (by positivity) hprec
  have hfirst : a * p * D ≤ ε / 2 := by
    have hmul := mul_nonneg hapD (show 0 ≤ p - 2 by linarith)
    nlinarith
  have hsecond : a * p ^ 2 ≤ ε := by
    have hmul := mul_nonneg hap2 (show 0 ≤ D - 1 by linarith)
    nlinarith
  have hs : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have he : 0 ≤ Real.sqrt ε := Real.sqrt_nonneg ε
  have hps : Real.sqrt a * p ≤ Real.sqrt ε := by
    apply (sq_le_sq₀ (mul_nonneg hs hp₀) he).mp
    nlinarith [Real.sq_sqrt ha.le, Real.sq_sqrt hε]
  have hlog₀ := log_inverse_precision_nonneg ha haone
  have hlog := sqrt_mul_log_inverse_precision_le_two ha
  have hprod := mul_le_mul hps hlog (mul_nonneg hs hlog₀) he
  have heq : a * p * Real.log (1 / a) =
      (Real.sqrt a * p) * (Real.sqrt a * Real.log (1 / a)) := by
    nlinarith [Real.sq_sqrt ha.le]
  have hthird : a * p * Real.log (1 / a) ≤ 2 * Real.sqrt ε := by
    rw [heq]
    nlinarith
  unfold conditioningFineRadiusSq
  have hsum : a * p * (D + p + Real.log (1 / a)) ≤ 3 * ε / 2 + 2 * Real.sqrt ε := by
    nlinarith
  have h := mul_le_mul_of_nonneg_left hsum hC
  nlinarith

theorem conditioningFineRadiusSq_nonneg {C D p a : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1) :
    0 ≤ conditioningFineRadiusSq C D p a := by
  have hl := log_inverse_precision_nonneg ha haone
  unfold conditioningFineRadiusSq
  positivity

/-- A numerical epsilon choice discharges the bounded theorem's actual radius precision. -/
theorem conditioningFineRadiusSq_precision_le_threshold {C D p a ε η : ℝ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hp : 2 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hprec : a * p ^ 2 * D ≤ ε)
    (hε : C * (3 * ε / 2 + 2 * Real.sqrt ε) ≤ η) :
    a * p * conditioningFineRadiusSq C D p a ≤ η :=
  (conditioningFineRadiusSq_precision_le hC hD hp ha haone hprec).trans hε

theorem conditioningFineRadiusSq_pos {C D p a : ℝ}
    (hC : 0 < C) (hD : 1 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1) :
    0 < conditioningFineRadiusSq C D p a := by
  have hl := log_inverse_precision_nonneg ha haone
  unfold conditioningFineRadiusSq
  positivity

theorem conditioningCoarseRadiusSq_pos {C D p : ℝ}
    (hC : 0 < C) (hD : 1 ≤ D) (hp : 0 ≤ p) :
    0 < conditioningCoarseRadiusSq C D p := by unfold conditioningCoarseRadiusSq; positivity

/-- The division cost is an exact exponential logarithmic term. -/
theorem exponential_tail_div_sqrt_eq {a : ℝ} (ha : 0 < a) (A B : ℝ) :
    Real.exp (A - B) / Real.sqrt a = Real.exp (A - B + Real.log (1 / a) / 2) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  rw [← Real.exp_log hs, ← Real.exp_sub, Real.log_sqrt ha.le, Real.log_div (by norm_num) ha.ne', Real.log_one]
  congr 1
  ring

/-- Genuine exponential absorption including the cost of division by sqrt(a). -/
theorem exponential_tail_div_sqrt_le {a A B rate p : ℝ} (ha : 0 < a)
    (hbudget : A + rate * p + Real.log (1 / a) / 2 ≤ B) :
    Real.exp (A - B) / Real.sqrt a ≤ Real.exp (-rate * p) := by
  rw [exponential_tail_div_sqrt_eq ha]
  exact Real.exp_monotone (by linarith)

/-- Fixed constant choices turn the enlarged radius into the full tail budget. -/
theorem conditioningFineRadiusSq_tail_budget {c C C₀ rate D p a : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hDcoef : C₀ ≤ c * C / 2) (hpcoef : rate ≤ c * C / 2)
    (hlogcoef : 1 / 2 ≤ c * C / 2) :
    C₀ * D + rate * p + Real.log (1 / a) / 2 ≤ c * conditioningFineRadiusSq C D p a / 2 := by
  have hl := log_inverse_precision_nonneg ha haone
  have hd := mul_le_mul_of_nonneg_right hDcoef hD
  have hp' := mul_le_mul_of_nonneg_right hpcoef hp
  have hl' := mul_le_mul_of_nonneg_right hlogcoef hl
  unfold conditioningFineRadiusSq
  nlinarith

/-- With its actual logarithmic radius, the fine tail remains exponentially small after division. -/
theorem conditioningFineRadiusSq_tail_div_sqrt_le {c C C₀ rate D p a : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hDcoef : C₀ ≤ c * C / 2) (hpcoef : rate ≤ c * C / 2)
    (hlogcoef : 1 / 2 ≤ c * C / 2) :
    Real.exp (C₀ * D - c * conditioningFineRadiusSq C D p a / 2) / Real.sqrt a ≤
      Real.exp (-rate * p) :=
  exponential_tail_div_sqrt_le ha
    (conditioningFineRadiusSq_tail_budget hD hp ha haone hDcoef hpcoef hlogcoef)

/-- A coarse lower precision bound supplies the omitted logarithmic budget explicitly. -/
theorem conditioningCoarseRadiusSq_tail_budget {c C C₀ rate B D p a : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (_ha : 0 < a)
    (hcoarse : Real.log (1 / a) ≤ B * p)
    (hDcoef : C₀ ≤ c * C / 2) (hpcoef : rate + B / 2 ≤ c * C / 2) :
    C₀ * D + rate * p + Real.log (1 / a) / 2 ≤ c * conditioningCoarseRadiusSq C D p / 2 := by
  have hd := mul_le_mul_of_nonneg_right hDcoef hD
  have hp' := mul_le_mul_of_nonneg_right hpcoef hp
  unfold conditioningCoarseRadiusSq
  nlinarith

/-- One data-independent coefficient choice controls all terms of the fine radius. -/
theorem conditioningFineRadiusSq_tail_div_sqrt_le_of_max {c C C₀ rate D p a : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (ha : 0 < a) (haone : a ≤ 1)
    (hcoeff : max C₀ (max rate (1 / 2)) ≤ c * C / 2) :
    Real.exp (C₀ * D - c * conditioningFineRadiusSq C D p a / 2) / Real.sqrt a ≤
      Real.exp (-rate * p) :=
  conditioningFineRadiusSq_tail_div_sqrt_le hD hp ha haone
    ((le_max_left _ _).trans hcoeff)
    ((le_max_left _ _).trans ((le_max_right _ _).trans hcoeff))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hcoeff))

/-- The coarse precision floor yields exactly the required logarithmic budget. -/
theorem log_inverse_precision_le_of_exp_lower {a B p : ℝ}
    (hlower : Real.exp (-B * p) ≤ a) : Real.log (1 / a) ≤ B * p := by
  have ha : 0 < a := (Real.exp_pos _).trans_le hlower
  have hl := Real.log_le_log (Real.exp_pos _) hlower
  rw [Real.log_exp] at hl
  rw [Real.log_div (by norm_num) ha.ne', Real.log_one]
  linarith

/-- Fixed-radius coarse absorption uses a proved precision floor, never arbitrary positive precision. -/
theorem conditioningCoarseRadiusSq_tail_div_sqrt_le {c C C₀ rate B D p a : ℝ}
    (hD : 0 ≤ D) (hp : 0 ≤ p) (hlower : Real.exp (-B * p) ≤ a)
    (hDcoef : C₀ ≤ c * C / 2) (hpcoef : rate + B / 2 ≤ c * C / 2) :
    Real.exp (C₀ * D - c * conditioningCoarseRadiusSq C D p / 2) / Real.sqrt a ≤
      Real.exp (-rate * p) := by
  have ha : 0 < a := (Real.exp_pos _).trans_le hlower
  exact exponential_tail_div_sqrt_le ha (conditioningCoarseRadiusSq_tail_budget
    hD hp ha (log_inverse_precision_le_of_exp_lower hlower) hDcoef hpcoef)

end SqrtDiffusion.Posterior
