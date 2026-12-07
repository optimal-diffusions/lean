import SqrtDiffusion.Algorithm.Execution.FineTrajectoryRegime
import SqrtDiffusion.Parameters.ReservationLogBounds

/-! # A compatible constants-only choice for the direct fine residual (T4 / F4)

Pattern of `DirectCoarseResidualCalibration`.  The moment constants `(cm, Cm)` of the starting-point bound
`eq:local-moments` (`LocalMoments prior s z cm Cm d₁`) are analysis constants fixed first; `C₀` and `C_{𝔏₂}` are fixed
before `C_{𝔏₁}`, which is raised last.  The calibration is a purely numerical certificate: its fields involve no
problem data, no execution and no residual conclusion.

The four conditions are (with `A, D` the T3 constants of `(cm, Cm)`):

1. `(C₀+1)³ ≤ S₀ C_{𝔏₁}` (`S₀ = fineSmallnessBase`): with `J ≤ (C₀+1) 𝔏₁`, `h_f d₁ = 𝔏₂⁻⁵` and `C_{𝔏₂} ≥ 1`, this gives
   the first five conditions of the cube condition `J³ h d₁ ≤ fineSmallness`;
2. `15 D (C₀+1)⁴ ≤ 4 C_{𝔏₁}`: the sixth condition (the Lebesgue constant `Λ = 6 + 2 log N ≤ 3J`);
3. `6 A (C₀+1) ≤ C_{𝔏₁}`: the derivative bound `Λ · 2 A h d₁^{3/2} ≤ 𝔏₁² h_f d₂^{3/2}`;
4. `logConst + (3/2) log C_{𝔏₁} ≤ log(26/25) C₀ C_{𝔏₁}`: the logarithmic budget of the residual
   `202 (1+2N) A h d₁^{3/2} (25/26)^N ≤ ε_h/4`.
-/
noncomputable section
namespace SqrtDiffusion.Parameters
open Algorithm.Execution Predictor Posterior

/-- The geometric rate `log ρ_*`, `ρ_* = 26/25`, of the interpolation term. -/
def directFineResidualRate : ℝ := Real.log (26 / 25)

/-- The numerical prefactor `808 (1 + A)`, `A = fineLocalMeanTimeConstant cm Cm` (absorbs `4·202 A`). -/
def directFineResidualPrefactor (cm Cm : ℝ) : ℝ := 808 * (1 + fineLocalMeanTimeConstant cm Cm)

def directFineResidualLogCoefficient : ℝ := 3 / 2

def directFineResidualLogConstant (c : Constants) (cm Cm : ℝ) : ℝ :=
  Real.log (directFineResidualPrefactor cm Cm) + 3 * Real.log 2 / 2 + Real.log (c.C0 + 1) +
    directFineResidualRate + 2

/-- The first five conditions of `fineSmallness`, the part independent of `N`. -/
def fineSmallnessBase (cm Cm : ℝ) : ℝ :=
  min (4 * fineLocalRadius cm Cm)
    (min (1 / (864 * fineLocalMeanSpaceConstant cm Cm))
      (min 1 (min (fineLocalRadius cm Cm / (216 * fineLocalMeanTimeConstant cm Cm))
        (Real.sqrt (3 * Cm / cm) / (432 * fineLocalMeanTimeConstant cm Cm)))))

theorem directFineResidualRate_pos : 0 < directFineResidualRate :=
  Real.log_pos (by norm_num)

theorem directFineResidualPrefactor_one_le {cm Cm : ℝ} (hc : 0 < cm) (hC : 1 ≤ Cm) :
    1 ≤ directFineResidualPrefactor cm Cm := by
  have := fineLocalMeanTimeConstant_pos hc hC
  unfold directFineResidualPrefactor
  linarith

theorem directFineResidualLogConstant_nonneg (c : Constants) {cm Cm : ℝ} (hc : 0 < cm) (hC : 1 ≤ Cm) :
    0 ≤ directFineResidualLogConstant c cm Cm := by
  have h1 := Real.log_nonneg (directFineResidualPrefactor_one_le hc hC)
  have h2 := Real.log_nonneg (show 1 ≤ c.C0 + 1 by linarith [c.one_le_C0])
  have h3 := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)
  have h4 := directFineResidualRate_pos
  unfold directFineResidualLogConstant
  positivity

theorem fineSmallnessBase_pos {cm Cm : ℝ} (hc : 0 < cm) (hC : 1 ≤ Cm) : 0 < fineSmallnessBase cm Cm := by
  have hA := fineLocalMeanTimeConstant_pos hc hC
  have hB : 0 < fineLocalMeanSpaceConstant cm Cm := by
    unfold fineLocalMeanSpaceConstant
    have : 0 < Cm := by linarith
    positivity
  have hr := fineLocalRadius_pos hc hC
  have hs : 0 < Real.sqrt (3 * Cm / cm) := Real.sqrt_pos.2 (by
    have : 0 < Cm := by linarith
    positivity)
  unfold fineSmallnessBase
  refine lt_min (by linarith) (lt_min (by positivity) (lt_min one_pos (lt_min (by positivity) (by positivity))))

theorem fineSmallness_ge {cm Cm x : ℝ} {N : ℕ} (h1 : x ≤ fineSmallnessBase cm Cm)
    (h2 : x ≤ 4 / (5 * lebesgueLog N * fineLocalCovConstant cm Cm)) : x ≤ fineSmallness cm Cm N := by
  unfold fineSmallnessBase at h1
  unfold fineSmallness
  simp only [le_min_iff] at h1 ⊢
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2⟩

/-- A sufficient explicit lower bound on `C_{𝔏₁}`, compatible with all previous choices. -/
def DirectFineResidualCalibration (c : Constants) (cm Cm : ℝ) : Prop :=
  (c.C0 + 1) ^ 3 ≤ fineSmallnessBase cm Cm * c.CL1 ∧
  15 * fineLocalCovConstant cm Cm * (c.C0 + 1) ^ 4 ≤ 4 * c.CL1 ∧
  6 * fineLocalMeanTimeConstant cm Cm * (c.C0 + 1) ≤ c.CL1 ∧
  directFineResidualLogConstant c cm Cm + directFineResidualLogCoefficient * Real.log c.CL1 ≤
    directFineResidualRate * c.C0 * c.CL1

private theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at hh
  linarith

private theorem log_budget_of_lower_bounds {A B theta x : ℝ}
    (hB : 0 ≤ B) (htheta : 0 < theta) (hx : 1 ≤ x)
    (ha : 2 * A / theta ≤ x) (hb : (4 * B / theta) ^ 2 ≤ x) :
    A + B * Real.log x ≤ theta * x := by
  have hx0 : 0 < x := by linarith
  have hroot : 4 * B / theta ≤ Real.sqrt x := by
    have hq : 0 ≤ 4 * B / theta := by positivity
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
  have hA' : A ≤ theta * x / 2 := by
    have ha' := (div_le_iff₀ htheta).mp ha
    nlinarith
  have hB' : B ≤ theta * Real.sqrt x / 4 := by
    have hb' := (div_le_iff₀ htheta).mp hroot
    nlinarith
  have hBlog : B * Real.log x ≤ theta * x / 2 := by
    calc _ ≤ B * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left (log_le_two_sqrt hx0) hB
         _ = 2 * Real.sqrt x * B := by ring
         _ ≤ 2 * Real.sqrt x * (theta * Real.sqrt x / 4) :=
            mul_le_mul_of_nonneg_left hB' (by positivity)
         _ = theta * (Real.sqrt x) ^ 2 / 2 := by ring
         _ = theta * x / 2 := by rw [Real.sq_sqrt hx0.le]
  linarith

/-- All fixed scalar fields precede the final `C_{𝔏₁}` maximum; no data is inspected. -/
def calibrateDirectFineResidual (c : Constants) (cm Cm : ℝ) : Constants :=
  let theta := directFineResidualRate * c.C0
  let value := max c.CL1 (max 1 (max ((c.C0 + 1) ^ 3 / fineSmallnessBase cm Cm)
    (max (15 * fineLocalCovConstant cm Cm * (c.C0 + 1) ^ 4 / 4)
      (max (6 * fineLocalMeanTimeConstant cm Cm * (c.C0 + 1))
        (max (2 * directFineResidualLogConstant c cm Cm / theta)
          ((4 * directFineResidualLogCoefficient / theta) ^ 2))))))
  {c with CL1 := value
          one_le_CL1 := c.one_le_CL1.trans (le_max_left _ _)}

theorem calibrateDirectFineResidual_calibrated (c : Constants) {cm Cm : ℝ} (hc : 0 < cm) (hC : 1 ≤ Cm) :
    DirectFineResidualCalibration (calibrateDirectFineResidual c cm Cm) cm Cm := by
  let theta := directFineResidualRate * c.C0
  let value := max c.CL1 (max 1 (max ((c.C0 + 1) ^ 3 / fineSmallnessBase cm Cm)
    (max (15 * fineLocalCovConstant cm Cm * (c.C0 + 1) ^ 4 / 4)
      (max (6 * fineLocalMeanTimeConstant cm Cm * (c.C0 + 1))
        (max (2 * directFineResidualLogConstant c cm Cm / theta)
          ((4 * directFineResidualLogCoefficient / theta) ^ 2))))))
  have hbase := fineSmallnessBase_pos hc hC
  have htheta : 0 < theta := mul_pos directFineResidualRate_pos (by linarith [c.one_le_C0])
  have hx : 1 ≤ value := (le_max_left _ _).trans (le_max_right _ _)
  have h1 : (c.C0 + 1) ^ 3 / fineSmallnessBase cm Cm ≤ value :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2 : 15 * fineLocalCovConstant cm Cm * (c.C0 + 1) ^ 4 / 4 ≤ value :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have h3 : 6 * fineLocalMeanTimeConstant cm Cm * (c.C0 + 1) ≤ value :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have h4 : 2 * directFineResidualLogConstant c cm Cm / theta ≤ value :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have h5 : (4 * directFineResidualLogCoefficient / theta) ^ 2 ≤ value :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  refine ⟨?_, ?_, h3, ?_⟩
  · have := (div_le_iff₀ hbase).mp h1
    show (c.C0 + 1) ^ 3 ≤ fineSmallnessBase cm Cm * value
    linarith
  · show 15 * fineLocalCovConstant cm Cm * (c.C0 + 1) ^ 4 ≤ 4 * value
    linarith
  · show directFineResidualLogConstant c cm Cm + directFineResidualLogCoefficient * Real.log value ≤
      directFineResidualRate * c.C0 * value
    exact log_budget_of_lower_bounds (by unfold directFineResidualLogCoefficient; norm_num) htheta hx h4 h5

/-- The final numerical choice raises `C_{𝔏₁}` and preserves the already fixed fields. -/
theorem calibrateDirectFineResidual_preserves (c : Constants) (cm Cm : ℝ) :
    (calibrateDirectFineResidual c cm Cm).C0 = c.C0 ∧
    (calibrateDirectFineResidual c cm Cm).CL2 = c.CL2 ∧
    c.CL1 ≤ (calibrateDirectFineResidual c cm Cm).CL1 :=
  ⟨rfl, rfl, le_max_left _ _⟩

end SqrtDiffusion.Parameters
