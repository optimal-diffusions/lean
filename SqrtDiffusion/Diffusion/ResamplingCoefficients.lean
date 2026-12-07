import SqrtDiffusion.Diffusion.PosteriorResampling
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Literal posterior-resampling coefficients and their small-step bounds -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set Filter
open scoped Topology

def resamplingRho (eta delta : ℝ) : ℝ := Real.exp (-eta*delta)
def resamplingCoefficient (eta delta : ℝ) : ℝ := Real.exp delta-resamplingRho eta delta
def resamplingNoiseCoefficient (eta delta : ℝ) : ℝ := Real.sqrt ((1-Real.exp (-2*eta*delta))/delta)

theorem resamplingRho_sq (eta delta : ℝ) :
    (resamplingRho eta delta)^2 = Real.exp (-2*eta*delta) := by
  rw [resamplingRho,pow_two,← Real.exp_add]
  congr 1
  ring

private theorem exp_remainder {theta : ℝ} (ht : theta ≠ 0) :
    ∃ r ∈ uIoo 0 theta, Real.exp theta-1-theta = Real.exp r*theta^2/2 := by
  obtain ⟨r,hr,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 1) (x₀ := 0) (x := theta) (Ne.symm ht) Real.contDiff_exp.contDiffOn
  have hd : iteratedDerivWithin 1 Real.exp (uIcc 0 theta) 0 = 1 := by
    rw [iteratedDerivWithin_one]
    exact (Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc (Ne.symm ht)) 0 (left_mem_uIcc)) |>.trans Real.exp_zero
  have hi : iteratedDeriv 2 Real.exp = Real.exp := by
    simpa using iteratedDeriv_exp_const_mul 2 (1:ℝ)
  refine ⟨r,hr,?_⟩
  simp [taylorWithinEval_succ,taylor_within_zero_eval,hd,hi] at he
  linarith

theorem resamplingRho_bounds {eta delta : ℝ} (heta : 0 ≤ eta) (hd : 0 ≤ delta) :
    0 ≤ 1-resamplingRho eta delta ∧ 1-resamplingRho eta delta ≤ eta*delta := by
  have he := Real.add_one_le_exp (-eta*delta)
  have hu : Real.exp (-eta*delta) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  dsimp [resamplingRho]
  constructor <;> linarith

theorem resamplingRho_remainder {eta delta : ℝ} (heta : 0 ≤ eta) (hd : 0 ≤ delta) :
    0 ≤ resamplingRho eta delta-1+eta*delta ∧
      resamplingRho eta delta-1+eta*delta ≤ (eta^2/2)*delta^2 := by
  have hlo := Real.add_one_le_exp (-eta*delta)
  constructor
  · dsimp [resamplingRho]; linarith
  · by_cases he : -eta*delta = 0
    · simp only [resamplingRho,he,Real.exp_zero]
      have hz : eta*delta = 0 := by linarith
      nlinarith [sq_nonneg eta,sq_nonneg delta]
    · obtain ⟨r,hr,heq⟩ := exp_remainder he
      have hr0 : r ≤ 0 := by
        rw [uIoo_of_ge (show -eta*delta ≤ 0 by nlinarith)] at hr
        exact hr.2.le
      have hb := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hr0) (sq_nonneg (-eta*delta))
      dsimp [resamplingRho]
      nlinarith

private theorem exp_positive_remainder {delta T : ℝ} (hd : 0 ≤ delta) (hT : delta ≤ T) :
    0 ≤ Real.exp delta-1-delta ∧ Real.exp delta-1-delta ≤ (Real.exp T/2)*delta^2 := by
  constructor
  · linarith [Real.add_one_le_exp delta]
  · by_cases hz : delta = 0
    · simp [hz]
    · obtain ⟨r,hr,he⟩ := exp_remainder hz
      rw [uIoo_of_le hd] at hr
      have hb := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hr.2.le.trans hT)) (sq_nonneg delta)
      nlinarith

theorem resamplingCoefficient_bounds {eta delta T : ℝ} (heta : 0 ≤ eta)
    (hd : 0 ≤ delta) (hT : delta ≤ T) :
    0 ≤ resamplingCoefficient eta delta ∧
      resamplingCoefficient eta delta ≤ delta*(Real.exp T+eta) := by
  have hr := resamplingRho_bounds heta hd
  have he : Real.exp delta-1 ≤ delta*Real.exp T := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-delta)) (Real.exp_pos delta).le
    have hp : Real.exp delta*Real.exp (-delta) = 1 := by rw [← Real.exp_add]; simp
    have hb := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hT) hd
    nlinarith
  unfold resamplingCoefficient
  constructor
  · have hl : 1 ≤ Real.exp delta := Real.one_le_exp_iff.mpr hd
    linarith
  · linarith

theorem resamplingCoefficient_remainder {eta delta T : ℝ} (heta : 0 ≤ eta)
    (hd : 0 ≤ delta) (hT : delta ≤ T) :
    |resamplingCoefficient eta delta-(1+eta)*delta| ≤ ((Real.exp T+eta^2)/2)*delta^2 := by
  have hp := exp_positive_remainder hd hT
  have hn := resamplingRho_remainder heta hd
  unfold resamplingCoefficient
  rw [abs_le]
  constructor <;> nlinarith

@[simp] theorem resamplingRho_zero_delta (eta : ℝ) : resamplingRho eta 0 = 1 := by simp [resamplingRho]
@[simp] theorem resamplingCoefficient_zero_delta (eta : ℝ) : resamplingCoefficient eta 0 = 0 := by simp [resamplingCoefficient]
@[simp] theorem resamplingNoiseCoefficient_zero_delta (eta : ℝ) : resamplingNoiseCoefficient eta 0 = 0 := by simp [resamplingNoiseCoefficient]
@[simp] theorem resamplingNoiseCoefficient_zero_eta (delta : ℝ) : resamplingNoiseCoefficient 0 delta = 0 := by simp [resamplingNoiseCoefficient]

theorem resamplingNoiseCoefficient_bounds {eta delta : ℝ} (_heta : 0 ≤ eta) (hd : 0 < delta) :
    0 ≤ resamplingNoiseCoefficient eta delta ∧ resamplingNoiseCoefficient eta delta ≤ Real.sqrt (2*eta) := by
  refine ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt ?_⟩
  apply (div_le_iff₀ hd).mpr
  linarith [Real.add_one_le_exp (-2*eta*delta)]

theorem resamplingNoiseCoefficient_scale {eta delta : ℝ} (heta : 0 ≤ eta) (hd : 0 < delta) :
    resamplingNoiseCoefficient eta delta*Real.sqrt delta = Real.sqrt (1-(resamplingRho eta delta)^2) := by
  have hv : 0 ≤ 1-Real.exp (-2*eta*delta) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  rw [resamplingNoiseCoefficient,Real.sqrt_div hv,div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.mpr hd)),resamplingRho_sq]

/-- The original positive-step noise coefficient has the correct zero-step limit. -/
theorem tendsto_resamplingNoiseCoefficient {eta : ℝ} (_heta : 0 ≤ eta) :
    Tendsto (resamplingNoiseCoefficient eta) (𝓝[>] 0) (𝓝 (Real.sqrt (2*eta))) := by
  have he : HasDerivAt (fun delta : ℝ => Real.exp (-2*eta*delta)) (-2*eta) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul (-2*eta)).exp
  have hg : HasDerivAt (fun delta : ℝ => 1-Real.exp (-2*eta*delta)) (2*eta) 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub he using 1; simp
  have ht : Tendsto (fun delta : ℝ => (1-Real.exp (-2*eta*delta))/delta)
      (𝓝[>] 0) (𝓝 (2*eta)) := by
    simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hg.tendsto_slope_zero_right
  exact (Real.continuous_sqrt.tendsto _).comp ht

end SqrtDiffusion.Diffusion
