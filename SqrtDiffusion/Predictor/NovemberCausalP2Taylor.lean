import SqrtDiffusion.Predictor.NovemberCausalExactFlowRegularity
import SqrtDiffusion.Predictor.NovemberCausalTaylorBudget

/-! The exact retained-flow Cauchy derivatives feed the literal dyadic
Taylor stencil. A within-derivative restriction handles the terminal cell
without assuming any differentiability of the constant physical extension
beyond the terminal time. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1100000 in
theorem causal_cell_fit_of_exactFlowP2
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D s H : ℝ} (hD : 0 ≤ D)
    (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (hH : 0 < H) (z : E) {γ τ A F : ℝ} (hγ : 0 < γ) (hτ : 0 < τ) (hA : 0 ≤ A)
    (p2 : ExactFlowP2 prior (s := s) hD hmom hH z γ τ A F)
    {m J r i : ℕ} (hm : 0 < m) (hr0 : 0 < r) (hr : 2*r^2 ≤ m)
    (hi : m ≤ i) (hiN : i < (J+1)*m)
    (hmarg : 8*(r:ℝ)^2 ≤ γ*(m:ℝ))
    (hSmooth : ContDiffOn ℝ ((r+2:ℕ):WithTop ℕ∞)
      (exactCenteredDisplacement prior (s := s) hD hmom hH.le z) (Icc 0 H)) :
    ∃ c : Fin (r+1) → E, ∀ θ ∈ Icc (-((r : ℝ)^2)) 1,
      ‖exactCenteredVelocity prior (s := s) hD hmom (le_add_of_nonneg_right hH.le) z
          (elapsedTime H m J i+(elapsedTime H m J (i+1)-elapsedTime H m J i)*θ) -
        SqrtDiffusion.Predictor.vectorPolynomialEval c θ‖ ≤ A*(1/2:ℝ)^r := by
  let f := exactCenteredVelocity prior (s := s) hD hmom (le_add_of_nonneg_right hH.le) z
  let Δ := exactCenteredDisplacement prior (s := s) hD hmom hH.le z
  let t := elapsedTime H m J i
  let d := elapsedTime H m J (i+1)-t
  let T := timeUnit H m J * blockScale (i/m) * (m : ℝ)
  let B := (γ*(T/2+τ))⁻¹
  have hEq : EqOn f (derivWithin Δ (Icc 0 H)) (Icc 0 H) :=
    fun u hu => exactCenteredVelocity_eq_derivWithin prior hD hmom hH z hu
  have hf : ContDiffOn ℝ (r+1:ℕ) f (Icc 0 H) := by
    apply (ContDiffOn.derivWithin (m := (r+1:ℕ)) hSmooth (uniqueDiffOn_Icc hH) ?_).congr hEq
    norm_cast
  obtain ⟨hT,hdm,hWin⟩ := square_window_geometry hH hm hr0 hr hi hiN
  change 0 < T at hT
  change d*(m:ℝ) = T at hdm
  have hd : 0 < d := sub_pos.mpr (elapsedTime_lt_succ hH hm J i)
  have h₀ : (0:ℝ) ∈ Icc (-((r:ℝ)^2)) 1 := ⟨by nlinarith [sq_nonneg (r:ℝ)],zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (-((r:ℝ)^2)) 1 := ⟨by nlinarith [sq_nonneg (r:ℝ)],le_rfl⟩
  have hStart : T/2 ≤ t := by simpa only [mul_zero,add_zero] using (hWin 0 h₀).1
  have hEnd : t + d ≤ H := by simpa only [mul_one] using (hWin 1 h₁).2.1
  have hTW : T/2 < H := by linarith only [hStart,hEnd,hd]
  have hsub : Icc (T/2) H ⊆ Icc 0 H := Icc_subset_Icc_left (by positivity)
  have hden : 0 < γ*(T/2+τ) := by positivity
  have hB : 0 ≤ B := inv_nonneg.mpr hden.le
  have hmSmall : (r:ℝ)^2*d*B ≤ 1/4 := by
    change (r:ℝ)^2*d*(γ*(T/2+τ))⁻¹ ≤ 1/4
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul_of_nonneg_right hmarg hd.le
    have hmul : γ*(m:ℝ)*d = γ*T := by rw [mul_assoc,mul_comm (m:ℝ) d,hdm]
    rw [hmul] at hh
    nlinarith only [hh,mul_nonneg hγ.le hτ.le]
  have hDer (u : ℝ) (hu : u ∈ Icc (T/2) H) :
      ‖iteratedDerivWithin (r+1) f (Icc (T/2) H) u‖ ≤
        A*((r+1).factorial:ℝ)*B^(r+1) := by
    have hrest : iteratedDerivWithin (r+1) f (Icc (T/2) H) u =
        iteratedDerivWithin (r+1) f (Icc 0 H) u := by
      unfold iteratedDerivWithin
      rw [iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hTW) (uniqueDiffOn_Icc hH) hf hu]
    rw [hrest,iteratedDerivWithin_congr (n := r+1) hEq (hsub hu),
      ← iteratedDerivWithin_succ']
    have hdP := p2.derivWithin u (hsub hu) (r+1)
    refine hdP.trans ?_
    have hle : (γ*(u+τ))⁻¹ ≤ B := by
      exact inv_anti₀ hden (mul_le_mul_of_nonneg_left (add_le_add hu.1 le_rfl) hγ.le)
    have hu0 : 0 ≤ u := (hsub hu).1
    have hpB := pow_le_pow_left₀ (inv_nonneg.mpr (by positivity : 0 ≤ γ*(u+τ))) hle (r+1)
    rw [div_eq_mul_inv, ← inv_pow, mul_comm ((r+1).factorial:ℝ) A]
    exact mul_le_mul_of_nonneg_left hpB (by positivity)
  refine ⟨normalizedTaylor f r (T/2) H t d,?_⟩
  exact causal_cell_taylor_fit f hH hm hr0 hr hi hiN hA hB hmSmall (hf.mono hsub) hDer

end SqrtDiffusion.Predictor.NovemberCausal
