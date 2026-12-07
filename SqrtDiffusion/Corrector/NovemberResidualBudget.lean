import SqrtDiffusion.Corrector.NovemberGaussianResidual

/-! Deterministic parameter arithmetic for the Gaussian posterior budget.
The three predictor bounds remain explicit, and are not derived here. -/

open MeasureTheory
noncomputable section
namespace SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift SqrtDiffusion.Oracle
variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem referenceTilt_le {η τ h : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hτ0 : 0 ≤ τ) (hτh : τ ≤ h) (hh : h ≤ 1) :
    referenceTilt η τ ≤ (2*Real.exp 2)*η*h := by
  let t := 2*η*τ
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have ht2 : t ≤ 2 := by
    calc
      t ≤ 2*1*τ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 (by norm_num)) hτ0
      _ ≤ 2 := by linarith
  have hneg : 1-Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
  calc
    referenceTilt η τ = Real.exp t * (1-Real.exp (-t)) := by
      unfold referenceTilt
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    _ ≤ Real.exp t*t := mul_le_mul_of_nonneg_left hneg (Real.exp_nonneg _)
    _ ≤ Real.exp 2 * (2*η*h) := mul_le_mul (Real.exp_le_exp.mpr ht2)
      (mul_le_mul_of_nonneg_left hτh (by positivity)) ht0 (Real.exp_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem remainingDriftBudget_le_clipping
    (prior : Measure E) [IsProbabilityMeasure prior]
    (s η τ h p c₁ R L A B D Cclip : ℝ)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hτ0 : 0 ≤ τ) (hτh : τ ≤ h) (hh : h ≤ 1)
    (hp : 0 ≤ p) (hc : 0 < c₁) (hL : 1 ≤ L) (hA : 0 ≤ A) (hB : 0 ≤ B) (_hD : 0 ≤ D)
    (hpar : p*h*L ≤ 1) (x cache vel : E)
    (hcov : Real.sqrt (Posterior.frobeniusSq
      (Posterior.channelCovarianceMatrix prior (s+lag η τ) x)) ≤ A*L)
    (hctr : ‖Channel.posteriorMean prior (s+lag η τ) x - Real.exp (lag η τ) • cache‖ ≤
      B*Real.sqrt L)
    (hdef : ‖Channel.posteriorMean prior (s+lag η τ) x - vel‖ ≤ D*Real.sqrt (η*L))
    (hClip : 16*((2*Real.exp 1)*(32*(1+1/c₁))*((A+1)*Real.sqrt (2*Real.exp 2))+
      4*Real.exp 1*B+D) ≤ Cclip) :
    remainingDriftBudget prior s η τ p c₁ R x cache vel ≤ (Cclip*Real.sqrt (η*L))/16 := by
  have hL0 : 0 ≤ L := by linarith
  have hH0 : 0 ≤ h := hτ0.trans hτh
  let a := referenceTilt η τ
  let eps := Real.sqrt (η*L)
  let ca := 2*Real.exp 2
  have ha0 : 0 ≤ a := by
    unfold a referenceTilt
    exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hprod : (a*p)*L^2 ≤ ca*(η*L) := by
    calc
      _ ≤ ((ca*η*h)*p)*L^2 := by gcongr; exact referenceTilt_le hη0 hη1 hτ0 hτh hh
      _ = ca*(η*L)*(p*h*L) := by ring
      _ ≤ ca*(η*L)*1 := mul_le_mul_of_nonneg_left hpar (by positivity)
      _ = _ := mul_one _
  have hscale : Real.sqrt (a*p)*L ≤ Real.sqrt ca*eps := by
    have h := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_mul (mul_nonneg ha0 hp), Real.sqrt_sq hL0, Real.sqrt_mul (by positivity : 0 ≤ ca)] at h
    exact h
  have hcenter : η * Real.sqrt L ≤ eps := by
    have hηsq : η^2 ≤ η := by nlinarith
    have hq := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hηsq hL0)
    rw [Real.sqrt_mul (sq_nonneg η), Real.sqrt_sq hη0] at hq
    exact hq
  have he : Real.exp (-c₁*R^2/8) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg R)])
  have hTilt : likelihoodErrorScale prior (s+lag η τ) a p c₁ R x ≤
      (32*(1+1/c₁))*((A+1)*Real.sqrt ca)*eps := by
    unfold likelihoodErrorScale
    have hsum := add_le_add hcov he
    calc
      _ ≤ 32*(1+1/c₁)*Real.sqrt (a*p)*(A*L+1) := by gcongr
      _ ≤ 32*(1+1/c₁)*Real.sqrt (a*p)*((A+1)*L) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      _ = 32*(1+1/c₁)*(A+1)*(Real.sqrt (a*p)*L) := by ring
      _ ≤ 32*(1+1/c₁)*(A+1)*(Real.sqrt ca*eps) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by ring
  have hCtr : (4*Real.exp 1*η)*‖Channel.posteriorMean prior (s+lag η τ) x - Real.exp (lag η τ) • cache‖ ≤
      (4*Real.exp 1*B)*eps := by
    calc
      _ ≤ (4*Real.exp 1*η)*(B*Real.sqrt L) := by gcongr
      _ = (4*Real.exp 1*B)*(η*Real.sqrt L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcenter (by positivity)
  have hDef : (1-η)*‖Channel.posteriorMean prior (s+lag η τ) x-vel‖ ≤ D*eps := by
    calc
      _ ≤ 1*‖Channel.posteriorMean prior (s+lag η τ) x-vel‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ _ := by simpa only [one_mul] using hdef
  calc
    _ ≤ ((2*Real.exp 1)*(32*(1+1/c₁))*((A+1)*Real.sqrt ca)+4*Real.exp 1*B+D)*eps := by
      unfold remainingDriftBudget
      nlinarith only [mul_le_mul_of_nonneg_left hTilt (show 0 ≤ 2*Real.exp 1 by positivity),hCtr,hDef]
    _ ≤ _ := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<16)).mpr
      rw [mul_assoc, mul_comm eps, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa only [ca,mul_comm _ (16:ℝ)] using hClip) (Real.sqrt_nonneg _)

end SqrtDiffusion.Corrector.November
