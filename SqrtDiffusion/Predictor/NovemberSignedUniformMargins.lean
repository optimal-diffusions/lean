import SqrtDiffusion.Predictor.NovemberFixedTimeMoment
import SqrtDiffusion.Predictor.NovemberComplexNet

/-! Explicit common signed budgets for the finite transport and its
quantitative two-dimensional exclusion net. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The fixed-time large-p moment in terms of the pre-test posterior
budget, the finite Picard size, spatial derivative, and two-start bounds.
An explicit common cap works simultaneously for both signs. -/
theorem lintegral_picardStartScore_le_of_uniform_margins (s p : ℝ) (t : ℂ) (n : ℕ)
    (R : Set E) (hR : MeasurableSet R) (hprior : MemLp id 2 prior) (hp : 0 < p)
    {A L D F k ε T c K H : ℝ}
    (hA : 0 ≤ A) (hL : 0 ≤ L) (hD : 0 ≤ D) (hF : 0 ≤ F) (hk : 0 ≤ k)
    (hε₀ : 0 ≤ ε) (hε : ε < 1)
    (hT : 0 ≤ T) (hc : 0 < c) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (ht : ‖t‖ ≤ H) (ht' : ‖t‖ ≤ 1/4)
    (hPos : ∀ σ ∈ ({-1,1}:Set ℝ), ‖t‖/15 ≤ fluxLinearCoeff σ t)
    (hSize : ∀ z ∈ R, ‖centeredPicardIterate prior s z n t‖ ≤ A*‖t‖)
    (hPair : ∀ z₀ ∈ R, ∀ z₁ ∈ R,
      ‖Channel.posteriorMean prior s z₁-Channel.posteriorMean prior s z₀‖ ≤ k →
      ‖centeredPicardIterate prior s z₁ n t-centeredPicardIterate prior s z₀ n t‖ ≤
        L*‖t‖*‖z₁-z₀‖)
    (hSpatial : ∀ z ∈ R,
      DifferentiableAt ℝ (fun x => centeredPicardIterate prior s x n t) z ∧
      startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x n t) z) ≤ D*‖t‖)
    (hCov : ∀ z ∈ R, Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ F)
    (hTrace : ∀ z ∈ R, |Matrix.trace (channelCovarianceMatrix prior s z)| ≤ T)
    (hRadius : ∀ z ∈ R,
      Integrable (fun x => Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2))
        (Channel.posterior prior s z) ∧
      (∫ x, Real.exp (c*‖Channel.posteriorFluctuation prior s z x‖^2)
        ∂Channel.posterior prior s z) ≤ Real.exp K) :
    let scale := 4*p
    let e := Real.exp 1
    let J := scale*H*(4*F+2*e*D)
    let w := (4*scale+16*scale^2)*H^2
    let B := 4*scale*H^2*T+scale^2*(2*e*(A*H))^2+6*J^2+w*K/c
    scale*(2*e)*(L*H) ≤ ε →
    4*e*A ≤ ε*k/15 →
    J ≤ 1/5 → w ≤ c →
    (∫⁻ z in R, ENNReal.ofReal (Real.exp (picardStartScore prior s p n t z))
        ∂Channel.outputLaw prior s) ≤ 2*ENNReal.ofReal (Real.exp (B/2)) := by
  dsimp only
  intro hNear hFar hJac hExp
  let scale := 4*p
  let e := Real.exp 1
  let J := scale*H*(4*F+2*e*D)
  let w := (4*scale+16*scale^2)*H^2
  let B := 4*scale*H^2*T+scale^2*(2*e*(A*H))^2+6*J^2+w*K/c
  have hs : 0 ≤ scale := by unfold scale; positivity
  have he : 0 ≤ e := Real.exp_nonneg _
  have hEt : ‖Complex.exp t‖ ≤ e := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (ht'.trans (by norm_num)))
  have hHt : ‖t‖^2 ≤ H^2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hJ0 : 0 ≤ J := by unfold J; positivity
  apply lintegral_picardStartScore_le_of_signed_caps prior s p t n R hR hprior hp
    hA hL hk hε₀ hε hT hJ0 hJac hc hSize hPair (fun z hz => (hSpatial z hz).1) hTrace hRadius
  intro σ hσ β hβ
  have hσ' : |σ| ≤ 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hσ
    rcases hσ with rfl|rfl <;> norm_num
  have hβ' : |β| = 1 ∧ β^2 = 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at hβ
    rcases hβ with rfl|rfl <;> norm_num
  obtain ⟨ha,hb⟩ := fluxCoeff_abs_bounds t σ hσ' ht'
  let a := fluxLinearCoeff σ t
  let b := fluxQuadraticCoeff σ t
  have ha0 : 0 ≤ a := (div_nonneg (norm_nonneg _) (by norm_num)).trans (hPos σ hσ)
  have habs : |-scale*β| = scale := by rw [abs_mul,abs_neg,abs_of_nonneg hs,hβ'.1,mul_one]
  have haH : |a| ≤ 4*H := ha.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  have hbH : |b| ≤ 4*H^2 := hb.trans (mul_le_mul_of_nonneg_left hHt (by norm_num))
  have haSq : a^2 ≤ 16*H^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) haH 2
    rw [sq_abs,mul_pow] at h
    norm_num at h ⊢
    exact h
  have hw : scale * |b|+scale^2*a^2 ≤ w := by
    have h₁ := mul_le_mul_of_nonneg_left hbH hs
    have h₂ := mul_le_mul_of_nonneg_left haSq (sq_nonneg scale)
    unfold w
    nlinarith only [h₁,h₂]
  refine ⟨ha0,?_,?_,?_,hw.trans hExp,?_⟩
  · rw [habs,mul_assoc]
    calc
      _ ≤ scale*(2*e*(L*H)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hEt (by norm_num : 0 ≤ (2:ℝ)))
          (mul_le_mul_of_nonneg_left ht hL) (by positivity) (by positivity)) hs
      _ = scale*(2*e)*(L*H) := by ring
      _ ≤ ε := hNear
  · rw [habs]
    have h₁ : scale*(2*‖Complex.exp t‖)*(2*A*‖t‖) ≤ scale*(4*e*A)*‖t‖ := by
      have h := (mul_le_mul_of_nonneg_left hEt (show 0 ≤ scale*4*A*‖t‖ by positivity))
      nlinarith only [h]
    have h₂ : scale*(4*e*A)*‖t‖ ≤ ε*((scale*a)*k) := by
      have hl := mul_le_mul_of_nonneg_right hFar (show 0 ≤ scale*‖t‖ by positivity)
      have hr := mul_le_mul_of_nonneg_left (hPos σ hσ) (show 0 ≤ ε*scale*k by positivity)
      nlinarith only [hl,hr]
    exact h₁.trans h₂
  · intro z hz
    rw [abs_mul,abs_of_nonneg hs,habs]
    have h₁ := mul_le_mul_of_nonneg_left
      (mul_le_mul haH (hCov z hz) (Real.sqrt_nonneg _) (by positivity)) hs
    have h₂ := mul_le_mul
      (mul_le_mul_of_nonneg_left hEt (show 0 ≤ scale*2 by positivity))
      ((hSpatial z hz).2.trans (mul_le_mul_of_nonneg_left ht hD))
      (startFrobenius_nonneg _) (by positivity)
    unfold J
    nlinarith only [h₁,h₂]
  · change scale * |b| * T+scale^2*β^2*(2*‖Complex.exp t‖*(A*‖t‖))^2+6*J^2+
      (scale * |b| + scale^2*a^2)*K/c ≤ B
    rw [hβ'.2,mul_one]
    have hd : 2*‖Complex.exp t‖*(A*‖t‖) ≤ 2*e*(A*H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hEt (by norm_num : 0 ≤ (2:ℝ)))
        (mul_le_mul_of_nonneg_left ht hA) (by positivity) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbH hs) hT
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) (sq_nonneg scale)
    have h₃ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hK) hc.le
    unfold B
    nlinarith only [h₁,h₂,h₃]

end SqrtDiffusion.Predictor.NovemberCausal
