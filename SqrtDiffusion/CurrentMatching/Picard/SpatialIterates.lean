import SqrtDiffusion.CurrentMatching.Picard.Prefix
import SqrtDiffusion.Predictor.NovemberRetainedProofGates

/-! Frobenius start derivatives and endpoint-only pair bounds use the same
next untested iterate and one common absolute iteration constant. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def iterationConstant : ℝ := 12000000

theorem Parameters.time_level_cap (P : Parameters) (hStep : P.h*P.L≤1/12000000) :
    (P.h+2*P.γ*(P.h+P.τ))*P.L≤1/6000000 := by
  have hL0 : 0≤P.L := by linarith [P.level]
  have H1 := mul_le_mul_of_nonneg_left (add_le_add_left P.origin_small P.h) (show 0≤2*P.γ by linarith [P.taper_pos])
  have H2 := mul_le_mul_of_nonneg_right P.taper_small P.step_pos.le
  have hMax : P.h+2*P.γ*(P.h+P.τ)≤2*P.h := by nlinarith [P.step_pos]
  have H := mul_le_mul_of_nonneg_right hMax hL0
  nlinarith

theorem initial_mean_lipschitz (P : Parameters) (s : ℝ) {z₀ z₁ : EuclideanSpace ℝ ι}
    (h₀ : z₀∈initialSet prior s P.D 128 P.L) (h₁ : z₁∈initialSet prior s P.D 128 P.L)
    (hm : ‖SqrtDiffusion.Channel.posteriorMean prior s z₁-SqrtDiffusion.Channel.posteriorMean prior s z₀‖≤sqrt P.L) :
    ‖SqrtDiffusion.Channel.posteriorMean prior s z₁-SqrtDiffusion.Channel.posteriorMean prior s z₀‖≤
      iterationConstant*P.L*‖z₁-z₀‖ := by
  have hL0 : 0≤P.L := by linarith [P.level]
  have H := norm_posteriorMean_twoStart_le prior s z₀ z₁ (show 0≤128*P.L by positivity)
    (sqrt_nonneg _) h₀.1 h₁.1 hm
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [sq_sqrt hL0]
  unfold iterationConstant
  nlinarith

theorem prefix_spatial_derivative (P : Parameters) (s : ℝ) (hprior : MemLp id 2 prior)
    (hStep : P.h*P.L≤1/12000000) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k)
    {t : ℂ} (ht : t∈P.domain) :
    DifferentiableAt ℝ (fun x => centeredPicardIterate prior s x k t) z ∧
      startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x k t) z)≤
        iterationConstant*‖t‖*P.L := by
  have hL0 : 0≤P.L := by linarith [P.level]
  let Hmax := P.h+2*P.γ*(P.h+P.τ)
  have hMax0 : 0≤Hmax := by
    have hh := P.step_pos
    have hg := P.taper_pos
    have htau := P.origin_pos
    unfold Hmax
    positivity
  have hHL := P.time_level_cap hStep
  have hSmall : (complexVelocityConstant*P.L)*Hmax≤1/2 := by
    change (40000*P.L)*Hmax≤1/2
    change Hmax*P.L≤1/6000000 at hHL
    nlinarith
  have hCaps (j : ℕ) (hj : j<k) (u : ℂ) (hu : u∈P.domain) :
      channelComplexTiltPartition prior s z (u,centeredPicardIterate prior s z j u)≠0 ∧
      complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (u,centeredPicardIterate prior s z j u))≤complexVelocityConstant*P.L :=
    ⟨prefix_partitions prior P s hz k hPrev j hj u hu,
      (P.velocity prior s hz hu (prefix_radius prior P s hz k hPrev hj.le hu)
        ((hPrev j hj u hu).trans (by linarith))).2.2⟩
  have H := picardRetained_spatial_of_inputs prior s z P.step_pos.le P.taper_pos P.origin_pos
    (F:=128*P.L) (B:=complexVelocityConstant*P.L) (by positivity)
    (by unfold complexVelocityConstant; positivity) hprior hz.1 k P.short hSmall hCaps t ht
  have hAlpha : (2*Hmax)*(128*P.L)≤1 := by
    change Hmax*P.L≤1/6000000 at hHL
    nlinarith
  have hCoef : 2*((complexVelocityConstant*P.L)*(1+(2*Hmax)*(128*P.L))+exp 1*(128*P.L))≤ iterationConstant*P.L := by
    have H1 := mul_le_mul_of_nonneg_left (add_le_add_left hAlpha 1)
      (show 0≤complexVelocityConstant*P.L by unfold complexVelocityConstant; positivity)
    have H2 := mul_le_mul_of_nonneg_right exp_one_lt_three.le (show 0≤128*P.L by positivity)
    unfold complexVelocityConstant iterationConstant at *
    nlinarith
  refine ⟨H.1,H.2.trans ?_⟩
  convert mul_le_mul_of_nonneg_right hCoef (norm_nonneg t) using 1; ring

theorem prefix_pair (P : Parameters) (s : ℝ) (hStep : P.h*P.L≤1/12000000)
    {z₀ z₁ : EuclideanSpace ℝ ι}
    (h₀ : z₀∈initialSet prior s P.D 128 P.L) (h₁ : z₁∈initialSet prior s P.D 128 P.L)
    (hm : ‖SqrtDiffusion.Channel.posteriorMean prior s z₁-SqrtDiffusion.Channel.posteriorMean prior s z₀‖≤sqrt P.L)
    (k : ℕ) (hPrev₀ : PreviousTests prior P s z₀ k) (hPrev₁ : PreviousTests prior P s z₁ k)
    {t : ℂ} (ht : t∈P.domain) :
    ‖centeredPicardIterate prior s z₁ k t-centeredPicardIterate prior s z₀ k t‖≤
      iterationConstant*‖t‖*P.L*‖z₁-z₀‖ := by
  have hL0 : 0≤P.L := by linarith [P.level]
  let Hmax := P.h+2*P.γ*(P.h+P.τ)
  let μ := 4*(128*P.L)+4*(sqrt P.L)^2
  let B := 2*2*(2*(complexVelocityConstant*P.L)+2*2*(sqrt P.L)^2)*(exp 1)^2
  have hMax0 : 0≤Hmax := by
    have hh := P.step_pos
    have hg := P.taper_pos
    have htau := P.origin_pos
    unfold Hmax
    positivity
  have hHL := P.time_level_cap hStep
  change Hmax*P.L≤1/6000000 at hHL
  have hμ : μ=516*P.L := by unfold μ; rw [sq_sqrt hL0]; ring
  have hB0 : 0≤B := by unfold B complexVelocityConstant; positivity
  have he0 : 0≤exp 1 := exp_nonneg _
  have he3 : exp 1≤3 := exp_one_lt_three.le
  have he9 : (exp 1)^2≤9 := by nlinarith
  have hB : B≤2880144*P.L := by
    unfold B complexVelocityConstant
    rw [sq_sqrt hL0]
    calc
      _=(320016*P.L)*(exp 1)^2 := by ring
      _≤(320016*P.L)*9 := mul_le_mul_of_nonneg_left he9 (by positivity)
      _=_ := by ring
  have hSmall : B*Hmax≤1/2 := by
    have H := mul_le_mul_of_nonneg_right hB hMax0
    nlinarith
  have hCaps (i : ℕ) (hi : i<k) (u : ℂ) (hu : u∈P.domain) :
      StartTiltBounds prior s z₀ (u,centeredPicardIterate prior s z₀ i u) 2 (complexVelocityConstant*P.L) ∧
      StartTiltBounds prior s z₁ (u,centeredPicardIterate prior s z₁ i u) 2 (complexVelocityConstant*P.L) :=
    ⟨P.startTilt prior s h₀ hu (prefix_radius prior P s h₀ k hPrev₀ hi.le hu)
        ((hPrev₀ i hi u hu).trans (by linarith)),
      P.startTilt prior s h₁ hu (prefix_radius prior P s h₁ k hPrev₁ hi.le hu)
        ((hPrev₁ i hi u hu).trans (by linarith))⟩
  have H := picardRetained_pair_of_inputs prior s z₀ z₁ P.step_pos.le P.taper_pos P.origin_pos
    (F:=128*P.L) (L:=complexVelocityConstant*P.L) (k:=sqrt P.L) (by positivity)
    (by unfold complexVelocityConstant; positivity) (sqrt_nonneg _) h₀.1 h₁.1 hm k P.short hSmall hCaps t ht
  have hAlpha : (2*Hmax)*μ≤1 := by rw [hμ]; nlinarith
  have hμ0 : 0≤μ := by rw [hμ]; positivity
  have hCoef : 2*(B*(1+(2*Hmax)*μ)+exp 1*μ)≤ iterationConstant*P.L := by
    have H1 := mul_le_mul hB (add_le_add_left hAlpha 1) (by positivity) (show 0≤2880144*P.L by positivity)
    have H2 := mul_le_mul_of_nonneg_right he3 hμ0
    rw [hμ] at H2
    unfold iterationConstant
    nlinarith
  apply H.trans
  convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoef (norm_nonneg t)) (norm_nonneg (z₁-z₀)) using 1; ring

end SqrtDiffusion.CurrentMatching.Picard
