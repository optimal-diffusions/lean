import SqrtDiffusion.CurrentMatching.Picard.TimeIterates
import SqrtDiffusion.CurrentMatching.Picard.SpatialIterates
import SqrtDiffusion.CurrentMatching.Picard.PotentialModulus

/-! Source iterate estimates use only earlier tests at kappa-1.
The potential time modulus also covers the untested zero iterate. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior Real
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem prefix_time_lipschitz (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k)
    {t u : ℂ} (ht : t∈P.domain) (hu : u∈P.domain) :
    ‖centeredPicardIterate prior s z k t-centeredPicardIterate prior s z k u‖≤(P.A/4)*‖t-u‖ := by
  have hDer (v : ℂ) (hv : v∈P.domain) :
      HasDerivAt (centeredPicardIterate prior s z k) (deriv (centeredPicardIterate prior s z k) v) v ∧
      ‖deriv (centeredPicardIterate prior s z k) v‖≤P.A/4 := by
    cases k with
    | zero => simpa only [centeredPicardIterate, deriv_const, norm_zero] using
        (show HasDerivAt (fun _ : ℂ => (0:EuclideanSpace ℂ ι)) 0 v ∧ (0:ℝ)≤P.A/4 from
          ⟨hasDerivAt_const v 0,div_nonneg P.A_nonneg (by norm_num)⟩)
    | succ n =>
      have H := prefix_time_derivative prior P s hz (show 1≤n+1 by omega) hPrev hv
      exact ⟨H.1.differentiableAt.hasDerivAt,H.2⟩
  exact (convex_centeredPicardTimeDomain P.h P.γ P.τ).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℂ) (fun v hv => (hDer v hv).1.differentiableAt)
    (fun v hv => by rw [(hDer v hv).1.hasFDerivAt.fderiv,ContinuousLinearMap.norm_toSpanSingleton]; exact (hDer v hv).2) hu ht

theorem prefix_potential_modulus (P : Parameters) (s : ℝ) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) (k : ℕ) (hPrev : PreviousTests prior P s z k)
    {t u : ℂ} (ht : t∈P.domain) (hu : u∈P.domain) :
    |picardStartScore prior s P.p k t z-picardStartScore prior s P.p k u z|≤
      potentialModulusConstant*P.p*P.D*‖t-u‖ := by
  let Hmax := P.h+2*P.γ*(P.h+P.τ)
  have hh := P.step_pos
  have hg := P.taper_pos
  have htau := P.origin_pos
  have hp0 : 0≤P.p := by linarith [P.exponent]
  have hD0 : 0≤P.D := by linarith [P.dimension]
  have hMax : Hmax≤2*P.h := by
    have H := mul_le_mul_of_nonneg_left (add_le_add_left P.origin_small P.h) (show 0≤2*P.γ by positivity)
    have G := mul_le_mul_of_nonneg_right P.taper_small hh.le
    dsimp [Hmax]
    nlinarith
  have hSmall : 2*P.p*(exp 1+(exp 1)^2)*Hmax≤(1/32:ℝ)/4 := by
    have H := mul_le_mul_of_nonneg_left hMax (show 0≤2*P.p*(exp 1+(exp 1)^2) by positivity)
    have G := (le_div_iff₀ (by positivity : 0<512*(exp 1+(exp 1)^2))).1 P.time
    nlinarith
  have hCaps := initialSet_caps prior s P.dimension hz
  have hRad : P.h*P.A≤Hmax*sqrt (512*P.D) := by
    apply (mul_le_mul_of_nonneg_left P.A_le_radius hh.le).trans
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    dsimp [Hmax]
    linarith [mul_nonneg (show 0≤2*P.γ by positivity) (show 0≤P.h+P.τ by positivity)]
  have hPath : ‖centeredPicardIterate prior s z k t-centeredPicardIterate prior s z k u‖≤sqrt (512*P.D)*‖t-u‖ :=
    (prefix_time_lipschitz prior P s hz k hPrev ht hu).trans
      (mul_le_mul_of_nonneg_right (by linarith [P.A_le_radius,P.A_nonneg]) (norm_nonneg _))
  have H := centeredPotential_time_lipschitz_on_disk prior s z
    (t,centeredPicardIterate prior s z k t) (u,centeredPicardIterate prior s z k u)
    hp0 (by norm_num : (0:ℝ)<1/32) (by positivity : 0≤512*P.D)
    (show 0≤Hmax by dsimp [Hmax]; positivity) (P.short.trans (by norm_num)) hCaps.trace
    (fun v hv => by
      rcases (show v=(t,centeredPicardIterate prior s z k t) ∨ v=(u,centeredPicardIterate prior s z k u) by
        simpa only [mem_insert_iff,mem_singleton_iff] using hv) with rfl|rfl
      · exact ⟨norm_le_of_mem_centeredPicardTimeDomain hg.le ht,(prefix_radius prior P s hz k hPrev le_rfl ht).trans hRad⟩
      · exact ⟨norm_le_of_mem_centeredPicardTimeDomain hg.le hu,(prefix_radius prior P s hz k hPrev le_rfl hu).trans hRad⟩)
    hPath hSmall hCaps.eulerInt hCaps.eulerExp
  have he : exp 1≤3 := exp_one_lt_three.le
  have he0 : 0≤exp 1 := exp_nonneg _
  have he9 : (exp 1)^2≤9 := by nlinarith
  have hExp15 : 2*exp 1+(exp 1)^2≤15 := by nlinarith
  have hcoef : (12/(1/32:ℝ)+12)*P.p*(512*P.D)*(2*exp 1+(exp 1)^2)≤potentialModulusConstant*P.p*P.D := by
    calc
      _≤396*P.p*(512*P.D)*15 := by
        rw [show (12/(1/32:ℝ)+12)=396 by norm_num]
        exact mul_le_mul_of_nonneg_left hExp15 (by positivity)
      _=3041280*P.p*P.D := by ring
      _≤_ := by unfold potentialModulusConstant; nlinarith [mul_nonneg hp0 hD0]
  exact H.trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

/-- The three source estimates for the next untested iterate. -/
theorem iterate_bounds (P : Parameters) (s : ℝ) (hprior : MemLp id 2 prior)
    (hStep : P.h*P.L≤1/12000000) {z : EuclideanSpace ℝ ι}
    (hz : z∈initialSet prior s P.D 128 P.L) {k : ℕ} (hk : 1≤k) (hPrev : PreviousTests prior P s z k)
    {t : ℂ} (ht : t∈P.domain) :
    ‖deriv (centeredPicardIterate prior s z k) t‖≤P.A/4 ∧
    ‖centeredPicardIterate prior s z k t‖≤‖t‖*P.A/4 ∧
    startFrobenius (fderiv ℝ (fun x => centeredPicardIterate prior s x k t) z)≤ iterationConstant*‖t‖*P.L :=
  ⟨(prefix_time_derivative prior P s hz hk hPrev ht).2,
    prefix_size prior P s hz k hPrev k le_rfl t ht,
    (prefix_spatial_derivative prior P s hprior hStep hz k hPrev ht).2⟩

end SqrtDiffusion.CurrentMatching.Picard
