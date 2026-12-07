import SqrtDiffusion.November.PersistencePicardTransport
import SqrtDiffusion.November.PersistenceConeCalibration

open MeasureTheory Real Set SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A quantitatively positive coefficient for the large-mean separation case. -/
theorem persistence_signed_lower {H γ τ₀ : ℝ} (hH : H≤1/16) (hg : γ∈Icc 0 (1/100:ℝ))
    (hτ : τ₀∈Icc 0 H) {t : ℂ} (ht : t∈startPicardDomain H γ τ₀) (long : 12*γ*τ₀<‖t‖)
    {σ : ℝ} (hs : σ∈({-1,1}:Finset ℝ)) : ‖t‖/8≤transportSign σ (Complex.exp t-1) := by
  have hr := (persistence_cone_bounds hH hg hτ ht).1
  obtain ⟨u,hu,hd⟩ := ht
  let r := ‖t‖
  let d := ‖t-(u:ℂ)‖
  have htu : r≤d+u := by simpa [r,d,abs_of_nonneg hu.1] using norm_add_le (t-(u:ℂ)) (u:ℂ)
  have hut : u≤r+d := by simpa [r,d,abs_of_nonneg hu.1] using norm_sub_le t (t-(u:ℂ))
  have hdu : d≤2*γ*(u+τ₀) := hd
  have dr : d≤r/5 := by
    dsimp only [r,d] at *
    nlinarith only [hdu,long,mul_le_mul_of_nonneg_right hg.2 hu.1,hut,norm_nonneg t]
  let α := Complex.exp t-1
  have rt : ‖t‖≤1/8 := by linarith
  have ht1 : ‖t‖≤1 := by linarith
  have ad : ‖α-t‖≤r/8 := (Complex.norm_exp_sub_one_sub_id_le ht1).trans (by
    dsimp only [r];nlinarith only [mul_le_mul_of_nonneg_right rt (norm_nonneg t)])
  have adu : ‖α-(u:ℂ)‖≤r/8+d := (norm_sub_le_norm_sub_add_norm_sub α t (u:ℂ)).trans (add_le_add ad le_rfl)
  have re := (abs_le.mp (Complex.abs_re_le_norm (α-(u:ℂ)))).1
  have im := abs_le.mp (Complex.abs_im_le_norm (α-(u:ℂ)))
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at re im
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  change r/8≤transportSign σ α
  rcases hs with rfl|rfl <;> simp only [transportSign,neg_mul,one_mul] <;>
    linarith only [re,im.1,im.2,adu,dr,htu,norm_nonneg t]

/-- For nearby posterior means use the iterate's Euclidean two-start
bound; for separated means its pointwise size suffices. -/
theorem persistence_projected_two_start (π₀ : Measure E) [IsProbabilityMeasure π₀] (hπ : MemLp id 2 π₀)
    {s k a r ε A L J : ℝ} (hk : 0≤k) (hr : 0≤r) (he : 0≤ε) (ha : r/8≤a)
    (sep : 16*A≤ε*sqrt L) (loc : k*J≤ε) (S : Set E) (b : E→E)
    (amp : ∀ z∈S,‖b z‖≤r*A)
    (close : ∀ x∈S,∀ y∈S,‖posteriorMean π₀ s y-posteriorMean π₀ s x‖≤sqrt L →
      ‖b y-b x‖≤J*‖y-x‖) (x : E) (hx : x∈S) (y : E) (hy : y∈S) :
    k*‖b y-b x‖≤ε*‖(y-x)+(k*a) • (posteriorMean π₀ s y-posteriorMean π₀ s x)‖ := by
  let d := y-x
  let m := posteriorMean π₀ s y-posteriorMean π₀ s x
  let u := k*a
  have au : 0≤a := by linarith
  have u0 : 0≤u := mul_nonneg hk au
  have mon : 0≤⟪d,m⟫_ℝ := persistence_mean_monotone π₀ hπ s x y
  have e := norm_add_sq_real d (u • m)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg u0] at e
  have dsmall : ‖d‖≤‖d+u • m‖ := by
    nlinarith only [e,mul_nonneg u0 mon,sq_nonneg (u*‖m‖),norm_nonneg (d+u • m),norm_nonneg d]
  have msmall : u*‖m‖≤‖d+u • m‖ := by
    nlinarith only [e,mul_nonneg u0 mon,sq_nonneg ‖d‖,norm_nonneg (d+u • m),mul_nonneg u0 (norm_nonneg m)]
  by_cases hn : ‖m‖≤sqrt L
  · exact (mul_le_mul_of_nonneg_left (close x hx y hy hn) hk).trans (by
      change k*(J*‖d‖)≤ε*‖d+u • m‖
      nlinarith only [mul_le_mul_of_nonneg_right loc (norm_nonneg d),mul_le_mul_of_nonneg_left dsmall he])
  · have bs := (norm_sub_le (b y) (b x)).trans (add_le_add (amp y hy) (amp x hx))
    have aa : 2*(r*A)≤ε*(a*‖m‖) := by
      nlinarith only [mul_le_mul_of_nonneg_left sep hr,
        mul_le_mul_of_nonneg_right ha (mul_nonneg he (sqrt_nonneg L)),
        mul_le_mul_of_nonneg_left (le_of_not_ge hn) (mul_nonneg he au)]
    apply (mul_le_mul_of_nonneg_left bs hk).trans
    change k*(r*A+r*A)≤ε*‖d+u • m‖
    have bd := mul_le_mul_of_nonneg_left msmall he
    dsimp only [u] at bd ⊢
    nlinarith only [mul_le_mul_of_nonneg_left aa hk,bd]
end SqrtDiffusion.November
