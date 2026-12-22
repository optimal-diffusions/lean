import SqrtDiffusion.CurrentUpper.PosteriorCovariance
import SqrtDiffusion.Posterior.ExponentialMomentMean
import SqrtDiffusion.Posterior.RealTimeExpMomentRecentering
import SqrtDiffusion.Posterior.ChannelShiftKL
import SqrtDiffusion.Posterior.ChannelComplexTiltRecentering

/-! Literal `lem:shift`: radial-only hypothesis, c/4 recentered exponent,
actual posterior covariance, and all smallness gates derived internally. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior
open scoped RealInnerProductSpace
variable {ι : Type*} [Fintype ι]

def spatialShiftRadiusCoefficient (c : ℝ) := 1+(4/c)*(2+max 0 (Real.log (4/c)))
def spatialShiftPrecisionConstant (c : ℝ) :=
  min 1 (min (Real.sqrt c) (Real.log 2/Real.sqrt (spatialShiftRadiusCoefficient c)))
def spatialShiftConstant (_c : ℝ) : ℝ := 4

theorem spatialShift_constants_pos {c : ℝ} (hc : 0<c) :
    0<spatialShiftRadiusCoefficient c ∧ 0<spatialShiftPrecisionConstant c ∧ 0<spatialShiftConstant c := by
  have hm : 0≤max 0 (Real.log (4/c)) := le_max_left _ _
  have hA : 0<spatialShiftRadiusCoefficient c := by unfold spatialShiftRadiusCoefficient; positivity
  refine ⟨hA,lt_min zero_lt_one (lt_min (Real.sqrt_pos.2 hc) ?_),?_⟩
  · exact div_pos (Real.log_pos (by norm_num)) (Real.sqrt_pos.2 hA)
  · norm_num [spatialShiftConstant]

/-- The hierarchy radius and the exponential tail are consequences of the
source dimension-free displacement condition. -/
theorem spatial_shift_radius_margins {c K : ℝ} (hc : 0<c) (hK : 1≤K)
    (Δ : EuclideanSpace ℝ ι) (hsmall : ‖Δ‖*Real.sqrt K≤spatialShiftPrecisionConstant c) :
    let R := Real.sqrt (spatialShiftRadiusCoefficient c)*Real.sqrt K
    0≤R ∧ K≤R^2 ∧ ‖Δ‖*R≤Real.log 2 ∧ ‖Δ‖^2/c≤1 ∧
      K+1+Real.log (4/c)≤c*R^2/2 ∧ ‖Δ‖*Real.sqrt K≤1 := by
  let A := spatialShiftRadiusCoefficient c
  let R := Real.sqrt A*Real.sqrt K
  have hA : 0<A := spatialShift_constants_pos hc |>.1
  have hA1 : 1≤A := by
    have hm : 0≤max 0 (Real.log (4/c)) := le_max_left _ _
    have hh : 0≤(4/c)*(2+max 0 (Real.log (4/c))) := by positivity
    dsimp [A,spatialShiftRadiusCoefficient]
    linarith only [hh]
  have hK0 : 0<K := zero_lt_one.trans_le hK
  have hs : R^2=A*K := by rw [mul_pow,Real.sq_sqrt hA.le,Real.sq_sqrt hK0.le]
  have hKsqrt : 1≤Real.sqrt K := Real.one_le_sqrt.2 hK
  have hΔ : ‖Δ‖≤‖Δ‖*Real.sqrt K := le_mul_of_one_le_right (norm_nonneg _) hKsqrt
  have hsmall1 : ‖Δ‖*Real.sqrt K≤1 := hsmall.trans (min_le_left _ _)
  have hsmallc : ‖Δ‖*Real.sqrt K≤Real.sqrt c :=
    hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmallR : ‖Δ‖*Real.sqrt K≤Real.log 2/Real.sqrt A :=
    hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hDeltaSq : ‖Δ‖^2≤c := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hΔ.trans hsmallc) 2
    simpa only [Real.sq_sqrt hc.le] using hh
  refine ⟨by positivity,?_,?_,(div_le_one hc).2 hDeltaSq,?_,hsmall1⟩
  · rw [hs]
    exact le_mul_of_one_le_left hK0.le hA1
  · have hh := (le_div_iff₀ (Real.sqrt_pos.2 hA)).1 hsmallR
    change ‖Δ‖*(Real.sqrt A*Real.sqrt K)≤Real.log 2
    nlinarith only [hh]
  · rw [hs]
    let M := max 0 (Real.log (4/c))
    have hM : 0≤M := le_max_left _ _
    have hl : Real.log (4/c)≤M := le_max_right _ _
    have hAeq : c*A/2=c/2+2*(2+M) := by dsimp [A,spatialShiftRadiusCoefficient,M]; field_simp; ring
    have hmul := mul_le_mul_of_nonneg_right hK (by positivity : 0≤2*(2+M))
    rw [show c*(A*K)/2=(c*A/2)*K by ring,hAeq]
    nlinarith only [hmul,hK,hl,mul_nonneg hc.le hK0.le,hM]

/-- Source small-shift covariance and pairwise mean bounds, from the radial
moment alone. Every auxiliary cutoff/radius hypothesis is discharged. -/
theorem spatial_shift_covariance_mean
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) (y Δ : EuclideanSpace ℝ ι) {c K L : ℝ}
    (hc : 0<c) (hK : 1≤K) (hL : 1≤L)
    (hexp : Integrable (fun w => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u y w‖^2))
      (SqrtDiffusion.Channel.posterior prior u y))
    (hbudget : (∫ w,Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u y w‖^2)
      ∂SqrtDiffusion.Channel.posterior prior u y)≤Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u y))≤L)
    (hsmall : ‖Δ‖*Real.sqrt K≤spatialShiftPrecisionConstant c) :
    (∀ θ∈Icc (0:ℝ) 1,Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (y+θ • Δ)))≤3*L) ∧
    (∀ θ₁∈Icc (0:ℝ) 1,∀ θ₂∈Icc (0:ℝ) 1,
      ‖SqrtDiffusion.Channel.posteriorMean prior u (y+θ₂ • Δ)-
        SqrtDiffusion.Channel.posteriorMean prior u (y+θ₁ • Δ)‖≤3*L*|θ₂-θ₁| *‖Δ‖) := by
  let R := Real.sqrt (spatialShiftRadiusCoefficient c)*Real.sqrt K
  obtain ⟨hR,_,hΔR,hΔc,htail,_⟩ := spatial_shift_radius_margins hc hK Δ hsmall
  have htail' := segmentTilt_tail_le_one_of_parameters c K R hc Δ hΔc htail
  exact ⟨fun θ hθ => posterior_spatial_covariance_le_three prior u θ c K R L hc hθ hR hL
    y Δ hΔR htail' hexp hbudget hcov,
    fun θ₁ hθ₁ θ₂ hθ₂ => posterior_spatial_mean_sub_le prior u θ₁ θ₂ c K R L hc hθ₁ hθ₂ hR hL
      y Δ hΔR htail' hexp hbudget hcov⟩

section Generic
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Radial recentering retains the literal c/4 exponent under any small
linear tilt. Only the radial moment and centering are assumed. -/
theorem segmentTilt_radial_recentered {c K θ : ℝ} (hc : 0<c) (hK : 1≤K)
    (hθ : θ∈Icc (0:ℝ) 1) (Δ : EuclideanSpace ℝ ι)
    (hΔ : ‖Δ‖^2/c≤1) (U : Ω → EuclideanSpace ℝ ι) (hU : Measurable U)
    (hexp : Integrable (fun ω => Real.exp (c*‖U ω‖^2)) μ)
    (hbudget : (∫ ω,Real.exp (c*‖U ω‖^2) ∂μ)≤Real.exp K)
    (hcenter : (∫ ω,U ω ∂μ)=0) :
    let ν := segmentTiltMeasure μ θ Δ U
    let m := segmentTiltMean μ θ Δ U
    Integrable (fun ω => Real.exp ((c/4)*‖U ω-m‖^2)) ν ∧
    (∫ ω,Real.exp ((c/4)*‖U ω-m‖^2) ∂ν)≤Real.exp (4*K) := by
  let ν := segmentTiltMeasure μ θ Δ U
  let m := segmentTiltMean μ θ Δ U
  let d := segmentTiltDensity μ θ Δ U
  let f := fun ω => Real.exp ((c/2)*‖U ω‖^2)
  have hd : Measurable d := by unfold d segmentTiltDensity segmentTiltWeight; fun_prop
  have hd0 (ω : Ω) : 0≤d ω := (segmentTiltDensity_nonneg_le θ c hc Δ U hU hexp hcenter ω).1
  have hθ2 : θ^2≤1 := by nlinarith only [hθ.1,hθ.2]
  have hΔθ : θ^2*‖Δ‖^2/c≤1 := by
    have hh := mul_le_mul_of_nonneg_right hθ2 (sq_nonneg ‖Δ‖)
    exact (div_le_div_of_nonneg_right hh hc.le).trans (by simpa only [one_mul] using hΔ)
  have hpoint (ω : Ω) : d ω*f ω≤Real.exp 1*Real.exp (c*‖U ω‖^2) := by
    calc
      _ ≤ segmentTiltWeight θ Δ U ω*f ω := mul_le_mul_of_nonneg_right
        (segmentTiltDensity_nonneg_le θ c hc Δ U hU hexp hcenter ω).2 (Real.exp_nonneg _)
      _ ≤ _ := by
        unfold segmentTiltWeight f
        rw [← Real.exp_add,← Real.exp_add]
        apply Real.exp_le_exp.2
        have hh := segmentTilt_exponent_le θ c hc Δ (U ω)
        nlinarith only [hh,hΔθ,mul_nonneg hc.le (sq_nonneg ‖U ω‖)]
  have hweighted : Integrable (fun ω => d ω*f ω) μ := by
    apply (hexp.const_mul (Real.exp 1)).mono' (hd.mul (by dsimp [f]; fun_prop)).aestronglyMeasurable
    exact .of_forall fun ω => by
      dsimp only [Pi.mul_apply,f]
      rw [Real.norm_of_nonneg (mul_nonneg (hd0 ω) (Real.exp_nonneg _))]
      exact hpoint ω
  have hf : Integrable f ν := by
    apply integrable_positiveWeightMeasure_of_weighted d f hd (.of_forall hd0)
    simpa only [smul_eq_mul] using hweighted
  have hfBound : (∫ ω,f ω ∂ν)≤Real.exp (2*K) := by
    rw [show ν=positiveWeightMeasure μ d from rfl,integral_positiveWeightMeasure_eq_weighted d f hd (.of_forall hd0)]
    simp only [smul_eq_mul]
    calc
      _ ≤ ∫ ω,Real.exp 1*Real.exp (c*‖U ω‖^2) ∂μ := integral_mono hweighted (hexp.const_mul _) hpoint
      _ = Real.exp 1*(∫ ω,Real.exp (c*‖U ω‖^2) ∂μ) := integral_const_mul _ _
      _ ≤ Real.exp 1*Real.exp K := mul_le_mul_of_nonneg_left hbudget (Real.exp_nonneg _)
      _ = Real.exp (1+K) := (Real.exp_add _ _).symm
      _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hK])
  let hprob : IsProbabilityMeasure ν := isProbabilityMeasure_segmentTiltMeasure θ c hc Δ U hU hexp hcenter
  let _ := hprob
  have hUi : Integrable U ν := integrable_segmentTiltMeasure_signal θ c hc Δ U hU hexp hcenter
  have hU2i : Integrable (fun ω => ‖U ω‖^2) ν := integrable_segmentTiltMeasure_norm_sq θ c hc Δ U hU hexp hcenter
  obtain ⟨_,hU2⟩ := integrable_and_integral_le_of_exp_bound (hU.norm.pow_const 2)
    (fun ω => sq_nonneg ‖U ω‖) (by positivity : (0:ℝ)<c/2) hf hfBound
  have hm : ‖m‖^2≤(2*K)/(c/2) := (norm_sq_integral_le_integral_norm_sq_vec hUi hU2i).trans hU2
  have hm' : (c/2)*‖m‖^2≤2*K := by
    have hh := mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ)≤c/2)
    have heq : (c/2)*((2*K)/(c/2))=2*K := by field_simp
    rwa [heq] at hh
  have hcenterPoint (ω : Ω) : Real.exp ((c/4)*‖U ω-m‖^2)≤Real.exp (2*K)*f ω := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (U ω) m) 2
    have hsq : ‖U ω-m‖^2≤2*‖U ω‖^2+2*‖m‖^2 := by
      nlinarith only [hn,sq_nonneg (‖U ω‖-‖m‖)]
    have hh := mul_le_mul_of_nonneg_left hsq (by positivity : (0:ℝ)≤c/4)
    nlinarith only [hh,hm']
  have hI : Integrable (fun ω => Real.exp ((c/4)*‖U ω-m‖^2)) ν := by
    apply (hf.const_mul (Real.exp (2*K))).mono' (by fun_prop)
    exact .of_forall fun ω => by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hcenterPoint ω
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ ω,Real.exp (2*K)*f ω ∂ν := integral_mono hI (hf.const_mul _) hcenterPoint
    _ = Real.exp (2*K)*(∫ ω,f ω ∂ν) := integral_const_mul _ _
    _ ≤ Real.exp (2*K)*Real.exp (2*K) := mul_le_mul_of_nonneg_left hfBound (Real.exp_nonneg _)
    _ = Real.exp (4*K) := by rw [← Real.exp_add]; congr 1; ring
end Generic

/-- Exact current `lem:shift`, with common Cprime=4 and the literal c/4
exponent. The source restriction c<=1 is unnecessary for this conclusion. -/
theorem spatial_shift (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (u : ℝ) (y Δ : EuclideanSpace ℝ ι) {c K L : ℝ} (hc : 0<c) (hK : 1≤K) (hL : 1≤L)
    (hexp : Integrable (fun w => Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u y w‖^2))
      (SqrtDiffusion.Channel.posterior prior u y))
    (hbudget : (∫ w,Real.exp (c*‖SqrtDiffusion.Channel.posteriorFluctuation prior u y w‖^2)
      ∂SqrtDiffusion.Channel.posterior prior u y)≤Real.exp K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u y))≤L)
    (hsmall : ‖Δ‖*Real.sqrt K≤spatialShiftPrecisionConstant c) :
    (∀ θ∈Icc (0:ℝ) 1,
      Integrable (fun w => Real.exp ((c/4)*‖SqrtDiffusion.Channel.posteriorFluctuation prior u (y+θ • Δ) w‖^2))
        (SqrtDiffusion.Channel.posterior prior u (y+θ • Δ)) ∧
      (∫ w,Real.exp ((c/4)*‖SqrtDiffusion.Channel.posteriorFluctuation prior u (y+θ • Δ) w‖^2)
        ∂SqrtDiffusion.Channel.posterior prior u (y+θ • Δ))≤Real.exp (4*K) ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u (y+θ • Δ)))≤4*L) ∧
    ‖SqrtDiffusion.Channel.posteriorMean prior u (y+Δ)-SqrtDiffusion.Channel.posteriorMean prior u y‖≤4*L*‖Δ‖ := by
  have hcm := spatial_shift_covariance_mean prior u y Δ hc hK hL hexp hbudget hcov hsmall
  have hΔ := (spatial_shift_radius_margins hc hK Δ hsmall).2.2.2.1
  constructor
  · intro θ hθ
    have hr := segmentTilt_radial_recentered hc hK hθ Δ hΔ
      (SqrtDiffusion.Channel.posteriorFluctuation prior u y) (by unfold SqrtDiffusion.Channel.posteriorFluctuation; fun_prop)
      hexp hbudget (SqrtDiffusion.Channel.integral_posteriorFluctuation prior u y)
    rw [← posterior_spatial_eq_segmentTiltMeasure,segmentTiltMean_posteriorFluctuation_eq_offset] at hr
    have heq : (fun w => SqrtDiffusion.Channel.posteriorFluctuation prior u y w-
        (SqrtDiffusion.Channel.posteriorMean prior u (y+θ • Δ)-SqrtDiffusion.Channel.posteriorMean prior u y)) =
        SqrtDiffusion.Channel.posteriorFluctuation prior u (y+θ • Δ) := by
      funext w
      unfold SqrtDiffusion.Channel.posteriorFluctuation
      abel
    dsimp only at hr
    simp_rw [show ∀ w, SqrtDiffusion.Channel.posteriorFluctuation prior u y w-
        (SqrtDiffusion.Channel.posteriorMean prior u (y+θ • Δ)-SqrtDiffusion.Channel.posteriorMean prior u y)=
        SqrtDiffusion.Channel.posteriorFluctuation prior u (y+θ • Δ) w from fun w => congrFun heq w] at hr
    refine ⟨hr.1,hr.2,(hcm.1 θ hθ).trans ?_⟩
    have hL0 : 0≤L := zero_le_one.trans hL
    linarith
  · have hm := hcm.2 0 ⟨le_rfl,by norm_num⟩ 1 ⟨by norm_num,le_rfl⟩
    simp only [one_smul,zero_smul,add_zero,sub_zero,abs_one,mul_one] at hm
    exact hm.trans (by nlinarith only [mul_nonneg (zero_le_one.trans hL) (norm_nonneg Δ)])

end SqrtDiffusion.CurrentUpper
