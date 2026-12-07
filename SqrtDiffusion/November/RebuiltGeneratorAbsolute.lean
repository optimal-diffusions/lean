import SqrtDiffusion.November.RebuiltPathData

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- A two-sided generator estimate. It uses the true second centered moment
under the noisier posterior to control its trace and the mean offset. -/
theorem rebuilt_generator_absolute (π₀ : Measure E) [IsProbabilityMeasure π₀] (h₂ : MemLp id 2 π₀)
    {η s : ℝ} (he : 0≤η) (he1 : η≤1) (hs : 0<s) (hp : s^2=1-(1/64:ℝ)) (u : ℝ) (z : E) :
    let J := posteriorFisherInformation π₀ u z
    let Q := covarianceEnergy π₀ u z
    let H := operatorTrace (posteriorCovariance π₀ u z)
    let A := rebuiltTiltTheta π₀ s u z
    |occupationGenerator π₀ η (1/64) s (u,z)| ≤ J+Q+62*H+126*A := by
  intro J Q H A
  let ν := posterior π₀ (u+log s) (s • z)
  let U := posteriorFluctuation π₀ u z
  let v := noisierMeanOffset π₀ s u z
  let r := z-posteriorMean π₀ u z
  let K := operatorTrace (posteriorCovariance π₀ (u+log s) (s • z))
  let X := ∫ x,‖U x‖^2 ∂ν
  let Y := ∫ x,|⟪r,U x⟫_ℝ| ∂ν
  obtain ⟨m,mv,mx⟩ := occupation_tilted_signal_moments π₀ u s hs z
  have s2 : s^2≤1 := by linarith only [hp]
  have kp : 0≤K := trace_posteriorCovariance_nonneg π₀ _ _
  have jp : 0≤J := posteriorFisherInformation_nonneg π₀ _ _
  have qp : 0≤Q := covarianceEnergy_nonneg π₀ _ _
  have ht : 0≤H := trace_posteriorCovariance_nonneg π₀ _ _
  have ix := m.integrable_norm_pow'
  have iy := (m.integrable (by norm_num)).const_inner (𝕜 := ℝ) r
  have ax : A=X+Y := integral_add ix iy.abs
  have xn : 0≤X := integral_nonneg fun _ ↦ sq_nonneg _
  have yn : 0≤Y := integral_nonneg fun _ ↦ abs_nonneg _
  have ke : K≤X := by
    change X=K/s^2+‖v‖^2 at mx
    have h : K≤K/s^2 := (le_div_iff₀ (sq_pos_of_pos hs)).mpr (by nlinarith only [mul_le_mul_of_nonneg_left s2 kp])
    linarith only [mx,h,sq_nonneg ‖v‖]
  have mix : |⟪r,v⟫_ℝ|≤Y := by
    have eq : (∫ x,⟪r,U x⟫_ℝ ∂ν)=⟪r,v⟫_ℝ := by rw [integral_inner (m.integrable (by norm_num)),mv]
    rw [←eq]
    exact abs_integral_le_integral_abs
  have mix' : |(1-η)*⟪r,v⟫_ℝ|≤Y := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr he1)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [he])).trans mix
  have lo := neg_le_of_abs_le mix'
  have hi := le_of_abs_le mix'
  have gen := physical_occupation_generator_centered π₀ h₂ η (1/64) s u hs (by norm_num) hp z
  change X=K/s^2+‖v‖^2 at mx
  change occupationGenerator π₀ η (1/64) s (u,z) = -(1-η)*J-η*Q-(1-η)*((1/64:ℝ)⁻¹-1-1)*H-η*((1/64:ℝ)⁻¹-1)*K+
    ((1/64:ℝ)⁻¹-1)*(K/s^2+‖v‖^2-(1-η)*⟪r,v⟫_ℝ) at gen
  rw [←mx] at gen
  norm_num at gen
  rw [abs_le]
  have nk := mul_le_of_le_one_left kp he1
  constructor <;> nlinarith only [gen,ax,lo,hi,nk,ke,xn,yn,ht,qp,jp,mul_nonneg he ht,
    mul_nonneg he jp,mul_nonneg he qp,mul_nonneg (sub_nonneg.mpr he1) qp,
    mul_nonneg (sub_nonneg.mpr he1) jp,mul_nonneg (sub_nonneg.mpr he1) ht,mul_nonneg he kp]

end SqrtDiffusion.November
