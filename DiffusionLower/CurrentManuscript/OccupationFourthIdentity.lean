import DiffusionLower.CurrentManuscript.OccupationCenteredMoments

/-! The fourth variance and exact posterior Fisher expansion in G41--G42. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace
open SqrtDiffusion.Channel SqrtDiffusion.November
namespace DiffusionLower.CurrentManuscript
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
set_option maxHeartbeats 600000


private theorem integral_square_difference {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A B : Ω → ℝ) (iA : Integrable (fun x => A x^2) P)
    (iAB : Integrable (fun x => A x*B x) P) (iB : Integrable (fun x => B x^2) P) :
    (∫x,(A x-B x)^2 ∂P)=(∫x,A x^2 ∂P)-2*(∫x,A x*B x ∂P)+(∫x,B x^2 ∂P) := by
  have hEq x : (A x-B x)^2=(A x^2-2*(A x*B x))+B x^2 := by ring
  simp_rw [hEq]
  rw [integral_add (f:=fun x => A x^2-2*(A x*B x)) (g:=fun x => B x^2)
    (iA.sub (iAB.const_mul 2)) iB,
    integral_sub iA (iAB.const_mul 2),integral_const_mul]

theorem occupation_fisher_fourth_decomposition (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) (u : ℝ) (z : E) :
    posteriorFisherInformation μ u z=
      ⟪posteriorCovariance μ u z (z-posteriorMean μ u z),z-posteriorMean μ u z⟫_ℝ-
        2*⟪z-posteriorMean μ u z,occupationThirdMoment μ u z⟫_ℝ+
          occupationFourthVariance μ u z := by
  let U := posteriorFluctuation μ u z
  let ν := posterior μ u z
  let r := z-posteriorMean μ u z
  let H := operatorTrace (posteriorCovariance μ u z)
  let A := fun x => ⟪r,U x⟫_ℝ
  let B := fun x => ‖U x‖^2-H
  have mA : MemLp A 2 ν := (memLp_posteriorFluctuation μ u z 2).const_inner r
  have mS : MemLp (fun x => ‖U x‖^2) 2 ν := by
    apply (memLp_two_iff_integrable_sq (by dsimp [U,posteriorFluctuation]; fun_prop)).2
    simpa only [←pow_mul] using (memLp_posteriorFluctuation μ u z 4).integrable_norm_pow'
  have mB : MemLp B 2 ν := mS.sub (memLp_const H)
  have iAB : Integrable (fun x => A x*B x) ν := (mA.mul mB : MemLp _ 1 ν).integrable le_rfl
  have iT : Integrable (fun x => A x*‖U x‖^2) ν := by
    have hh := (integrable_occupation_third_moment μ u z).const_inner (𝕜:=ℝ) r
    simpa only [inner_smul_right,smul_eq_mul,mul_comm] using hh
  have hZero : (∫x,A x ∂ν)=0 := by
    rw [integral_inner ((memLp_posteriorFluctuation μ u z 2).integrable (by norm_num)),
      integral_posteriorFluctuation,inner_zero_right]
  have hThird : (∫x,A x*‖U x‖^2 ∂ν)=⟪r,occupationThirdMoment μ u z⟫_ℝ := by
    rw [occupationThirdMoment,← integral_inner (integrable_occupation_third_moment μ u z)]
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [inner_smul_right,A,U,mul_comm]
  have hAB : (∫x,A x*B x ∂ν)=⟪r,occupationThirdMoment μ u z⟫_ℝ := by
    change (∫x,A x*(‖U x‖^2-H) ∂ν)=_
    simp_rw [mul_sub]
    rw [integral_sub iT ((mA.integrable (by norm_num)).mul_const H),
      integral_mul_const,hZero,zero_mul,sub_zero,hThird]
  have hAA : (∫x,A x^2 ∂ν)=⟪posteriorCovariance μ u z r,r⟫_ℝ := by
    simpa only [pow_two,A,U,ν,posteriorFluctuation] using (posteriorCovariance_inner_eq_integral μ u z hμ r r).symm
  have hBB : (∫x,B x^2 ∂ν)=occupationFourthVariance μ u z :=
    (occupation_fourth_variance_integral μ u z).symm
  change (∫x,(A x-B x)^2 ∂ν)=_
  rw [integral_square_difference ν A B mA.integrable_sq iAB mB.integrable_sq,hAA,hAB,hBB]

theorem occupation_material_trace_fourth (μ : Measure E) [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {Z : ℝ → E} {u : ℝ}
    (hZ : HasDerivAt Z (posteriorMean μ u (Z u)) u) :
    HasDerivAt (fun t => operatorTrace (posteriorCovariance μ t (Z t)))
      (2*operatorTrace (posteriorCovariance μ u (Z u))+
        ⟪Z u-posteriorMean μ u (Z u),occupationThirdMoment μ u (Z u)⟫_ℝ-
          occupationFourthVariance μ u (Z u)) u := by
  have hh := occupation_material_trace μ hμ hZ
  rw [occupation_stein_third_decomposition,occupation_fisher_fourth_decomposition μ hμ] at hh
  simp only [inner_sub_right] at hh
  have hSym := posteriorCovariance_symmetric μ u (Z u)
    (Z u-posteriorMean μ u (Z u)) (Z u-posteriorMean μ u (Z u))
  rw [←hSym] at hh
  simp only [inner_sub_right] at hh
  convert hh using 1
  ring

end DiffusionLower.CurrentManuscript
