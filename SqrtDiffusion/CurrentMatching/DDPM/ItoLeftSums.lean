import SqrtDiffusion.CurrentMatching.DDPM.PhysicalNoiseFormula
import SqrtDiffusion.November.PersistencePhysicalQuadrature

/-! The literal deterministic left sums in the DDPM footnote converge for every
continuous driving path. The partitions are dyadic in the transformed time;
their images under the increasing physical clock are physical-time partitions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.November
variable {ι : Type*} [Fintype ι] {a b : ℝ}

/-- Left values of `1 / sqrt (2 (T-r))` against the original physical Wiener
increments, along the image of the dyadic transformed-time partition. -/
def ddpmItoLeftSum (hab : a ≤ b) (W : VectorPath 0 (ddpmClock a b) ι)
    (u : Icc a b) (n : ℕ) : EuclideanSpace ℝ ι :=
  (Real.exp a / Real.sqrt 2) •
    physicalWeightedNoise 1 ((u : ℝ)-a) (fun r => physicalSignal hab W (a+r)) n

theorem ddpmItoLeftSum_eq (hab : a ≤ b) (W : VectorPath 0 (ddpmClock a b) ι)
    (u : Icc a b) (n : ℕ) :
    ddpmItoLeftSum hab W u n = ∑ j ∈ Finset.range (2^n),
      (Real.exp (a+dyadicMeshPoint 0 ((u:ℝ)-a) n j) / Real.sqrt 2) •
        (physicalSignal hab W (a+dyadicMeshPoint 0 ((u:ℝ)-a) n (j+1)) -
          physicalSignal hab W (a+dyadicMeshPoint 0 ((u:ℝ)-a) n j)) := by
  unfold ddpmItoLeftSum physicalWeightedNoise
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, one_mul, Real.exp_add]
  congr 1
  ring

/-- The left coefficient is precisely the deterministic physical-time Itô
integrand printed in the footnote. -/
theorem ddpmIto_weight (a u : ℝ) :
    (Real.sqrt (2*(ddpmTerminalVariance a-ddpmClock a u)))⁻¹ =
      Real.exp u / Real.sqrt 2 := by
  have he : Real.exp (-2*u)=(Real.exp (-u))^2 := by
    rw [show -2*u=(-u)+(-u) by ring, Real.exp_add, pow_two]
  rw [ddpmClock, sub_sub_cancel, Real.sqrt_mul (by norm_num : (0:ℝ)≤2),
    he, Real.sqrt_sq_eq_abs, abs_of_pos (Real.exp_pos _), mul_inv_rev,
    Real.exp_neg, inv_inv, div_eq_mul_inv]

/-- Every sampled time in the left sums lies in the original legal panel. -/
theorem ddpmIto_mesh_mem (_hab : a ≤ b) (u : Icc a b) (n j : ℕ) (hj : j ≤ 2^n) :
    a+dyadicMeshPoint 0 ((u:ℝ)-a) n j ∈ Icc a b := by
  have H := dyadicMeshPoint_mem (sub_nonneg.mpr u.property.1) n j hj
  constructor <;> linarith [H.1,H.2,u.property.2]

/-- Summation by parts identifies the footnote integral without differentiating
the Wiener path. This is pathwise, including the singleton interval. -/
theorem ddpmItoLeftSum_tendsto (hab : a ≤ b)
    (W : VectorPath 0 (ddpmClock a b) ι) (u : Icc a b) :
    Tendsto (ddpmItoLeftSum hab W u) atTop (𝓝 (ddpmBrownianPath hab W u)) := by
  by_cases hu : a < (u : ℝ)
  · have H := (physicalWeightedNoise_tendsto 1 (sub_pos.mpr hu)
      (fun r => physicalSignal hab W (a+r))
      ((continuous_physicalSignal hab W).comp (continuous_const.add continuous_id))).const_smul
        (Real.exp a / Real.sqrt 2)
    have hI : (∫ r in (0:ℝ)..((u:ℝ)-a),
        Real.exp a • (Real.exp r • physicalSignal hab W (a+r))) =
        ∫ v in a..(u:ℝ), Real.exp v • physicalSignal hab W v := by
      simp_rw [smul_smul, ← Real.exp_add]
      have HS := intervalIntegral.integral_comp_add_left
        (fun v => Real.exp v • physicalSignal hab W v) (a:=0) (b:=(u:ℝ)-a) a
      simpa only [add_zero, add_sub_cancel] using HS
    rw [intervalIntegral.integral_smul] at hI
    have he : Real.exp a * Real.exp ((u:ℝ)-a) = Real.exp (u:ℝ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hlimit : (Real.exp a / Real.sqrt 2) •
        (Real.exp (1*((u:ℝ)-a)) • physicalSignal hab W (a+((u:ℝ)-a)) -
          physicalSignal hab W (a+0) -
          (1:ℝ) • ∫ r in (0:ℝ)..((u:ℝ)-a), Real.exp (1*r) • physicalSignal hab W (a+r)) =
        ddpmBrownianPath hab W u := by
      rw [ddpmBrownianPath_formula]
      simp only [one_mul, one_smul, add_sub_cancel, add_zero, physicalSignal_initial]
      rw [div_eq_mul_inv, mul_comm (Real.exp a), mul_smul]
      rw [← hI]
      simp only [smul_sub, smul_smul, he]
    rw [hlimit] at H
    exact H
  · have hue : (u:ℝ)=a := le_antisymm (not_lt.mp hu) u.property.1
    have hU : u = ⟨a, le_rfl, hab⟩ := Subtype.ext hue
    subst u
    have hz : ∀ n, ddpmItoLeftSum hab W ⟨a,le_rfl,hab⟩ n=0 := by
      intro n
      simp [ddpmItoLeftSum, physicalWeightedNoise, dyadicMeshPoint]
    have H := tendsto_const_nhds (x := (0 : EuclideanSpace ℝ ι)) (f := (atTop : Filter ℕ))
    rw [show ddpmItoLeftSum hab W ⟨a,le_rfl,hab⟩ = (fun _ => 0) from funext hz,
      ddpmBrownianPath_initial]
    exact H

end SqrtDiffusion.CurrentMatching.DDPM
