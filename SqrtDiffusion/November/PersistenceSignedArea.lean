import SqrtDiffusion.November.PersistenceJacobianCancellation

open MeasureTheory ProbabilityTheory Real Set SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def transportGaussianDensity (x : E) : ℝ≥0∞ :=
  ENNReal.ofReal (((sqrt (2*Real.pi))⁻¹)^Fintype.card ι*exp (-‖x‖^2/2))

theorem transportGaussianDensity_total : ∫⁻ x : E,transportGaussianDensity x=1 := by
  have eq := congrArg (fun μ : Measure E => μ univ) (stdGaussian_eq_withDensity ι)
  simpa [transportGaussianDensity,withDensity_apply] using eq.symm

/-- Area formula for a signed shift under the original Gaussian noise.
Only injectivity and derivatives *on the retained set* are needed. -/
theorem persistence_signed_gaussian_area (S : Set E) (hS : MeasurableSet S)
    (v : E→E) (J : E→E→L[ℝ]E) (k : ℝ) (mv : Measurable v)
    (md : Measurable (fun x => (J x).toLinearMap.det))
    (der : ∀ x∈S,HasFDerivWithinAt (fun y => y-k • v y) (J x) S x)
    (inj : S.InjOn (fun x => x-k • v x)) :
    (∫⁻ x in S,ENNReal.ofReal (exp (k*⟪x,v x⟫_ℝ-k^2*‖v x‖^2/2)*|(J x).toLinearMap.det|)
      ∂stdGaussian E)≤1 := by
  let T := fun x => x-k • v x
  let P := fun x : E => exp (k*⟪x,v x⟫_ℝ-k^2*‖v x‖^2/2)
  have mP : Measurable P := by dsimp [P];fun_prop
  have ident x : transportGaussianDensity x*ENNReal.ofReal (P x*|(J x).toLinearMap.det|)=
      ENNReal.ofReal |(J x).toLinearMap.det| * transportGaussianDensity (T x) := by
    let c := ((sqrt (2*Real.pi))⁻¹)^Fintype.card ι
    have c0 : 0≤c := by dsimp [c];positivity
    have sq : -‖T x‖^2/2= -‖x‖^2/2+(k*⟪x,v x⟫_ℝ-k^2*‖v x‖^2/2) := by
      dsimp [T];rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
    change ENNReal.ofReal (c*exp _)*ENNReal.ofReal (P x*_) = _*ENNReal.ofReal (c*exp _)
    rw [←ENNReal.ofReal_mul (mul_nonneg c0 (exp_pos _).le),←ENNReal.ofReal_mul (abs_nonneg _),sq,exp_add]
    dsimp [P];ring_nf
  rw [stdGaussian_eq_withDensity,setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop)
    (show Measurable (fun x => ENNReal.ofReal (P x*|(J x).toLinearMap.det|)) from (mP.mul (continuous_abs.measurable.comp md)).ennreal_ofReal) hS]
  change (∫⁻ x in S, transportGaussianDensity x*ENNReal.ofReal (P x*|(J x).toLinearMap.det|))≤1
  simp_rw [ident]
  rw [←lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS der inj transportGaussianDensity]
  exact (setLIntegral_le_lintegral _ _).trans_eq transportGaussianDensity_total

/-- Exact logarithmic completion of the square and the remainder after
the divergence cancellation. sign is represented in v and its derivative D. -/
theorem persistence_signed_point (g v : E) (D : E→L[ℝ]E) (k q : ℝ) (small : ‖(-k) • D‖≤1/2) :
    let J := ContinuousLinearMap.id ℝ E+(-k) • D
    exp (k*(⟪g,v⟫_ℝ-operatorTrace D+q))≤
      (exp (k*⟪g,v⟫_ℝ-k^2*‖v‖^2/2)*|J.toLinearMap.det|)*
        exp (k*q+k^2*‖v‖^2/2+2*transportHS ((-k) • D)) := by
  intro J
  obtain ⟨nz,rem⟩ := transport_log_jacobian ((-k) • D) small
  change operatorTrace ((-k) • D)-log |J.toLinearMap.det|≤_ at rem
  rw [map_smul,smul_eq_mul] at rem
  have jp : 0 < |J.toLinearMap.det| := abs_pos.mpr nz
  nth_rw 1 [←exp_log jp]
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith
end SqrtDiffusion.November
