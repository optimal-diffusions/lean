import SqrtDiffusion.Channel.CompactTest
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Uniform second-order Taylor remainders for actual compact C² tests

A scalar-segment FTC identity uses the genuine Fréchet gradient and Hessian.
Compact support supplies global bounds and Hessian uniform continuity, without
any third derivative or moment assumption.
-/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {f : EuclideanSpace ℝ ι → ℝ}

/-- The literal second-order remainder of the actual test. -/
def compactTestTaylorRemainder (f : E → ℝ) (z d : E) : ℝ :=
  f (z+d)-f z-fderiv ℝ f z d-(1/2)*fderiv ℝ (fderiv ℝ f) z d d

omit [Fintype ι] in
@[simp] theorem compactTestTaylorRemainder_zero (f : E → ℝ) (z : E) :
    compactTestTaylorRemainder f z 0 = 0 := by
  simp [compactTestTaylorRemainder]

private theorem hasDerivAt_segment (z d : E) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => z+t • d) d θ := by
  simpa only [one_smul, id_eq] using ((hasDerivAt_id θ).smul_const d).const_add z

private theorem hasDerivAt_compactTest_segment (hf : ContDiff ℝ 2 f)
    (z d : E) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => f (z+t • d)) (fderiv ℝ f (z+θ • d) d) θ :=
  (compactTest_hasFDerivAt (ι := ι) hf _).comp_hasDerivAt θ (hasDerivAt_segment z d θ)

private theorem hasDerivAt_compactTest_segment_gradient (hf : ContDiff ℝ 2 f)
    (z d : E) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (z+t • d) d)
      (fderiv ℝ (fderiv ℝ f) (z+θ • d) d d) θ := by
  have hh := (compactTest_hasFDerivAt_fderiv (ι := ι) hf _).comp_hasDerivAt θ
    (hasDerivAt_segment z d θ)
  simpa using hh.clm_apply (hasDerivAt_const θ d)

/-- The genuine integrable Hessian oscillation represents the exact remainder. -/
theorem compactTestTaylorRemainder_eq_integral (hf : ContDiff ℝ 2 f) (z d : E) :
    compactTestTaylorRemainder f z d =
      ∫ θ in (0:ℝ)..1, (1-θ)*(fderiv ℝ (fderiv ℝ f) (z+θ • d) d d-
        fderiv ℝ (fderiv ℝ f) z d d) := by
  let H₀ := fderiv ℝ (fderiv ℝ f) z d d
  have hd (θ : ℝ) : HasDerivAt
      (fun t : ℝ => f (z+t • d)+(1-t)*fderiv ℝ f (z+t • d) d-(t-t^2/2)*H₀)
      ((1-θ)*(fderiv ℝ (fderiv ℝ f) (z+θ • d) d d-H₀)) θ := by
    have hlin := (hasDerivAt_const θ (1:ℝ)).sub (hasDerivAt_id θ)
    have hpoly := ((hasDerivAt_id θ).sub (((hasDerivAt_id θ).pow 2).div_const 2)).mul_const H₀
    convert ((hasDerivAt_compactTest_segment hf z d θ).add
      (hlin.mul (hasDerivAt_compactTest_segment_gradient hf z d θ))).sub hpoly using 1 <;> first | rfl | (dsimp; ring)
  have hc : Continuous (fun θ : ℝ => (1-θ)*
      (fderiv ℝ (fderiv ℝ f) (z+θ • d) d d-H₀)) := by
    have hh : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      continuous_compactTest_hessian (ι := ι) (f := f) hf
    fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
    (hc.intervalIntegrable (0:ℝ) 1)
  convert he.symm using 1
  simp [compactTestTaylorRemainder, H₀]
  ring

/-- A uniform Hessian oscillation bound gives a genuine quadratic remainder bound. -/
theorem compactTestTaylorRemainder_le_of_hessian_oscillation (hf : ContDiff ℝ 2 f)
    (z d : E) {ε : ℝ} (hε : 0 ≤ ε)
    (hosc : ∀ θ ∈ Icc (0:ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (z+θ • d)-fderiv ℝ (fderiv ℝ f) z‖ ≤ ε) :
    |compactTestTaylorRemainder f z d| ≤ ε*‖d‖^2 := by
  rw [compactTestTaylorRemainder_eq_integral (ι := ι) hf]
  rw [← Real.norm_eq_abs]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0:ℝ)) (b := 1) (C := ε*‖d‖^2)
    (f := fun θ => (1-θ)*(fderiv ℝ (fderiv ℝ f) (z+θ • d) d d-
      fderiv ℝ (fderiv ℝ f) z d d)) (fun θ hθ => ?_)
  · simpa using hi
  have hθ' : θ ∈ Icc (0:ℝ) 1 := by
    constructor
    · simpa using hθ.1.le
    · simpa using hθ.2
  have hfac : |1-θ| ≤ 1 := by rw [abs_of_nonneg (by linarith [hθ'.2])]; linarith [hθ'.1]
  have hq : ‖(fderiv ℝ (fderiv ℝ f) (z+θ • d)-fderiv ℝ (fderiv ℝ f) z) d d‖ ≤ ε*‖d‖^2 := by
    calc _ ≤ ‖(fderiv ℝ (fderiv ℝ f) (z+θ • d)-fderiv ℝ (fderiv ℝ f) z) d‖*‖d‖ :=
           ContinuousLinearMap.le_opNorm _ _
         _ ≤ (‖fderiv ℝ (fderiv ℝ f) (z+θ • d)-fderiv ℝ (fderiv ℝ f) z‖*‖d‖)*‖d‖ := by
           gcongr
           exact ContinuousLinearMap.le_opNorm _ _
         _ ≤ (ε*‖d‖)*‖d‖ := by gcongr; exact hosc θ hθ'
         _ = _ := by ring
  calc _ = |1-θ| *‖(fderiv ℝ (fderiv ℝ f) (z+θ • d)-fderiv ℝ (fderiv ℝ f) z) d d‖ := by
         simp only [norm_mul, Real.norm_eq_abs, sub_apply]
       _ ≤ |1-θ| * (ε*‖d‖^2) := mul_le_mul_of_nonneg_left hq (abs_nonneg _)
       _ ≤ 1*(ε*‖d‖^2) := mul_le_mul_of_nonneg_right hfac (mul_nonneg hε (sq_nonneg _))
       _ = _ := one_mul _

/-- Compact C² regularity provides one global quadratic remainder bound. -/
theorem compactTestTaylorRemainder_global_bound (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z d : E, |compactTestTaylorRemainder f z d| ≤ K*‖d‖^2 := by
  obtain ⟨C₀,C₁,C₂,_,_,h₂,_,_,hb⟩ := compactTest_bounds (ι := ι) hf hc
  refine ⟨2*C₂,by positivity,?_⟩
  intro z d
  apply compactTestTaylorRemainder_le_of_hessian_oscillation hf z d (by positivity)
  intro θ _
  exact (norm_sub_le (fderiv ℝ (fderiv ℝ f) (z+θ • d))
    (fderiv ℝ (fderiv ℝ f) z)).trans (by linarith [hb (z+θ • d),hb z])

/-- The actual Hessian is globally uniformly continuous from compact C² data. -/
theorem uniformContinuous_compactTest_hessian (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) : UniformContinuous (fderiv ℝ (fderiv ℝ f)) :=
  (compactTest_derivatives_support hc).2.uniformContinuous_of_continuous
    (continuous_compactTest_hessian (ι := ι) hf)

/-- Uniform small-increment control needs no third derivative or random modulus. -/
theorem compactTestTaylorRemainder_small_increment (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z d : E, ‖d‖ ≤ δ →
      |compactTestTaylorRemainder f z d| ≤ ε*‖d‖^2 := by
  obtain ⟨δ,hδ,hbound⟩ := (Metric.uniformContinuous_iff_le
    (f := fderiv ℝ (fderiv ℝ f))).mp
      (uniformContinuous_compactTest_hessian (ι := ι) hf hc) ε hε
  refine ⟨δ,hδ,?_⟩
  intro z d hd
  apply compactTestTaylorRemainder_le_of_hessian_oscillation hf z d hε.le
  intro θ hθ
  have hdist : dist (z+θ • d) z ≤ δ := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg d) hθ.2).trans hd
  have hb : dist (fderiv ℝ (fderiv ℝ f) (z+θ • d))
      (fderiv ℝ (fderiv ℝ f) z) ≤ ε := hbound hdist
  rwa [dist_eq_norm (fderiv ℝ (fderiv ℝ f) (z+θ • d))
    (fderiv ℝ (fderiv ℝ f) z)] at hb

/-- Joint continuity gives the genuine measurability used by finite-mesh consumers. -/
theorem continuous_compactTestTaylorRemainder (hf : ContDiff ℝ 2 f) :
    Continuous (fun p : E × E => compactTestTaylorRemainder f p.1 p.2) := by
  have h₀ := hf.continuous
  have h₁ := continuous_compactTest_fderiv (ι := ι) hf
  have h₂ := continuous_compactTest_hessian (ι := ι) hf
  unfold compactTestTaylorRemainder
  fun_prop

/-- The coordinate trace is the existing actual Laplacian, including empty dimension. -/
theorem compactTest_hessian_trace (f : E → ℝ) (z : E) :
    (∑ i, fderiv ℝ (fderiv ℝ f) z (EuclideanSpace.basisFun ι ℝ i)
      (EuclideanSpace.basisFun ι ℝ i)) = compactTestLaplacian f z := rfl

end SqrtDiffusion.Channel
