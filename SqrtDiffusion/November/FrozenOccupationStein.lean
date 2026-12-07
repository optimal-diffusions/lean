import SqrtDiffusion.November.PhysicalSpatialStein

open MeasureTheory Filter Real
open scoped InnerProductSpace Topology NNReal
noncomputable section
namespace SqrtDiffusion.November
open SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The Stein vector A=Eν[ζU] uses the sealed channel's fluctuation and
centered score. The coordinate projection commutes with the actual integral. -/
def posteriorSteinVector (prior : Measure E) [IsFiniteMeasure prior] (u : ℝ) (z : E) : E :=
  ∫ x, posteriorTimeScore prior u z x • posteriorFluctuation prior u z x ∂posterior prior u z

theorem posteriorSteinCoordinate_eq_inner (prior : Measure E) [IsProbabilityMeasure prior]
    (u : ℝ) (z v : E) : posteriorSteinCoordinate prior u z v = ⟪v,posteriorSteinVector prior u z⟫_ℝ := by
  let U := posteriorFluctuation prior u z
  let ζ := posteriorTimeScore prior u z
  have hU : MemLp U 2 (posterior prior u z) := memLp_posteriorFluctuation prior u z 2
  have h : Integrable (fun x ↦ ζ x • U x) (posterior prior u z) :=
    ((memLp_posteriorTimeScore prior u z).smul hU :
      MemLp _ 1 _).integrable le_rfl
  have eq := (innerSL ℝ v).integral_comp_comm h
  simpa only [posteriorSteinCoordinate,posteriorSteinVector,innerSL_apply_apply,real_inner_smul_right,
    mul_comm,ζ,U] using eq

/-- The appendix's scaled spatial Stein identity at a deterministic time
under the product of frozen reverse noise and the true channel marginal.
The only joint L¹ input is the scaled cross term. At b=0 the reverse
spatial derivative and slice Lipschitz hypotheses are vacuous. -/
theorem frozen_occupation_scaled_stein {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (prior : Measure E) [IsProbabilityMeasure prior]
    (h₂ : MemLp id 2 prior) (u rate q b : ℝ) (S : Ω → E → ℝ) (w : Ω → E → E)
    (mS : Measurable (Function.uncurry S)) :
    let e := EuclideanSpace.basisFun ι ℝ
    let Q := outputLaw prior u
    let μ := P.prod Q
    let φ := fun p : Ω × E ↦ exp (min (rate*S p.1 p.2) (2*q))
    let slope := fun p : Ω × E ↦ if rate*S p.1 p.2 < 2*q then rate*exp (rate*S p.1 p.2) else 0
    let X := fun p : Ω × E ↦ (b^2*slope p)*⟪w p.1 p.2,posteriorSteinVector prior u p.2⟫_ℝ
    (b ≠ 0 → ∀ᵐ ω ∂P, ∃ L, LipschitzWith L (fun z ↦ b^2*φ (ω,z))) →
    (b ≠ 0 → ∀ᵐ ω ∂P, ∀ᵐ z ∂Q, ∀ i,
      HasLineDerivAt ℝ (S ω) ⟪w ω z,e i⟫_ℝ z (e i)) →
    Integrable X μ →
    b^2*(∫ p, φ p*covarianceEnergy prior u p.2 ∂μ) =
      b^2*(∫ p, φ p*(posteriorFisherInformation prior u p.2-
        operatorTrace (posteriorCovariance prior u p.2)) ∂μ) - (∫ p, X p ∂μ) := by
  classical
  intro e Q μ φ slope X hW hS iX
  by_cases bz : b = 0
  · subst b; simp [X]
  let Y := fun p : Ω × E ↦ φ p*covarianceEnergy prior u p.2
  let V := fun p : Ω × E ↦ φ p*(posteriorFisherInformation prior u p.2-operatorTrace (posteriorCovariance prior u p.2))
  have bounded {f : E → ℝ} (h : Integrable f Q) : Integrable (fun p : Ω × E ↦ φ p*f p.2) μ := by
    have mp : Measurable φ := ((measurable_const.mul mS).min measurable_const).exp
    apply (h.comp_snd P).bdd_mul mp.aestronglyMeasurable
    exact ae_of_all _ fun p ↦ by
      change ‖exp _‖ ≤ exp (2*q)
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (min_le_right _ _)
  have iY : Integrable Y μ := bounded (integrable_covarianceEnergy prior u)
  have iV : Integrable V μ := bounded ((integrable_posteriorFisherInformation prior u).sub
    (integrable_trace_posteriorCovariance prior u))
  have row : ∀ᵐ ω ∂P, (∫ z, b^2*Y (ω,z) ∂Q) = (∫ z, b^2*V (ω,z) ∂Q)-(∫ z, X (ω,z) ∂Q) := by
    filter_upwards [hW bz,hS bz] with ω hl hd
    obtain ⟨L,hl⟩ := hl
    have H := physical_spatial_stein prior h₂ u (fun z ↦ b^2*φ (ω,z)) hl (B := b^2*exp (2*q)) (fun z ↦ by
      rw [norm_mul,Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (min_le_right _ _)) (sq_nonneg _))
    have xc : (∫ z, ∑ i, lineDeriv ℝ (fun z ↦ b^2*φ (ω,z)) z (e i)*posteriorSteinCoordinate prior u z (e i) ∂Q)
        = ∫ z, X (ω,z) ∂Q := by
      apply integral_congr_ae
      filter_upwards [hd] with z hz
      have one i : lineDeriv ℝ (fun z ↦ b^2*φ (ω,z)) z (e i)*posteriorSteinCoordinate prior u z (e i) =
          (b^2*slope (ω,z))*(⟪w ω z,e i⟫_ℝ*⟪e i,posteriorSteinVector prior u z⟫_ℝ) := by
        rw [show lineDeriv ℝ (fun z ↦ b^2*φ (ω,z)) z (e i) = _ from
          scaled_clipped_lineDeriv (S ω) rate q b z (e i) (hz i),posteriorSteinCoordinate_eq_inner]
        dsimp [slope]; split <;> ring
      simp_rw [one,←Finset.mul_sum,e.sum_inner_mul_inner]
      rfl
    dsimp only at H
    rw [←xc]
    simpa only [Y,V,mul_assoc] using H
  have h := integral_congr_ae row
  have R1 := (iV.const_mul (b^2)).integral_prod_left
  rw [integral_sub R1 iX.integral_prod_left] at h
  have swap (f : Ω × E → ℝ) (hf : Integrable f μ) :
      (∫ ω, ∫ z, b^2*f (ω,z) ∂Q ∂P) = b^2*(∫ p, f p ∂μ) := by
    rw [←integral_prod (fun p ↦ b^2*f p) (hf.const_mul _),integral_const_mul]
  rw [swap Y iY,swap V iV,← integral_prod X iX] at h
  exact h

end SqrtDiffusion.November
