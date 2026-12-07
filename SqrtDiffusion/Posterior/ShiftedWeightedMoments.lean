import SqrtDiffusion.Posterior.InterpolationCovariance

/-! # Genuine weighted moments after a constant shift

Absolute density mass and absolute-weighted coordinate products suffice over an
arbitrary measure. No probability-measure or unweighted moment hypothesis is used.
-/
noncomputable section
open MeasureTheory
namespace SqrtDiffusion.Posterior
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω}

omit [Fintype ι] in
/-- Genuine complex first and second moments give genuine centered entries. -/
theorem integrable_complex_centered_second_of_moments
    (H : Ω → ℂ) (Y : Ω → EuclideanSpace ℝ ι)
    (hH : Integrable H μ)
    (hfirst : ∀ i, Integrable (fun x => H x * (Y x i : ℂ)) μ)
    (hsecond : ∀ i j, Integrable (fun x => H x * (Y x i * Y x j : ℝ)) μ)
    (i j : ι) :
    Integrable (fun x => H x *
      ((Y x i : ℂ) - complexWeightedMean μ H Y i) *
      ((Y x j : ℂ) - complexWeightedMean μ H Y j)) μ := by
  let mi := complexWeightedMean μ H Y i
  let mj := complexWeightedMean μ H Y j
  have hi := ((hsecond i j).sub ((hfirst j).const_mul mi) |>.sub
    ((hfirst i).const_mul mj)).add (hH.const_mul (mi * mj))
  exact hi.congr (Filter.Eventually.of_forall fun x => by
    change ((H x * ((Y x i * Y x j : ℝ) : ℂ) - mi * (H x * (Y x j : ℂ))) -
      mj * (H x * (Y x i : ℂ))) + (mi * mj) * H x =
        H x * ((Y x i : ℂ) - mi) * ((Y x j : ℂ) - mj)
    rw [Complex.ofReal_mul]
    ring)

/-- Absolute weighted moments imply all genuine moments after any real constant shift. -/
theorem complex_weighted_moments_add_const
    (H : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (hH : Measurable H) (hU : Measurable U)
    (hHabs : Integrable (fun x => ‖H x‖) μ)
    (habssecond : ∀ i j, Integrable (fun x => ‖H x‖ * (U x i * U x j)) μ)
    (m : EuclideanSpace ℝ ι) :
    (∀ i, Integrable (fun x => H x * ((U x + m) i : ℂ)) μ) ∧
    (∀ i j, Integrable (fun x => H x * ((U x + m) i * (U x + m) j : ℝ)) μ) ∧
    (∀ i j, Integrable (fun x => H x *
      (((U x + m) i : ℂ) - complexWeightedMean μ H (fun x => U x + m) i) *
      (((U x + m) j : ℂ) - complexWeightedMean μ H (fun x => U x + m) j)) μ) ∧
    (∀ i j, Integrable (fun x => ‖H x‖ * ((U x + m) i * (U x + m) j)) μ) := by
  have hUcoord (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hU
  have hHint : Integrable H μ := (integrable_norm_iff hH.aestronglyMeasurable).mp hHabs
  have habsfirst (i : ι) : Integrable (fun x => ‖H x‖ * U x i) μ := by
    apply integrable_weighted_first_of_second (fun x => ‖H x‖) (fun x => U x i)
      hH.norm (hUcoord i) hHabs
    · simpa only [pow_two] using habssecond i i
    · exact Filter.Eventually.of_forall fun x => norm_nonneg _
  have hshiftsecond (i j : ι) :
      Integrable (fun x => ‖H x‖ * ((U x + m) i * (U x + m) j)) μ := by
    have hi := (((habssecond i j).add ((habsfirst i).mul_const (m j))).add
      ((habsfirst j).mul_const (m i))).add (hHabs.mul_const (m i * m j))
    exact hi.congr (Filter.Eventually.of_forall fun x => by
      simp only [Pi.add_apply, PiLp.add_apply]
      ring)
  have hshiftcoord (i : ι) : Measurable (fun x => (U x + m) i) := by
    simpa only [PiLp.add_apply] using (hUcoord i).add_const (m i)
  have hfirst := integrable_complex_weighted_first_of_second H (fun x => U x + m)
    hH hshiftcoord hHabs hshiftsecond
  have hsecond (i j : ι) := integrable_complex_coordinate_product_of_abs H
    (fun x => U x + m) i j hH hshiftcoord (hshiftsecond i j)
  exact ⟨hfirst, hsecond,
    integrable_complex_centered_second_of_moments H (fun x => U x + m)
      hHint hfirst hsecond, hshiftsecond⟩

/-- Mass-one complex centered covariance is unchanged by any real constant shift. -/
theorem complexCenteredSecondMoment_add_const_of_abs_moments
    (H : Ω → ℂ) (U : Ω → EuclideanSpace ℝ ι)
    (hH : Measurable H) (hU : Measurable U)
    (hHabs : Integrable (fun x => ‖H x‖) μ)
    (habssecond : ∀ i j, Integrable (fun x => ‖H x‖ * (U x i * U x j)) μ)
    (hnorm : (∫ x, H x ∂μ) = 1) (m : EuclideanSpace ℝ ι) :
    complexCenteredSecondMoment μ H (fun x => U x + m) =
      complexCenteredSecondMoment μ H U := by
  have hUcoord (i : ι) : Measurable (fun x => U x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hU
  have hHint : Integrable H μ := (integrable_norm_iff hH.aestronglyMeasurable).mp hHabs
  have hfirst := integrable_complex_weighted_first_of_second H U hH hUcoord hHabs habssecond
  simpa only [sub_neg_eq_add] using
    complexCenteredSecondMoment_sub_const H U (-m) hHint hfirst hnorm

end SqrtDiffusion.Posterior
