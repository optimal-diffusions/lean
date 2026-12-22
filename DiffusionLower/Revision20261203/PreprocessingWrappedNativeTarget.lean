import DiffusionLower.Revision20261203.PreprocessingWrappedNativeDataset
import DiffusionLower.Revision20261203.PreprocessingWrappedBookRecognition

/-! Uniform actual target mass for every allowed book instance and
every realized exposed set, at variance one. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3600000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

def wrappedPrivateTruePrior (c : I → Euc r) (n : Fin k → ℕ) (ell v : ℝ)
    (p : I → WrappedPrivateBook m n) : Measure (Euc (r+m)) :=
  wrappedGatedAmbientPrior c (fun i => wrappedPrivateActualGate c n i (p i))
    (fun i => wrappedPrivateActualCloud n ell v (p i)) (physicalShiftGaussian v 0)

theorem wrapped_private_true_prior_probability (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ l,0<n l)
    {ell v : ℝ} (hl : 0<ell) (hv : 0<v) (p : I → WrappedPrivateBook m n) :
    IsProbabilityMeasure (wrappedPrivateTruePrior c n ell v p) := by
  let base := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure base := physicalShiftGaussian_probability hv _
  exact wrappedGatedAmbientPrior_probability c (fun i => wrappedPrivateActualGate c n i (p i))
    (fun i => (wrappedPrivateActualGate_measurable c n i).comp measurable_prodMk_left)
    (fun _ _ => wrappedCloudActivation_properties.2.2.2.1 _)
    (fun i => wrappedPrivateActualCloud n ell v (p i))
    (fun i => wrapped_cloud_probability hl hv (hn (p i).1) (p i).2.2) base

theorem wrapped_private_true_target_mass (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ l,0<n l)
    {ell v a lo : ℝ} (hl : 0<ell) (hv : 0<v) (ha : 0<a)
    (hSep : ∀ i j,i≠j→a≤‖c i-c j‖^2) (hlo : 1≤lo)
    (p : I → WrappedPrivateBook m n) (hV : ∀ i, lo≤(p i).2.1) (seen : Finset I) :
    let L : ℝ≥0∞ := Fintype.card I
    let b₀ := ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-a/64))
    let b₁ := L*ENNReal.ofReal (exp (-(lo-1)^2/2))
    let q := ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2))
    ((L⁻¹)*(Finset.univ \ seen).card)*((1/2)*((1-b₀)-b₁)*q) ≤
      smoothed (wrappedPrivateTruePrior c n ell v p) 1
        {x | wrappedPrivateUnseenTest c n ell (2*sqrt m) seen p x} := by
  intro L b₀ b₁ q
  let n' := fun i => n (p i).1
  let U := fun i => (p i).2.2
  let A := fun i => wrappedPrivateActualGate c n i (p i)
  have hA (i : I) : Measurable (A i) := (wrappedPrivateActualGate_measurable c n i).comp measurable_prodMk_left
  have hB : ∀ i y,A i y∈Icc 0 1 := fun _ _ => wrappedCloudActivation_properties.2.2.2.1 _
  have hLabel (i : I) : (1/2)*((1-b₀)-b₁)≤smoothed
      ((physicalShiftGaussian 1 (c i)).withDensity (fun y => ENNReal.ofReal (A i y/2))) 1
      {z | isolatedLabel c z i} := by
    have W := actual_wrapped_isolated_label_and_cloud_mass c i ha (fun j hj => hSep j i hj)
      (hlo.trans (hV i)) wrappedCloudActivation wrappedCloudActivation_properties.1
      wrappedCloudActivation_properties.2.2.1
    have hS : (lo-1)^2≤((p i).2.1-1)^2 :=
      (sq_le_sq₀ (by linarith) (by linarith [hV i])).2 (by linarith [hV i])
    have hS' := mul_le_mul' (le_rfl : L≤L)
      (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith only [hS] :
        -((p i).2.1-1)^2/2≤-(lo-1)^2/2)))
    refine (mul_le_mul' (le_rfl : (1/2:ℝ≥0∞)≤_) (tsub_le_tsub_left hS' (1-b₀))).trans ?_
    exact W
  have hTest : wrappedUnseenPeriodicTest c n' U ell (2*sqrt m) (Finset.univ \ seen)=
      {x | wrappedPrivateUnseenTest c n ell (2*sqrt m) seen p x} := by
    ext x
    unfold wrappedUnseenPeriodicTest wrappedPrivateUnseenTest
    simp only [labeledFreshRecognition,mem_preimage,mem_iUnion,Finset.mem_sdiff,Finset.mem_univ,
      true_and,mem_prod,mem_ofPred_eq,wrappedPrivatePeriodicHit,U,exists_prop]
  rw [←hTest]
  exact wrapped_gated_target_unseen_recognition_mass c A hA hB n' (fun i => hn (p i).1) U hl hv
    (Finset.univ \ seen) (fun i _ => hLabel i) (actual_wrapped_radius_two_sqrt_gaussian_mass m)

end
end DiffusionLower.Revision20261203
