import DiffusionLower.CurrentManuscript.WrappedTargetTwoLedger
import DiffusionLower.CurrentManuscript.SmoothingSemigroup
import DiffusionLower.Revision20261203.PreprocessingWrappedNativeTarget

/-! Universal variance-two target recognition for the actual private-book instances. -/

noncomputable section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators
namespace DiffusionLower.CurrentManuscript
open Revision20261203
set_option maxHeartbeats 1800000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

theorem current_wrapped_private_target_mass_two (c : I → Euc r) (n : Fin k → ℕ) (hn : ∀ l,0<n l)
    {ell v a lo : ℝ} (hl : 0<ell) (hv : 0<v) (ha : 0<a)
    (hSep : ∀ i j,i≠j→a≤‖c i-c j‖^2) (hlo : 1≤lo)
    (p : I → WrappedPrivateBook m n) (hV : ∀ i, lo≤(p i).2.1) (seen : Finset I) :
    let L : ℝ≥0∞ := Fintype.card I
    let b₀ := ENNReal.ofReal ((Fintype.card I:ℝ)*exp (-a/96))
    let b₁ := L*ENNReal.ofReal (exp (-(lo-1)^2/2))
    let q := ENNReal.ofReal (1-(2/exp 1)^((m:ℝ)/2))
    ((L⁻¹)*(Finset.univ \ seen).card)*((1/2)*((1-b₀)-b₁)*q) ≤
      smoothed (wrappedPrivateTruePrior c n ell v p) 2
        {x | wrappedPrivateUnseenTest c n ell (2*sqrt m) seen p x} := by
  intro L b₀ b₁ q
  let n' := fun i => n (p i).1
  let U := fun i => (p i).2.2
  let A := fun i => wrappedPrivateActualGate c n i (p i)
  have hA (i : I) : Measurable (A i) := (wrappedPrivateActualGate_measurable c n i).comp measurable_prodMk_left
  have hB : ∀ i y,A i y∈Icc 0 1 := fun _ _ => wrappedCloudActivation_properties.2.2.2.1 _
  have hLabel (i : I) : (1/2)*((1-b₀)-b₁)≤smoothed
      ((physicalShiftGaussian 1 (c i)).withDensity (fun y => ENNReal.ofReal (A i y/2))) 2
      {z | isolatedLabel c z i} := by
    have W := current_wrapped_isolated_label_and_cloud_mass_two c i ha (fun j hj => hSep j i hj)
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
  exact current_wrapped_gated_target_unseen_mass_two c A hA hB n' (fun i => hn (p i).1) U hl hv
    (Finset.univ \ seen) (fun i _ => hLabel i) (current_wrapped_noise_two_mass m)


end DiffusionLower.CurrentManuscript
