import DiffusionLower.Revision20261203.PreprocessingWrappedNativeHeatSmooth
import DiffusionLower.Revision20261203.PreprocessingWrappedActualOneRead
import DiffusionLower.Revision20261203.PreprocessingWrappedNativeTarget

/-! Joint smoothness of the literal clipped field at all positive
variances, despite the nonsmooth clean hard competition gate. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal ContDiff BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 3600000
variable {r m k : ℕ} {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable [∀ i : I, Nonempty {j : I // j≠i}]

def wrappedPrivateClippedField (c : I → Euc r) (n : Fin k → ℕ) (ell v T eps : ℝ)
    (seen : Finset I) (p : I → WrappedPrivateBook m n) : Field (r+m) :=
  wrappedClippedOracle (wrappedPrivatePublicScore c v) c
    (wrappedActualManuscriptGate c (fun i => (p i).2.1)) (fun i => n (p i).1)
    (fun i => (p i).2.2) ell v T eps seen

omit [Nonempty I] in
theorem wrapped_private_clipped_field_matches_oracle (c : I → Euc r) (n : Fin k → ℕ) (ell v T eps : ℝ)
    (seen : Finset I) (p : I → WrappedPrivateBook m n) (q : WrappedPhysicalQuery r m) :
    wrappedPrivateClippedField c n ell v T eps seen p q.1.1 q.2 =
      wrappedPrivateBookOracle c n ell v T eps seen p q := rfl

theorem wrapped_actual_private_clipped_joint_smooth (c : I → Euc r)
    (n : Fin k → ℕ) (hn : ∀ i,0<n i) {ell v : ℝ} (hl : 0<ell) (hv : 0<v)
    (T eps : ℝ) (seen : Finset I) (p : I → WrappedPrivateBook m n) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Euc (r+m) =>
      wrappedPrivateClippedField c n ell v T eps seen p q.1 q.2) (positiveTime (r+m)) := by
  let V := positiveTime (r+m)
  let B := physicalShiftGaussian v (0:Euc m)
  let _ : IsProbabilityMeasure B := physicalShiftGaussian_probability hv _
  let ref := wrappedGatedAmbientPrior c (fun _ _ => 0) (fun _ => B) B
  let _ : IsProbabilityMeasure ref := wrappedGatedAmbientPrior_probability c (fun _ _ => 0)
    (fun _ => measurable_const) (fun _ _ => by norm_num) (fun _ => B) (fun _ => inferInstance) B
  let A := wrappedActualManuscriptGate c (fun i => (p i).2.1)
  let U := fun i => (p i).2.2
  let N := fun i => n (p i).1
  let cloud := fun i => periodicPayload (wrappedPhaseCloud (U i)) ell v
  have hCloud (i : I) : IsProbabilityMeasure (cloud i) := wrapped_cloud_probability hl hv (hn (p i).1) (U i)
  let prior := fun i => wrappedGatedAmbientPrior c (wrappedSingleLabelGate A i) cloud B
  have hA : ∀ i, Measurable (A i) := wrapped_actual_manuscript_gate_measurable c _
  have hB : ∀ i y,A i y∈Icc 0 1 := wrapped_actual_manuscript_gate_range c _
  let _ (i : I) : IsProbabilityMeasure (prior i) := by
    apply wrappedGatedAmbientPrior_probability c _ _ _ cloud hCloud B
    · intro j
      by_cases h : j=i <;> simp [wrappedSingleLabelGate,h,hA,measurable_const]
    · intro j y
      by_cases h : j=i <;> simp [wrappedSingleLabelGate,h,hB]
  let Q := ℝ × Euc (r+m)
  let exactFn := fun q : Q => exactScore ref q.1 q.2
  let corr := fun i (q : Q) => wrappedSingleLabelCorrection c A N U ell v q.1 q.2 i
  have hRef : ContDiffOn ℝ ∞ exactFn V := wrapped_true_exact_score_joint_smooth ref
  have hCorr (i : I) : ContDiffOn ℝ ∞ (corr i) V := by
    have H := (wrapped_true_exact_score_joint_smooth (prior i)).sub hRef
    refine H.congr (fun q hq => ?_)
    have ht : 0<q.1 := hq
    have W := wrapped_single_label_actual_correction c A hA hB N (fun i => hn (p i).1)
      U hl hv ht q.2 i
    have hRef' : wrappedGatedAmbientPrior c (fun _ _ => 0) cloud B=ref := by
      unfold ref wrappedGatedAmbientPrior
      apply Finset.sum_congr rfl
      intro j _
      simp [wrappedGatedLabelPayload]
    change corr i q = exactScore (prior i) q.1 q.2 -
      exactScore (wrappedGatedAmbientPrior c (fun _ _ => 0) cloud B) q.1 q.2 at W
    rw [hRef'] at W
    exact W
  let z := fun q : Q => (physicalBlockSplit r m q.2).1
  let t := fun q : Q => q.1
  have ht : ContDiffOn ℝ ∞ t V := contDiffOn_fst
  have hz : ContDiffOn ℝ ∞ z V := by
    let f := (ContinuousLinearMap.fst ℝ (Euc r) (Euc m)).comp
      (physicalBlockSplit r m).toContinuousLinearMap
    exact f.contDiff.contDiffOn.comp contDiffOn_snd (mapsTo_univ ..)
  have hPost (i : I) : ContDiffOn ℝ ∞ (fun q : Q => wrappedPublicLabelPosterior c (z q) (t q) i) V := by
    let g := fun i (q : Q) => (1+t q,z q-c i)
    have Hg (i : I) : ContDiffOn ℝ ∞ (g i) V :=
      (contDiffOn_const.add ht).prodMk (hz.sub contDiffOn_const)
    have hPos (i : I) : MapsTo (g i) V (positiveTime r) := by
      intro q hq
      have hp : 0<q.1 := hq
      change 0<1+q.1
      linarith
    let w := fun i (q : Q) => gaussianKernel r (1+t q) (z q-c i)
    have hw (i : I) : ContDiffOn ℝ ∞ (w i) V := (contDiffOn_gaussianKernel r).comp (Hg i) (hPos i)
    change ContDiffOn ℝ ∞ (fun q : Q => w i q/(∑ j,w j q)) V
    refine (hw i).div (ContDiffOn.sum (fun j _ => hw j)) ?_
    intro q hq
    exact (Finset.sum_pos (fun j _ => gaussianKernel_pos
      (by have H : 0<q.1 := hq; unfold t; linarith) _)
      Finset.univ_nonempty).ne'
  change ContDiffOn ℝ ∞ (fun q : Q => exactFn q + wrappedTimeGate T (t q) •
    ∑ i∈seen, wrappedResponsibilityGate (wrappedPublicLabelPosterior c (z q) (t q) i) •
      wrappedScoreClip (t q) eps (corr i q)) V
  have hTime : ContDiffOn ℝ ∞ (fun q : Q => wrappedTimeGate T (t q)) V := by
    unfold wrappedTimeGate
    exact (Dense.contDiff_cutoff.contDiffOn.comp
      (contDiffOn_const.mul ht) (mapsTo_univ ..)).mul
      (Dense.contDiff_cutoff.contDiffOn.comp (contDiffOn_const.sub
        (show ContDiffOn ℝ ∞ (fun q : Q => t q/T) V from by
          simp_rw [div_eq_mul_inv]
          exact ht.mul contDiffOn_const)) (mapsTo_univ ..))
  let W := fun i (q : Q) => wrappedResponsibilityGate (wrappedPublicLabelPosterior c (z q) (t q) i)
  let Uc := fun i (q : Q) => wrappedScoreClip (t q) eps (corr i q)
  have hW (i : I) : ContDiffOn ℝ ∞ (W i) V := by
    unfold W wrappedResponsibilityGate
    exact Dense.contDiff_cutoff.contDiffOn.comp
        ((contDiffOn_const.mul (hPost i)).sub contDiffOn_const) (mapsTo_univ ..)
  have hUc (i : I) : ContDiffOn ℝ ∞ (Uc i) V := by
    let b := fun q : Q => (16*(t q*‖corr i q‖^2/eps^2)+2)/3
    have hb : ContDiffOn ℝ ∞ b V := by
      unfold b
      simp_rw [div_eq_mul_inv]
      have hNorm : ContDiffOn ℝ ∞ (fun q : Q => ‖corr i q‖^2) V :=
        (hCorr i).norm_sq (𝕜:=ℝ)
      exact ((contDiffOn_const.mul ((ht.mul hNorm).mul contDiffOn_const)).add
         contDiffOn_const).mul contDiffOn_const
    exact (Dense.contDiff_cutoff.contDiffOn.comp hb (mapsTo_univ ..)).smul (hCorr i)
  have hSum : ContDiffOn ℝ ∞ (fun q : Q => ∑ i ∈ seen, W i q • Uc i q) V :=
    ContDiffOn.sum (fun i _ => (hW i).smul (hUc i))
  exact hRef.add (hTime.smul hSum)

end
end DiffusionLower.Revision20261203
