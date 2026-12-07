import Mathlib.Probability.ProductMeasure
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertMeasure
import SqrtDiffusion.Tests.ApproxMoment.KLScore

/-!
# `main_upper_v3` with the forward KL program: the law of the direction arrays of the KL statistic

The direction arrays `G_{j,i}` of the forward KL statistic are the draws of the slots `startCov` (`j = 0`) and `eulerCov (j-1)`
(`j ≥ 1`), slot-major with law `Measure.pi (dirApproxV3KLLaw)`.  The forward KL test lemmas
(`Tests.approxKLExactStatistic_close_except`) are stated for the replica-major product `Tests.klArrayLaw J J_cov =
Measure.pi (fun i => Measure.pi (fun j => stdGaussian))`.  This module proves that the two agree:

`dirKL_seedLaw_map_gauss : (dirApproxV3KLSeedLaw P ι).map (fun f i j => (dirApproxV3KLToSeeds f).gauss i j) = Tests.klArrayLaw J J_cov`.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Algorithm.Execution
universe u

section Transpose

variable (P : DirApproxParams) (ι : Type u) [Fintype ι]

/-- The slot that holds the directions `G_{j,·}`: `startCov` for `j = 0`, `eulerCov (j-1)` otherwise. -/
def dirKLSlotOf : Fin (P.J + 2) → DirApproxV3KLSlot P :=
  Fin.cases .startCov (fun l => .eulerCov l)

variable {P ι}

theorem dirKLSlotOf_injective : Function.Injective (dirKLSlotOf P) := by
  intro a b hab
  revert hab
  refine Fin.cases ?_ (fun l => ?_) a <;> refine Fin.cases ?_ (fun l' => ?_) b <;>
    simp [dirKLSlotOf]

/-- The box `{G | ∀ i j, G_{j,i} ∈ t (i, j)}` as a product set over the slots. -/
def dirKLBox (t : Fin P.Jcov × Fin (P.J + 2) → Set (EuclideanSpace ℝ ι)) :
    (σ : DirApproxV3KLSlot P) → Set (DirApproxV3KLFiber P ι σ)
  | .cache => univ
  | .startCov => {x | ∀ i, x i ∈ t (i, 0)}
  | .eulerCov l => {x | ∀ i, x i ∈ t (i, l.succ)}
  | .node _ _ _ => univ
  | .auxCov _ _ => univ
  | .validation _ _ => univ

theorem dirKL_preimage_box (t : Fin P.Jcov × Fin (P.J + 2) → Set (EuclideanSpace ℝ ι)) :
    (fun f : DirApproxV3KLFlat P ι => fun p : Fin P.Jcov × Fin (P.J + 2) =>
      (dirApproxV3KLToSeeds f).gauss p.1 p.2) ⁻¹' Set.pi univ t = Set.pi univ (dirKLBox t) := by
  ext f
  simp only [mem_preimage, mem_pi, mem_univ, forall_true_left]
  constructor
  · intro h σ
    cases σ with
    | cache => exact mem_univ _
    | startCov => intro i; simpa [dirApproxV3KLToSeeds] using h (i, 0)
    | eulerCov l => intro i; simpa [dirApproxV3KLToSeeds] using h (i, l.succ)
    | node k i j => exact mem_univ _
    | auxCov k p => exact mem_univ _
    | validation i j => exact mem_univ _
  · rintro h ⟨i, j⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa [dirApproxV3KLToSeeds] using h .startCov i
    · simpa [dirApproxV3KLToSeeds] using h (.eulerCov l) i

theorem dirKL_box_measure (t : Fin P.Jcov × Fin (P.J + 2) → Set (EuclideanSpace ℝ ι)) :
    dirApproxV3KLSeedLaw P ι (Set.pi univ (dirKLBox t)) =
      ∏ p : Fin P.Jcov × Fin (P.J + 2), stdGaussian (EuclideanSpace ℝ ι) (t p) := by
  unfold dirApproxV3KLSeedLaw
  rw [Measure.pi_pi]
  have hF0 : dirApproxV3KLLaw P ι .startCov (dirKLBox t .startCov) =
      ∏ i : Fin P.Jcov, stdGaussian (EuclideanSpace ℝ ι) (t (i, 0)) := by
    have : dirKLBox t .startCov = Set.pi univ (fun i : Fin P.Jcov => t (i, 0)) := by
      ext x; simp only [dirKLBox, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left]
    rw [this]
    show dirApproxV3KLGaussProbes ι P.Jcov _ = _
    unfold dirApproxV3KLGaussProbes
    rw [Measure.pi_pi]
  have hFs : ∀ l : Fin (P.J + 1), dirApproxV3KLLaw P ι (.eulerCov l) (dirKLBox t (.eulerCov l)) =
      ∏ i : Fin P.Jcov, stdGaussian (EuclideanSpace ℝ ι) (t (i, l.succ)) := by
    intro l
    have : dirKLBox t (.eulerCov l) = Set.pi univ (fun i : Fin P.Jcov => t (i, l.succ)) := by
      ext x; simp only [dirKLBox, mem_ofPred_eq, Set.mem_pi, mem_univ, forall_true_left]
    rw [this]
    show dirApproxV3KLGaussProbes ι P.Jcov _ = _
    unfold dirApproxV3KLGaussProbes
    rw [Measure.pi_pi]
  have hF : ∀ j : Fin (P.J + 2), dirApproxV3KLLaw P ι (dirKLSlotOf P j) (dirKLBox t (dirKLSlotOf P j)) =
      ∏ i : Fin P.Jcov, stdGaussian (EuclideanSpace ℝ ι) (t (i, j)) := by
    intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · exact hF0
    · exact hFs l
  have hout : ∀ σ ∈ (Finset.univ : Finset (DirApproxV3KLSlot P)),
      σ ∉ Finset.univ.image (dirKLSlotOf P) →
        dirApproxV3KLLaw P ι σ (dirKLBox t σ) = 1 := by
    intro σ _ hσ
    cases σ with
    | cache => simp [dirKLBox, dirApproxV3KLLaw]
    | startCov => exact absurd (Finset.mem_image.2 ⟨0, Finset.mem_univ _, by simp [dirKLSlotOf]⟩) hσ
    | eulerCov l =>
      exact absurd (Finset.mem_image.2 ⟨l.succ, Finset.mem_univ _, by simp [dirKLSlotOf]⟩) hσ
    | node k i j => exact (dirApproxV3KLLaw_prob P ι _).measure_univ
    | auxCov k p => exact (dirApproxV3KLLaw_prob P ι _).measure_univ
    | validation i j => exact (dirApproxV3KLLaw_prob P ι _).measure_univ
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (dirKLSlotOf P))) hout,
    Finset.prod_image (fun a _ b _ h => dirKLSlotOf_injective h)]
  simp only [hF]
  rw [Fintype.prod_prod_type, Finset.prod_comm]

end Transpose

section Law

variable (P : DirApproxParams) (ι : Type u) [Fintype ι]

/-- **The direction arrays of the KL statistic have the replica-major product law.** -/
theorem dirKL_seedLaw_map_gauss :
    (dirApproxV3KLSeedLaw P ι).map (fun f i j => (dirApproxV3KLToSeeds f).gauss i j) =
      Tests.klArrayLaw (ι := ι) P.J P.Jcov := by
  have hmeas : Measurable (fun f : DirApproxV3KLFlat P ι => fun p : Fin P.Jcov × Fin (P.J + 2) =>
      (dirApproxV3KLToSeeds f).gauss p.1 p.2) :=
    measurable_pi_iff.mpr fun p => dirApproxV3KL_measurable_gauss P (F := fun f : DirApproxV3KLFlat P ι => f)
      measurable_id p.1 p.2
  have h1 : (dirApproxV3KLSeedLaw P ι).map (fun f : DirApproxV3KLFlat P ι => fun p : Fin P.Jcov × Fin (P.J + 2) =>
      (dirApproxV3KLToSeeds f).gauss p.1 p.2) =
      Measure.pi (fun _ : Fin P.Jcov × Fin (P.J + 2) => stdGaussian (EuclideanSpace ℝ ι)) := by
    refine (Measure.pi_eq fun t ht => ?_).symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi ht), dirKL_preimage_box, dirKL_box_measure]
  have hQ : Tests.klArrayLaw (ι := ι) P.J P.Jcov =
      (Measure.pi (fun _ : Fin P.Jcov × Fin (P.J + 2) => stdGaussian (EuclideanSpace ℝ ι))).map
        (MeasurableEquiv.curry (Fin P.Jcov) (Fin (P.J + 2)) (EuclideanSpace ℝ ι)) := by
    rw [← Measure.infinitePi_eq_pi, Measure.infinitePi_map_curry (μ := fun _ _ => stdGaussian (EuclideanSpace ℝ ι))]
    simp only [Measure.infinitePi_eq_pi]
  rw [hQ, ← h1, Measure.map_map (MeasurableEquiv.measurable _) hmeas]
  rfl

end Law

end SqrtDiffusion.Algorithm.DirectApprox
