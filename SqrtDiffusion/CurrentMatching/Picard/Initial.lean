import SqrtDiffusion.Predictor.NovemberStartingCapsGoodSet
import SqrtDiffusion.Predictor.NovemberRetainedStart

/-! Literal initial set and chronological indexing for the complex Picard
lemmas. No Picard test is imposed on the initial set itself. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Posterior
namespace SqrtDiffusion.CurrentMatching.Picard
open SqrtDiffusion.Predictor.NovemberCausal
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def goodStartingSet (s D : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | SqrtDiffusion.Channel.posteriorThetaExponentialMoment prior s z≤Real.exp (16*D)}

def covarianceStartingSet (s Cstart L : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {z | Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z))≤Cstart*L}

def initialSet (s D Cstart L : ℝ) : Set (EuclideanSpace ℝ ι) :=
  covarianceStartingSet prior s Cstart L ∩ goodStartingSet prior s D

theorem initialSet_eq_source (s D Cstart L : ℝ) :
    initialSet prior s D Cstart L=picardSourceStartingSet prior s (16*D) (Cstart*L) := by
  ext z
  exact and_comm

theorem measurableSet_initialSet (s D Cstart L : ℝ) :
    MeasurableSet (initialSet prior s D Cstart L) := by
  rw [initialSet_eq_source]
  exact measurableSet_picardSourceStartingSet prior s (16*D) (Cstart*L)

theorem initialSet_caps (s : ℝ) {D Cstart L : ℝ} (hD : 1≤D)
    {z : EuclideanSpace ℝ ι} (hz : z∈initialSet prior s D Cstart L) :
    PicardStartingCaps prior s z (1/32) (512*D) (Cstart*L) (2560*D) := by
  rw [initialSet_eq_source] at hz
  have H := picardStartingCaps_on_sourceStartingSet prior s (show 1≤16*D by linarith) z hz
  convert H using 1 <;> ring

theorem retainedStart_mem_iff {X T : Type*} (initial : Set X) (domain : Set T)
    (score : ℕ → T → X → ℝ) (cut : ℝ) (n : ℕ) (x : X) :
    x∈retainedStart initial domain score cut n ↔ x∈initial ∧∀ j<n, ∀ t∈domain, score j t x≤cut := by
  constructor
  · intro h
    exact ⟨retainedStart_subset_initial initial domain score cut n h,
      fun _ hj => retainedStart_sublevel initial domain score cut hj h⟩
  · intro h
    induction n with
    | zero => exact h.1
    | succ n ih =>
        exact ⟨ih ⟨h.1,fun j hj => h.2 j (by omega)⟩,h.2 n (by omega)⟩

theorem picardRetainedStart_mem_iff (initial : Set (EuclideanSpace ℝ ι))
    (s h γ τ p κ : ℝ) (n : ℕ) (z : EuclideanSpace ℝ ι) :
    z∈picardRetainedStart prior initial s h γ τ p κ n ↔
      z∈initial ∧∀ j<n, ∀ t∈centeredPicardTimeDomain h γ τ,
        centeredPotential prior s z (t,centeredPicardIterate prior s z j t) p≤κ-2 :=
  retainedStart_mem_iff initial (centeredPicardTimeDomain h γ τ) (picardStartScore prior s p) (κ-2) n z

theorem picardRetainedStart_zero (initial : Set (EuclideanSpace ℝ ι)) (s h γ τ p κ : ℝ) :
    picardRetainedStart prior initial s h γ τ p κ 0=initial := rfl

end SqrtDiffusion.CurrentMatching.Picard
