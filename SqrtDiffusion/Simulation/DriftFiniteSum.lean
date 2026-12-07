import SqrtDiffusion.Simulation.DriftEstimatorProperties
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Simulation

/-- The actual guarded statistic is the affine sum of its actual terms almost surely. -/
lemma driftBaseEstimator_ae_eq_one_add_sum (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) :
    (fun s => (driftBaseEstimator d ν f h x F s).2.2.1) =ᵐ[sharedSeedLaw d ν]
      (fun s => 1 + ∑ i, driftBaseTerm d ν f h x F s i) := by
  filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
  simp only [driftBaseEstimator_formula f x F hs, driftBaseTerm_eq, ite_eq_left hs]

/-- Internal finite-sum adapter. The analytic term bounds are proved separately. -/
lemma driftBaseEstimator_integral_of_terms (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν)
    (hi : ∀ i, Integrable (fun s => driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν))
    (hz : ∀ i, (∫ s, driftBaseTerm d ν f h x F s i ∂sharedSeedLaw d ν) = 0) :
    Integrable (fun s => (driftBaseEstimator d ν f h x F s).2.2.1) (sharedSeedLaw d ν) ∧
    (∫ s, (driftBaseEstimator d ν f h x F s).2.2.1 ∂sharedSeedLaw d ν) = 1 := by
  have he := driftBaseEstimator_ae_eq_one_add_sum d ν f hh x F
  have hsum : Integrable (fun s => ∑ i, driftBaseTerm d ν f h x F s i) (sharedSeedLaw d ν) :=
    integrable_finsetSum _ (fun i _ => hi i)
  refine ⟨((integrable_const 1).add hsum).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add (integrable_const 1) hsum,
    integral_finsetSum _ (fun i _ => hi i)]
  simp [hz]

/-- Internal Minkowski adapter; no independence of different orders is used. -/
lemma driftBaseEstimator_memLp_sub_one_of_terms (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    (f : DriftFunction d) {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (F : SharedOutput d ν) {p : ℝ≥0∞} (hp : 1 ≤ p) (C : Fin r → ℝ≥0∞)
    (hi : ∀ i, MemLp (fun s => driftBaseTerm d ν f h x F s i) p (sharedSeedLaw d ν))
    (hb : ∀ i, eLpNorm (fun s => driftBaseTerm d ν f h x F s i) p (sharedSeedLaw d ν) ≤ C i) :
    let U := fun s => (driftBaseEstimator d ν f h x F s).2.2.1
    MemLp (fun s => U s - 1) p (sharedSeedLaw d ν) ∧
      eLpNorm (fun s => U s - 1) p (sharedSeedLaw d ν) ≤ ∑ i, C i := by
  dsimp only
  have he : (fun s => (driftBaseEstimator d ν f h x F s).2.2.1 - 1) =ᵐ[sharedSeedLaw d ν]
      (fun s => ∑ i, driftBaseTerm d ν f h x F s i) := by
    filter_upwards [driftBaseEstimator_ae_eq_one_add_sum d ν f hh x F] with s hs
    rw [hs]
    ring
  have hm : MemLp (fun s => ∑ i, driftBaseTerm d ν f h x F s i) p (sharedSeedLaw d ν) :=
    memLp_finsetSum _ (fun i _ => hi i)
  refine ⟨hm.ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he]
  calc
    _ ≤ ∑ i, eLpNorm (fun s => driftBaseTerm d ν f h x F s i) p (sharedSeedLaw d ν) := by
      simpa only [Finset.sum_fn] using
        (eLpNorm_sum_le (f := fun i s => driftBaseTerm d ν f h x F s i)
          (s := Finset.univ) (μ := sharedSeedLaw d ν) hp)
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hb i)

end SqrtDiffusion.Simulation
