import SqrtDiffusion.Posterior.TrajectoryNeighborhood.CoarseHullReal
import SqrtDiffusion.Algorithm.Execution.CanonicalAuxiliaryPerturbation

/-! # Literal sampled coefficients of the actual coarse trajectory

The old kth array is sampled from P_k; no second auxiliary scaling is inserted. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z : EuclideanSpace ℝ ι)

/-- Coefficients of the actual old kth Picard array, extended to the final mathematical iterate. -/
def coarsePicardCoefficient (k : ℕ) : Fin J → Fin J → EuclideanSpace ℝ ι :=
  coarseCoefficient hJ (directCoarseSamples hJ s h (Channel.posteriorMean prior s z)
    (Channel.posteriorMean prior) (fun t => canonicalCoarsePicard prior hJ s h k t z))

theorem coarsePicardCoefficient_eq_potential (k : Fin J) :
    coarsePicardCoefficient prior hJ s h z k.val =
      coarseCoefficient hJ (coarsePotentialValues hJ prior s h z k) := by
  rw [coarsePotentialValues_source]
  rfl

/-- Exact panel identity for the next mathematical Picard curve, including P_J. -/
theorem canonicalCoarsePicard_succ_eq_hull (hh : 0 < h) (k : ℕ) (q : Fin J) {t : ℝ}
    (ht : t ∈ directCoarsePanel J s h q) :
    canonicalCoarsePicard prior hJ s h (k+1) t z =
      coarseHullCurve prior J s h z (coarsePicardCoefficient prior hJ s h z k) q t := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N+1 := ⟨J-1, by omega⟩
  have hN : 0 < N := by omega
  unfold canonicalCoarsePicard directCoarsePicard
  rw [directCoarseUpdate_eq_euler_add_hull hN s hh _ _ _ _ q ht]
  simp only [coarseHullCurve, hullRealDisplacement, coarsePicardCoefficient,
    coarseCoefficient, Fin.cast_eq_self, canonicalCoarsePicard]
  rfl

theorem canonicalCoarsePicard_zero_eq_hull (q : Fin J) (t : ℝ) :
    canonicalCoarsePicard prior hJ s h 0 t z =
      coarseHullCurve prior J s h z (fun _ _ => 0) q t := by
  simp [canonicalCoarsePicard, directCoarsePicard, coarseHullCurve, hullRealDisplacement]

/-- The real sampled DCT-I coefficients receive the already-proved constant 54. -/
theorem coarseCoefficient_hull_bound (Cstar : ℝ)
    (d : Fin J → Fin J → EuclideanSpace ℝ ι) (hh : 0 < h) (h3 : 3*h ≤ Real.log 2)
    (hC : 32 ≤ Cstar) {L D Q δ : ℝ}
    (hT : PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (hullAuxPoint prior J s h Cstar (26/25) z d) L D Q δ)
    (hc : 64 * (34*h^2) * (positiveTrajectoryBudget L D Q δ +
      Real.log (16 / ((1/80) * min 1 L))) ≤ 1/80)
    (heps : 3584 * (34*h^2 * positiveTrajectoryBudget L D Q δ / (1/80))^2 ≤
      32 * interpolationRemainderConstant 2 * Q) (q r : Fin J) :
    (26/25:ℝ)^r.val * ‖coarseCoefficient hJ
      (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
        (coarseHullCurve prior J s h z d q)) q r‖ ≤
      54 * (2 * Real.sqrt (128 * interpolationRemainderConstant 2 * Q * L)) := by
  obtain ⟨N, rfl⟩ : ∃ N, J = N+1 := ⟨J-1, by omega⟩
  have hN : 0 < N := by omega
  have hab := sub_pos.mp (directCoarsePanel_width_pos (N+1) s hh q)
  have hf := analyticOnBernsteinEllipse_coarseHullField prior (N+1) s h Cstar z d q
    (by omega) hh h3 hC hT hc heps
  have hd : lobattoNodalData hN (directCoarseEndpoint (N+1) s h q.castSucc)
      (directCoarseEndpoint (N+1) s h q.succ) (coarseHullField prior (N+1) s h Cstar z d q) =
      fun j => realEuclideanComplexification
        (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
          (coarseHullCurve prior (N+1) s h z d q) q j) := by
    funext j
    unfold lobattoNodalData directCoarseSamples
    apply coarseHullField_real prior (N+1) s h z d q Cstar (by omega) hh (by linarith)
    apply hullTotalWeight_ne_zero_of_mem_panelEllipse s hh h3
      (by norm_num : (1:ℝ)≤26/25) (by norm_num : (26/25:ℝ)≤21/20) q
    exact ofReal_mem_panelEllipse hab (by norm_num)
      (lobattoNode_mem hJ _ _ hab.le j)
  have hb := rho_pow_mul_norm_lobattoChebyshevCoefficient_le_of_analytic_ge hN hab
    (by norm_num : (1.04:ℝ)≤26/25) hf r
  rw [hd] at hb
  have hm := map_lobattoChebyshevCoefficient realEuclideanComplexification.toLinearMap
    (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
      (coarseHullCurve prior (N+1) s h z d q) q) r
  simp only [LinearIsometry.coe_toLinearMap] at hm
  rw [← hm, LinearIsometry.norm_map] at hb
  simp only [coarseCoefficient, Fin.cast_eq_self]
  convert hb using 1
  rfl
end SqrtDiffusion.Algorithm.Execution
