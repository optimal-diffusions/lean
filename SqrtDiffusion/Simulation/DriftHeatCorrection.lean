import SqrtDiffusion.Simulation.DriftBorelExtension
import SqrtDiffusion.Simulation.GaussianBridgeDensityProduct

/-!
# Explicit signed heat-chain correction

The correction uses the source's positive forward displacement divided by twice
its forward gap, and the complete chain of `n + 1` heat kernels. Its guard makes
it independent of all values of the drift outside the source time interval.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Simulation
attribute [local instance] Classical.propDecidable

/-- The signed source heat-chain integrand, zero outside the ordered simplex. -/
def driftCorrectionIntegrand (d n : ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n) : ℝ :=
  if q.2.1 ∈ orderedTimes n h then
    bridgeChainDensity d n h x q.1 q.2.1 q.2.2 *
      ∏ j : Fin n,
        ⟪f (q.2.1 j) (q.2.2 j),
          (Fin.snoc q.2.2 q.1 : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.succ - q.2.2 j⟫ /
          (2 * forwardGap n h q.2.1 j)
  else 0

/-- The explicit guarded correction only queries the given source time interval. -/
@[simp] theorem driftCorrectionIntegrand_zeroExtension (d n : ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n) :
    driftCorrectionIntegrand d n (driftZeroExtension d f h) h x q =
      driftCorrectionIntegrand d n f h x q := by
  by_cases ht : q.2.1 ∈ orderedTimes n h
  · simp only [driftCorrectionIntegrand, ite_eq_left ht]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [driftZeroExtension_eq f (Ioo_subset_Icc_self (ht.2 j))]
  · simp only [driftCorrectionIntegrand, ite_eq_right ht]

lemma measurable_driftCorrectionIntegrand (d n : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (driftCorrectionIntegrand d n f h x) := by
  unfold driftCorrectionIntegrand
  apply Measurable.ite
    ((measurableSet_orderedTimes n h).preimage measurable_snd.fst) _ measurable_const
  apply (measurable_bridgeChainDensity d n measurable_const measurable_const
    measurable_fst measurable_snd.fst measurable_snd.snd).mul
  apply Finset.measurable_prod
  intro j _
  have hm : Measurable (fun q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n =>
      (Fin.snoc q.2.2 q.1 : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.succ) := by
    simp only [Fin.snoc, cast_eq]
    split_ifs <;> fun_prop
  exact ((hf.comp (((measurable_pi_apply j).comp measurable_snd.fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd.snd))).inner
      (hm.sub ((measurable_pi_apply j).comp measurable_snd.snd))).div
    (((forwardGap_measurable n h j).comp measurable_snd.fst).const_mul 2)

/-- Global measurability follows from Borel data only on `[0,h]`. -/
lemma measurable_driftCorrectionIntegrand_restricted (d n : ℕ) (f : DriftFunction d)
    (h : ℝ)
    (hf : Measurable (fun q : Icc (0 : ℝ) h × EuclideanSpace ℝ (Fin d) =>
      f q.1.val q.2)) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (driftCorrectionIntegrand d n f h x) := by
  have hm := measurable_driftCorrectionIntegrand d n (driftZeroExtension d f h)
    (measurable_driftZeroExtension d f h hf) h x
  have heq : driftCorrectionIntegrand d n (driftZeroExtension d f h) h x =
      driftCorrectionIntegrand d n f h x := funext (driftCorrectionIntegrand_zeroExtension d n f h x)
  rw [heq] at hm
  exact hm

/-- The unguarded evaluator's forward formula in source coordinate notation. -/
lemma driftOrderEval_forwardGap_formula (d n : ℕ) (f : DriftFunction d) (h : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (q : RandomTimeBridgeOutput d n) :
    (driftOrderEval d n f h x y q).1 = simplexNormalizer n h *
      ∏ j : Fin n,
        ⟪f (q.1 j) (q.2 j), (Fin.snoc q.2 y : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.succ - q.2 j⟫ /
          (2 * Real.sqrt (forwardGap n h q.1 j)) := by
  rw [driftOrderEval_forward_formula]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [bridgeCompletePoints, bridgeGrid, ← Fin.succ_castSucc, Fin.cons_succ,
    Fin.snoc_castSucc, forwardGap, nextTime]

private lemma drift_forward_sqrt_cancel (a δ : ℝ) (hδ : 0 < δ) :
    (Real.sqrt δ)⁻¹ * (a / (2 * Real.sqrt δ)) = a / (2 * δ) := by
  have hs : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  calc
    _ = a / (2 * (Real.sqrt δ * Real.sqrt δ)) := by field_simp
    _ = _ := by rw [Real.mul_self_sqrt hδ.le]

/-- Pointwise density cancellation is used only on ordered times. No Borel or
boundedness assumption on the arbitrary total drift is needed for this algebra. -/
theorem driftOrderEval_density_mul (d n : ℕ) (f : DriftFunction d) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n) :
    (simplexDensity n h q.2.1 *
      ENNReal.ofReal (bridgeChainDensity d n h x q.1 q.2.1 q.2.2)).toReal *
        (driftOrderEval d n f h x q.1 q.2).1 =
      driftCorrectionIntegrand d n f h x q := by
  by_cases ht : q.2.1 ∈ orderedTimes n h
  · rw [driftCorrectionIntegrand, ite_eq_left ht, simplexDensity, indicator_of_mem ht,
      ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_ofReal (simplexWeight_nonneg n h q.2.1),
      ENNReal.toReal_ofReal (simplexNormalizer_pos n hh).le,
      ENNReal.toReal_ofReal (bridgeChainDensity_pos d n hh x q.1 ht q.2.2).le,
      driftOrderEval_forwardGap_formula]
    have hN : simplexNormalizer n h ≠ 0 := (simplexNormalizer_pos n hh).ne'
    calc
      _ = bridgeChainDensity d n h x q.1 q.2.1 q.2.2 *
          (simplexWeight n h q.2.1 * ∏ j : Fin n,
            ⟪f (q.2.1 j) (q.2.2 j), (Fin.snoc q.2.2 q.1 : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.succ - q.2.2 j⟫ /
              (2 * Real.sqrt (forwardGap n h q.2.1 j))) := by field_simp
      _ = _ := by
        congr 1
        rw [simplexWeight, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        exact drift_forward_sqrt_cancel _ _ (forwardGap_pos ht j)
  · simp only [driftCorrectionIntegrand, ite_eq_right ht, simplexDensity,
      indicator_of_notMem ht, zero_mul, ENNReal.toReal_zero]

/-- Absolute-value cancellation precedes signed integral transport. -/
theorem driftOrderEval_density_mul_abs (d n : ℕ) (f : DriftFunction d) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n) :
    (simplexDensity n h q.2.1 *
      ENNReal.ofReal (bridgeChainDensity d n h x q.1 q.2.1 q.2.2)).toReal *
        |(driftOrderEval d n f h x q.1 q.2).1| =
      |driftCorrectionIntegrand d n f h x q| := by
  rw [← driftOrderEval_density_mul d n f hh x q, abs_mul,
    abs_of_nonneg ENNReal.toReal_nonneg]

/-- Source correspondence: all `n + 1` heat factors are present. Each of the `n`
drift factors uses the positive forward-displacement sign; there is no
initial-gap drift factor. -/
theorem driftCorrectionIntegrand_eq_heat_prod (d n : ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d n)
    (ht : q.2.1 ∈ orderedTimes n h) :
    driftCorrectionIntegrand d n f h x q =
      (∏ k : Fin (n+1),
        heatDensity d (bridgeGrid n h q.2.1 k.succ - bridgeGrid n h q.2.1 k.castSucc)
          (bridgeCompletePoints n x q.1 q.2.2 k.succ -
            bridgeCompletePoints n x q.1 q.2.2 k.castSucc)) *
        ∏ j : Fin n,
          ⟪f (q.2.1 j) (q.2.2 j),
            (Fin.snoc q.2.2 q.1 : Fin (n+1) → EuclideanSpace ℝ (Fin d)) j.succ - q.2.2 j⟫ /
            (2 * forwardGap n h q.2.1 j) := by
  rw [driftCorrectionIntegrand, ite_eq_left ht, bridgeChainDensity_eq_prod]

/-- At order zero the actual correction is the one heat kernel, for all inputs. -/
@[simp] theorem driftCorrectionIntegrand_zero (d : ℕ) (f : DriftFunction d)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (q : EuclideanSpace ℝ (Fin d) × RandomTimeBridgeOutput d 0) :
    driftCorrectionIntegrand d 0 f h x q = heatDensity d h (q.1 - x) := by
  simp [driftCorrectionIntegrand, bridgeChainDensity]

end SqrtDiffusion.Simulation
