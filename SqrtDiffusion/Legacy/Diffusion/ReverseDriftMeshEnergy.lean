import SqrtDiffusion.Legacy.Diffusion.DriftMeshEnergy
import SqrtDiffusion.Legacy.Diffusion.ReverseDriftIncrement

/-! # Vanishing actual drift-cell energy from the original second moments

All quantities use the literal constructed drift under the fresh labelled
Brownian product law. No convergence or current-marginal certificate is input.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Brownian Filter
open scoped ENNReal BigOperators Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D eta a b : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b) (x : H → EuclideanSpace ℝ ι)

omit [MeasurableSpace H] in
theorem continuous_reverseHistoryDriftOnTime (ω : H × VectorPath a b ι) :
    Continuous (fun u : ℝ => reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)) := by
  have hz : Continuous (fun u : ℝ => forcingExtension hab
      (reverseHistoryPath prior hD hm heta hab x ω) u) :=
    (reverseHistoryPath prior hD hm heta hab x ω).continuous.comp (continuous_projIcc (h := hab))
  exact (continuous_reverseDrift_joint prior (memLp_prior_of_nn_moment prior hm) eta).comp
    (continuous_id.prodMk hz)

def reverseDyadicDriftEnergy (s t : Icc a b) (n : ℕ) (ω : H × VectorPath a b ι) : ℝ :=
  dyadicDriftEnergy (fun u => reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)) s.val t.val n

omit [MeasurableSpace H] in
/-- The generic cell integrals are exactly the actual stored-history drift increments. -/
theorem reverseDyadicDriftEnergy_eq_sum (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) :
    reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω =
      ∑ k : Fin (2^n), ‖reverseDriftIncrement prior hD hm heta hab x
        (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ) ω‖^2 := rfl

/-- Actual L2 increments give genuine finite-sum integrability. -/
theorem integrable_reverseDyadicDriftEnergy (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) (n : ℕ) :
    Integrable (reverseDyadicDriftEnergy prior hD hm heta hab x s t n)
      (μ.prod (vectorPathLaw hab ι)) := by
  simp_rw [funext (reverseDyadicDriftEnergy_eq_sum prior hD hm heta hab x s t hst n)]
  exact integrable_finsetSum _ (fun k _ =>
    (memLp_reverseDriftIncrement_two prior hD hm heta hab x μ hx hx2
      (dyadicMeshTime s t hst n k.castSucc) (dyadicMeshTime s t hst n k.succ)).integrable_norm_pow (by norm_num))

/-- Fubini derives integrability of the actual full-interval energy from G02. -/
theorem integrable_reverseHistoryDriftEnergy (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) :
    Integrable (fun ω => ∫ u in a..b,
      ‖reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)‖^2)
      (μ.prod (vectorPathLaw hab ι)) := by
  have hi := (integrable_reverseHistoryDriftOnTime_norm_sq prior hD hm heta hab μ hx hx2).integral_prod_right
  simpa only [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc] using hi

omit [MeasurableSpace H] in
/-- Pathwise QA is paid by the same actual full-interval drift energy. -/
theorem reverseDyadicDriftEnergy_le (s t : Icc a b) (hst : s ≤ t) (n : ℕ)
    (ω : H × VectorPath a b ι) :
    reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω ≤ dyadicMeshWidth s.val t.val n*
      (∫ u in a..b, ‖reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)‖^2) := by
  have hv := continuous_reverseHistoryDriftOnTime prior hD hm heta hab x ω
  have hs := dyadicDriftEnergy_le hst hv.continuousOn n
  have hsub := intervalIntegral.integral_mono_interval (μ := volume) s.2.1 hst t.2.2
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) ((hv.norm.pow 2).intervalIntegrable (μ := volume) a b)
  exact hs.trans (mul_le_mul_of_nonneg_left hsub (dyadicMeshWidth_nonneg hst n))

/-- The expected actual cell energy vanishes without a fourth moment. -/
theorem tendsto_integral_reverseDyadicDriftEnergy (μ : Measure H) [IsProbabilityMeasure μ]
    (hx : Measurable x) (hx2 : MemLp x 2 μ) (s t : Icc a b) (hst : s ≤ t) :
    Tendsto (fun n => ∫ ω, reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω
      ∂μ.prod (vectorPathLaw hab ι)) atTop (𝓝 0) := by
  have hE := integrable_reverseHistoryDriftEnergy prior hD hm heta hab x μ hx hx2
  have hupper (n : ℕ) : (∫ ω, reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω
      ∂μ.prod (vectorPathLaw hab ι)) ≤ dyadicMeshWidth s.val t.val n*
        (∫ ω, (∫ u in a..b, ‖reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)‖^2)
          ∂μ.prod (vectorPathLaw hab ι)) := by
    have hi := integral_mono (integrable_reverseDyadicDriftEnergy prior hD hm heta hab x μ hx hx2 s t hst n)
      (hE.const_mul (dyadicMeshWidth s.val t.val n))
      (reverseDyadicDriftEnergy_le prior hD hm heta hab x s t hst n)
    simpa only [integral_const_mul] using hi
  have hlower (n : ℕ) : 0 ≤ ∫ ω, reverseDyadicDriftEnergy prior hD hm heta hab x s t n ω
      ∂μ.prod (vectorPathLaw hab ι) :=
    integral_nonneg (fun ω => dyadicDriftEnergy_nonneg _ _ _ _)
  apply squeeze_zero hlower hupper
  simpa only [zero_mul] using (tendsto_dyadicMeshWidth s.val t.val).mul_const
    (∫ ω, (∫ u in a..b, ‖reverseHistoryDriftOnTime prior hD hm heta hab x (u,ω)‖^2)
      ∂μ.prod (vectorPathLaw hab ι))

end SqrtDiffusion.Diffusion
