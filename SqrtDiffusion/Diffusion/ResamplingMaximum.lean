import SqrtDiffusion.Diffusion.ResamplingCentering
import SqrtDiffusion.Diffusion.ResamplingCoefficients

/-! # Actual posterior-resampling maximum and its varying-experiment limit

The maximum is on each original P_N carrier. Its probability converges by
an explicit scalar bound; no fixed-measure convergence theorem is applied.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian Filter
open scoped ENNReal BigOperators Topology
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E

def resamplingCenteredIncrement (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (j : Fin (2^n)) (h : History (2^n)) : E :=
  resamplingCoefficient eta (dyadicMeshWidth a b n) • resamplingFluctuation prior eta hab n j h

theorem measurable_resamplingCenteredIncrement_at (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (j : Fin (2^n)) :
    Measurable[resamplingDrawFiltration (2^n) j.succ] (resamplingCenteredIncrement prior eta hab n j) := by
  change Measurable[resamplingDrawFiltration (2^n) j.succ]
    (fun h => resamplingCoefficient eta (dyadicMeshWidth a b n) • resamplingFluctuation prior eta hab n j h)
  exact (measurable_resamplingFluctuation_at prior eta hab n j).const_smul
    (resamplingCoefficient eta (dyadicMeshWidth a b n))

theorem memLp_resamplingCenteredIncrement (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (j : Fin (2^n)) :
    MemLp (resamplingCenteredIncrement prior eta hab.le n j) 2
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
  change MemLp (fun h => resamplingCoefficient eta (dyadicMeshWidth a b n) • resamplingFluctuation prior eta hab.le n j h) 2 _
  exact (memLp_resamplingFluctuation prior eta heta hab n j).const_smul
    (resamplingCoefficient eta (dyadicMeshWidth a b n))

theorem resamplingCenteredIncrement_earlierL2Orthogonal (prior : Measure E)
    [IsProbabilityMeasure prior] (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    EarlierL2Orthogonal (dyadicResamplingHistoryLaw prior eta hab.le n (2^n))
      (resamplingDrawFiltration (2^n)) (resamplingCenteredIncrement prior eta hab.le n) := by
  intro j V hm hV
  simp only [resamplingCenteredIncrement,real_inner_smul_right,integral_const_mul,
    resamplingFluctuation_earlierL2Orthogonal prior eta heta hab n j V hm hV,mul_zero]

/-- Actual terminal quadratic energy, with every summand genuinely integrable. -/
theorem integral_resamplingPartialSum_last_sq (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    (∫ h,‖finitePartialSum (resamplingCenteredIncrement prior eta hab.le n) (Fin.last (2^n)) h‖^2
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) =
      (resamplingCoefficient eta (dyadicMeshWidth a b n))^2 *
        ∑ j : Fin (2^n), ∫ h,‖resamplingFluctuation prior eta hab.le n j h‖^2
          ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n) := by
  rw [integral_norm_finitePartialSum_last_sq (fun _ _ hij => (resamplingDrawFiltration (2^n)).mono hij)
    (measurable_resamplingCenteredIncrement_at prior eta hab.le n)
    (memLp_resamplingCenteredIncrement prior eta heta hab n)
    (resamplingCenteredIncrement_earlierL2Orthogonal prior eta heta hab n)]
  simp only [resamplingCenteredIncrement,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    integral_const_mul,Finset.mul_sum]

theorem integral_resamplingPartialSum_last_sq_le (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    (∫ h,‖finitePartialSum (resamplingCenteredIncrement prior eta hab.le n) (Fin.last (2^n)) h‖^2
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) ≤
      (2^n : ℕ)*(resamplingCoefficient eta (dyadicMeshWidth a b n))^2*Fintype.card ι := by
  rw [integral_resamplingPartialSum_last_sq prior eta heta hab n]
  calc
    _ ≤ (resamplingCoefficient eta (dyadicMeshWidth a b n))^2 * ∑ _j : Fin (2^n), (Fintype.card ι : ℝ) := by
      gcongr with j
      exact integral_resamplingFluctuation_norm_sq_le_dimension prior eta heta hab n j
    _ = _ := by simp; ring

/-- Maximum over all original finite prefixes, with no normalization of the law. -/
theorem resamplingMaximum_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) {lambda : ℝ} (hlambda : 0<lambda) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      (finiteMaximumEvent (resamplingCenteredIncrement prior eta hab.le n) lambda) ≤
      ((2^n : ℕ)*(resamplingCoefficient eta (dyadicMeshWidth a b n))^2*Fintype.card ι)/lambda^2 := by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
    unfold dyadicResamplingHistoryLaw
    infer_instance
  apply (le_div_iff₀ (sq_pos_of_pos hlambda)).mpr
  rw [mul_comm]
  exact (finitePartialSum_maximum_le (fun _ _ hij => (resamplingDrawFiltration (2^n)).mono hij)
    (resamplingDrawFiltration (2^n)).le (measurable_resamplingCenteredIncrement_at prior eta hab.le n)
    (memLp_resamplingCenteredIncrement prior eta heta hab n)
    (resamplingCenteredIncrement_earlierL2Orthogonal prior eta heta hab n) hlambda).trans
    (integral_resamplingPartialSum_last_sq_le prior eta heta hab n)

/-- The scalar rate is O(delta), uniformly over the changing actual carriers. -/
theorem resamplingMaximum_probability_le_mesh (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) {lambda : ℝ} (hlambda : 0<lambda) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      (finiteMaximumEvent (resamplingCenteredIncrement prior eta hab.le n) lambda) ≤
      (b-a)*dyadicMeshWidth a b n*(Real.exp (b-a)+eta)^2*Fintype.card ι/lambda^2 := by
  have hd := dyadicMeshWidth_nonneg hab.le n
  have hT : dyadicMeshWidth a b n≤b-a :=
    div_le_self (sub_nonneg.mpr hab.le) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have hc := resamplingCoefficient_bounds heta hd hT
  have hC : 0≤Real.exp (b-a)+eta := by positivity
  have hNc : (2^n : ℕ)*(dyadicMeshWidth a b n)=b-a := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_dyadicMeshWidth a b n
  apply (resamplingMaximum_probability_le prior eta heta hab n hlambda).trans
  calc
    _ ≤ ((2^n : ℕ)*(dyadicMeshWidth a b n*(Real.exp (b-a)+eta))^2*Fintype.card ι)/lambda^2 := by
      gcongr
      · exact hc.1
      · exact hc.2
    _ = ((2^n : ℕ)*dyadicMeshWidth a b n)*dyadicMeshWidth a b n*
        (Real.exp (b-a)+eta)^2*Fintype.card ι/lambda^2 := by ring
    _ = _ := by rw [hNc]

/-- Actual maximum probabilities vanish along varying original finite experiments. -/
theorem tendsto_resamplingMaximum_probability (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) {lambda : ℝ} (hlambda : 0<lambda) :
    Tendsto (fun n => (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      (finiteMaximumEvent (resamplingCenteredIncrement prior eta hab.le n) lambda)) atTop (𝓝 0) := by
  have hrate : Tendsto (fun n => (b-a)*dyadicMeshWidth a b n*(Real.exp (b-a)+eta)^2*
      Fintype.card ι/lambda^2) atTop (𝓝 0) := by
    simpa using ((((tendsto_dyadicMeshWidth a b).const_mul (b-a)).mul_const
      ((Real.exp (b-a)+eta)^2)).mul_const (Fintype.card ι : ℝ)).div_const (lambda^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrate
  · intro n; exact ENNReal.toReal_nonneg
  · intro n; exact resamplingMaximum_probability_le_mesh prior eta heta hab n hlambda

end SqrtDiffusion.Diffusion
