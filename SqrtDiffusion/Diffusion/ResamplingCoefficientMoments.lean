import SqrtDiffusion.Diffusion.ResamplingNodeMoments

/-! # Actual finite drift variation and vanishing coefficient errors

The coefficient error is the literal one in ResamplingForcingError. Every
finite sum is genuinely integrable before its expectation is bounded.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian Filter
open scoped ENNReal BigOperators Topology
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E

/-- The uniform first-moment budget of the actual conditional drift increments. -/
def resamplingMeanVariationBudget (eta a b D : ℝ) : ℝ :=
  (b-a)*(eta*Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)+
    (Real.exp (b-a)+eta)*(6*(signalGrowthRadius b D+1))*
      (1+Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)))

/-- Multiplying this fixed finite budget by delta gives the error expectation. -/
def resamplingCoefficientVariationBudget (eta a b D : ℝ) : ℝ :=
  ((b-a)/2)*(eta^2*Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)+
    (Real.exp (b-a)+eta^2)*(6*(signalGrowthRadius b D+1))*
      (1+Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)))

def resamplingMeanVariation (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (h : History (2^n)) : ℝ :=
  ∑ i : Fin (2^n),‖resamplingMeanStep prior eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h‖

def resamplingCoefficientVariation (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (h : History (2^n)) : ℝ :=
  ∑ i : Fin (2^n),‖resamplingCoefficientError prior eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h‖

private theorem measurable_nodeLinear (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (i : Fin (2^n)) (A B : ℝ) :
    Measurable (fun h : History (2^n) =>
      A • resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i.castSucc h+
      B • resamplingNodeMean prior eta hab n i.castSucc h) :=
  ((measurable_resamplingNodeState _ _ _ _).const_smul A).add
    ((measurable_resamplingNodeMean prior eta hab n i.castSucc).const_smul B)

private theorem integrable_nodeLinear (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n)) (A B : ℝ) :
    Integrable (fun h : History (2^n) =>
      A • resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i.castSucc h+
      B • resamplingNodeMean prior eta hab.le n i.castSucc h)
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
    unfold dyadicResamplingHistoryLaw; infer_instance
  exact (Integrable.smul A ((memLp_resamplingNodeState prior (memLp_prior_of_nn_moment prior hm) eta heta hab n i.castSucc).integrable
    (by norm_num))).add
      (Integrable.smul B (integrable_resamplingNodeMean prior hD hm eta heta hab n i.castSucc))

private theorem integral_sum_norm_nodeLinear_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (A B : ℝ) :
    (∫ h,∑ i : Fin (2^n),‖A • resamplingNodeState eta (dyadicMeshWidth a b n)
        (dyadicResamplingTimes hab.le n) i.castSucc h+B • resamplingNodeMean prior eta hab.le n i.castSucc h‖
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) ≤
      (2^n : ℕ)*(|A| *Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)+
        |B| *(6*(signalGrowthRadius b D+1)*(1+Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)))) := by
  let P := dyadicResamplingHistoryLaw prior eta hab.le n (2^n)
  let : IsProbabilityMeasure P := by
    dsimp [P,dyadicResamplingHistoryLaw]; infer_instance
  rw [integral_finsetSum _ (fun i _ => (integrable_nodeLinear prior hD hm eta heta hab n i A B).norm)]
  calc
    _ ≤ ∑ _i : Fin (2^n),(|A| *Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)+
        |B| *(6*(signalGrowthRadius b D+1)*(1+Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)))) := by
      apply Finset.sum_le_sum
      intro i _
      have hz := (memLp_resamplingNodeState prior (memLp_prior_of_nn_moment prior hm) eta heta hab n i.castSucc).integrable (by norm_num)
      have hmean := integrable_resamplingNodeMean prior hD hm eta heta hab n i.castSucc
      calc
        _ ≤ ∫ h,|A| *‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i.castSucc h‖+
            |B| *‖resamplingNodeMean prior eta hab.le n i.castSucc h‖ ∂P := by
          apply integral_mono (integrable_nodeLinear prior hD hm eta heta hab n i A B).norm
            ((hz.norm.const_mul |A|).add (hmean.norm.const_mul |B|))
          intro h
          simp only [Pi.add_apply]
          simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le
            (A • resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i.castSucc h)
            (B • resamplingNodeMean prior eta hab.le n i.castSucc h)
        _ = |A| *(∫ h,‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i.castSucc h‖ ∂P)+
            |B| *(∫ h,‖resamplingNodeMean prior eta hab.le n i.castSucc h‖ ∂P) := by
          rw [integral_add (hz.norm.const_mul |A|) (hmean.norm.const_mul |B|),integral_const_mul,integral_const_mul]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (integral_resamplingNodeState_norm_le prior hD hm eta heta hab n i.castSucc) (abs_nonneg A))
          (mul_le_mul_of_nonneg_left (integral_resamplingNodeMean_norm_le prior hD hm eta heta hab n i.castSucc) (abs_nonneg B))
    _ = _ := by simp; ring

theorem measurable_resamplingMeanVariation (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) : Measurable (resamplingMeanVariation prior eta hab n) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable_nodeLinear prior eta hab n i (resamplingRho eta (dyadicMeshWidth a b n)-1)
    (resamplingCoefficient eta (dyadicMeshWidth a b n))).norm

theorem measurable_resamplingCoefficientVariation (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) : Measurable (resamplingCoefficientVariation prior eta hab n) := by
  apply Finset.measurable_sum
  intro i _
  exact (measurable_nodeLinear prior eta hab n i (resamplingRho eta (dyadicMeshWidth a b n)-1+eta*dyadicMeshWidth a b n)
    (resamplingCoefficient eta (dyadicMeshWidth a b n)-(1+eta)*dyadicMeshWidth a b n)).norm

theorem integrable_resamplingMeanVariation (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    Integrable (resamplingMeanVariation prior eta hab.le n) (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  integrable_finsetSum _ (fun i _ => (integrable_nodeLinear prior hD hm eta heta hab n i _ _).norm)

theorem integrable_resamplingCoefficientVariation (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    Integrable (resamplingCoefficientVariation prior eta hab.le n) (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  integrable_finsetSum _ (fun i _ => (integrable_nodeLinear prior hD hm eta heta hab n i _ _).norm)

theorem integral_resamplingMeanVariation_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    (∫ h,resamplingMeanVariation prior eta hab.le n h ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤
      resamplingMeanVariationBudget (ι := ι) eta a b D := by
  let delta := dyadicMeshWidth a b n
  let Z := Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)
  let M := 6*(signalGrowthRadius b D+1)*(1+Z)
  have hZ : 0≤Z := Real.sqrt_nonneg _
  have hM : 0≤M := by dsimp [M]; positivity [(signalGrowthRadius_pos b hD).le]
  have hd : 0≤delta := dyadicMeshWidth_nonneg hab.le n
  have hT : delta≤b-a := div_le_self (sub_nonneg.mpr hab.le) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have hr := resamplingRho_bounds heta hd
  have hc := resamplingCoefficient_bounds heta hd hT
  have hN : (2^n : ℕ)*delta=b-a := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_dyadicMeshWidth a b n
  have hA : |resamplingRho eta delta-1|≤eta*delta := by
    rw [abs_sub_comm,abs_of_nonneg hr.1]; exact hr.2
  have hB : |resamplingCoefficient eta delta|≤delta*(Real.exp (b-a)+eta) := by
    rw [abs_of_nonneg hc.1]; exact hc.2
  calc
    _ ≤ (2^n : ℕ)*(|resamplingRho eta delta-1| *Z+|resamplingCoefficient eta delta| *M) :=
      integral_sum_norm_nodeLinear_le prior hD hm eta heta hab n _ _
    _ ≤ (2^n : ℕ)*((eta*delta)*Z+(delta*(Real.exp (b-a)+eta))*M) := by gcongr
    _ = ((2^n : ℕ)*delta)*(eta*Z+(Real.exp (b-a)+eta)*M) := by ring
    _ = _ := by rw [hN]; dsimp [resamplingMeanVariationBudget,M,Z]; ring

theorem integral_resamplingCoefficientVariation_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    (∫ h,resamplingCoefficientVariation prior eta hab.le n h ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤
      dyadicMeshWidth a b n*resamplingCoefficientVariationBudget (ι := ι) eta a b D := by
  let delta := dyadicMeshWidth a b n
  let Z := Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)
  let M := 6*(signalGrowthRadius b D+1)*(1+Z)
  have hZ : 0≤Z := Real.sqrt_nonneg _
  have hM : 0≤M := by dsimp [M]; positivity [(signalGrowthRadius_pos b hD).le]
  have hd : 0≤delta := dyadicMeshWidth_nonneg hab.le n
  have hT : delta≤b-a := div_le_self (sub_nonneg.mpr hab.le) (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
  have hr := resamplingRho_remainder heta hd
  have hc := resamplingCoefficient_remainder heta hd hT
  have hN : (2^n : ℕ)*delta=b-a := by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_dyadicMeshWidth a b n
  have hA : |resamplingRho eta delta-1+eta*delta|≤(eta^2/2)*delta^2 := by
    rw [abs_of_nonneg hr.1]; exact hr.2
  calc
    _ ≤ (2^n : ℕ)*(|resamplingRho eta delta-1+eta*delta| *Z+
        |resamplingCoefficient eta delta-(1+eta)*delta| *M) :=
      integral_sum_norm_nodeLinear_le prior hD hm eta heta hab n _ _
    _ ≤ (2^n : ℕ)*(((eta^2/2)*delta^2)*Z+(((Real.exp (b-a)+eta^2)/2)*delta^2)*M) := by gcongr
    _ = delta*((((2^n : ℕ)*delta)/2)*(eta^2*Z+(Real.exp (b-a)+eta^2)*M)) := by ring
    _ = _ := by rw [hN]; dsimp [resamplingCoefficientVariationBudget,M,Z,delta]; ring

/-- The exact variation controls all interpolated coefficient partial sums. -/
theorem resamplingCoefficientInterpolation_norm_le (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (h : History (2^n)) (t : ℝ) :
    ‖cellInterpolationValue a (dyadicMeshWidth a b n)
      (fun i => resamplingCoefficientError prior eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h) t‖≤
      resamplingCoefficientVariation prior eta hab n h :=
  norm_cellInterpolationValue_le_sum _ _ _ _

theorem resamplingCoefficientVariation_probability_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) {lambda : ℝ} (hlambda : 0<lambda) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      {h | lambda<resamplingCoefficientVariation prior eta hab.le n h}≤
      dyadicMeshWidth a b n*resamplingCoefficientVariationBudget (ι := ι) eta a b D/lambda := by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
    unfold dyadicResamplingHistoryLaw; infer_instance
  have hi := integrable_resamplingCoefficientVariation prior hD hm eta heta hab n
  have hb := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hi lambda
  have hs : {h | lambda<resamplingCoefficientVariation prior eta hab.le n h}⊆
      {h | lambda≤resamplingCoefficientVariation prior eta hab.le n h} := by
    intro h hh
    exact (show lambda<resamplingCoefficientVariation prior eta hab.le n h from hh).le
  apply (measureReal_mono hs).trans
  apply (le_div_iff₀ hlambda).mpr
  calc
    _ ≤ ∫ h,resamplingCoefficientVariation prior eta hab.le n h
        ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n) := by simpa only [mul_comm,resamplingCoefficientVariation] using hb
    _ ≤ _ := integral_resamplingCoefficientVariation_le prior hD hm eta heta hab n

theorem tendsto_resamplingCoefficientVariation_probability (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) {lambda : ℝ} (hlambda : 0<lambda) :
    Tendsto (fun n => (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      {h | lambda<resamplingCoefficientVariation prior eta hab.le n h}) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => dyadicMeshWidth a b n*resamplingCoefficientVariationBudget (ι := ι) eta a b D/lambda)
      atTop (𝓝 0) := by
    simpa using ((tendsto_dyadicMeshWidth a b).mul_const
      (resamplingCoefficientVariationBudget (ι := ι) eta a b D)).div_const lambda
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
  · intro n; exact ENNReal.toReal_nonneg
  · intro n; exact resamplingCoefficientVariation_probability_le prior hD hm eta heta hab n hlambda

theorem resamplingMeanVariation_nonneg (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (h : History (2^n)) :
    0≤resamplingMeanVariation prior eta hab n h :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem resamplingCoefficientVariation_nonneg (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (h : History (2^n)) :
    0≤resamplingCoefficientVariation prior eta hab n h :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem resamplingMeanVariationBudget_nonneg {eta D : ℝ} (heta : 0≤eta)
    (hD : 0≤D) (hab : a≤b) : 0≤resamplingMeanVariationBudget (ι := ι) eta a b D := by
  unfold resamplingMeanVariationBudget
  positivity [sub_nonneg.mpr hab,(signalGrowthRadius_pos b hD).le]

theorem resamplingCoefficientVariationBudget_nonneg {eta D : ℝ}
    (hD : 0≤D) (hab : a≤b) : 0≤resamplingCoefficientVariationBudget (ι := ι) eta a b D := by
  unfold resamplingCoefficientVariationBudget
  positivity [sub_nonneg.mpr hab,(signalGrowthRadius_pos b hD).le]

/-- No bounded-moment premise beyond genuine prior L2 is needed by the final consumer. -/
theorem integral_resamplingMeanVariation_le_of_memLp (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) :
    (∫ h,resamplingMeanVariation prior eta hab.le n h ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤
      resamplingMeanVariationBudget (ι := ι) eta a b (∫ x,‖x‖^2 ∂prior) :=
  integral_resamplingMeanVariation_le prior (integral_nonneg (fun _ => sq_nonneg _))
    (prior_nn_moment_le_actual_secondMoment prior hprior) eta heta hab n

theorem tendsto_resamplingCoefficientVariation_probability_of_memLp
    (prior : Measure E) [IsProbabilityMeasure prior] (hprior : MemLp id 2 prior)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) {lambda : ℝ} (hlambda : 0<lambda) :
    Tendsto (fun n => (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      {h | lambda<resamplingCoefficientVariation prior eta hab.le n h}) atTop (𝓝 0) :=
  tendsto_resamplingCoefficientVariation_probability prior (integral_nonneg (fun _ => sq_nonneg _))
    (prior_nn_moment_le_actual_secondMoment prior hprior) eta heta hab hlambda

end SqrtDiffusion.Diffusion
