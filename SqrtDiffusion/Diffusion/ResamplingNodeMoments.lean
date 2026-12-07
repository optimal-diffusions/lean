import SqrtDiffusion.Diffusion.ResamplingMaximum
import SqrtDiffusion.Diffusion.ResamplingForcingError
import SqrtDiffusion.Diffusion.ChannelOutputSecondMoment
import SqrtDiffusion.Diffusion.BrownianPathMoments

/-! # Genuine node and mean moments under the original resampling experiment

All node laws are derived by the actual finite-chain induction. The bounded
prior second-moment input can be recovered from genuine prior L2 itself.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal BigOperators
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E

/-- This bridges the already constructed interpolation with the actual centered noise. -/
theorem dyadicResamplingPosteriorStep_eq_centeredIncrement (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (i : Fin (2^n)) (h : History (2^n)) :
    resamplingPosteriorStep prior eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h =
      resamplingCenteredIncrement prior eta hab n i h := rfl

theorem dyadicResamplingNodeState_law (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).map
      (resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i) =
      Channel.outputLaw prior (dyadicMeshPoint a b n i.val) :=
  dyadicResamplingState_law_prefix prior eta heta hab n i.val (2^n)
    (by have := i.isLt; omega) (by have := i.isLt; omega)

theorem memLp_resamplingNodeState (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    MemLp (resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i) 2
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  (memLp_channelOutput_two prior hprior _).comp_measurePreserving
    ⟨measurable_resamplingNodeState _ _ _ _,dyadicResamplingNodeState_law prior eta heta hab n i⟩

private theorem integral_norm_le_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E} (hf : MemLp f 2 P) :
    (∫ ω,‖f ω‖ ∂P)≤Real.sqrt (∫ ω,‖f ω‖^2 ∂P) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun ω => norm_nonneg (f ω)))
    (Filter.Eventually.of_forall (fun _ => (by norm_num : (0:ℝ)≤1)))
    (by simpa using hf.norm) (by simpa using (memLp_const (1:ℝ) : MemLp (fun _ : Ω => (1:ℝ)) 2 P))
  simpa [Real.rpow_two,Real.sqrt_eq_rpow,one_div] using h

/-- The bound is the true fixed-clock output bound, not an assumed node estimate. -/
theorem integral_resamplingNodeState_norm_sq_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    (∫ h,‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h‖^2
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤2*Real.exp (2*b)*D+2*Fintype.card ι := by
  change (∫ h,(fun x : E => ‖x‖^2) (resamplingNodeState eta (dyadicMeshWidth a b n)
    (dyadicResamplingTimes hab.le n) i h) ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤_
  rw [←integral_map (f := fun x : E => ‖x‖^2) (measurable_resamplingNodeState eta (dyadicMeshWidth a b n)
    (dyadicResamplingTimes hab.le n) i).aemeasurable (by fun_prop),
    dyadicResamplingNodeState_law prior eta heta hab n i]
  apply (integral_channelOutput_norm_sq_le prior hD hm _).trans
  have ht := (dyadicResamplingTimes hab.le n i).2.2
  gcongr
  change dyadicMeshPoint a b n i.val≤b at ht
  linarith

theorem integral_resamplingNodeState_norm_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    (∫ h,‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h‖
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι) := by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
    unfold dyadicResamplingHistoryLaw; infer_instance
  exact (integral_norm_le_sqrt_integral_sq
    (memLp_resamplingNodeState prior (memLp_prior_of_nn_moment prior hm) eta heta hab n i)).trans
      (Real.sqrt_le_sqrt (integral_resamplingNodeState_norm_sq_le prior hD hm eta heta hab n i))

def resamplingNodeMean (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (i : Fin (2^n+1)) (h : History (2^n)) : E :=
  Channel.posteriorMean prior (dyadicMeshPoint a b n i.val)
    (resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h)

theorem measurable_resamplingNodeMean (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) (i : Fin (2^n+1)) :
    Measurable (resamplingNodeMean prior eta hab n i) :=
  (Channel.measurable_posteriorMean prior).comp (measurable_const.prodMk
    (measurable_resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i))

theorem resamplingNodeMean_norm_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (hab : a≤b) (n : ℕ) (i : Fin (2^n+1)) (h : History (2^n)) :
    ‖resamplingNodeMean prior eta hab n i h‖≤6*(signalGrowthRadius b D+1)*
      (1+‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h‖) := by
  have hg := posteriorMean_linear_growth prior hD hm b (dyadicResamplingTimes hab n i).2.2
    (resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h)
  change ‖resamplingNodeMean prior eta hab n i h‖≤_ at hg
  exact hg.trans (by nlinarith [(mul_nonneg (signalGrowthRadius_pos b hD).le
    (norm_nonneg (resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) i h)))])

theorem integrable_resamplingNodeMean (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    Integrable (resamplingNodeMean prior eta hab.le n i)
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
    unfold dyadicResamplingHistoryLaw; infer_instance
  have hz := (memLp_resamplingNodeState prior (memLp_prior_of_nn_moment prior hm) eta heta hab n i).integrable (by norm_num)
  apply (((integrable_const (1:ℝ)).add hz.norm).const_mul (6*(signalGrowthRadius b D+1))).mono'
    (measurable_resamplingNodeMean prior eta hab.le n i).aestronglyMeasurable
  exact Filter.Eventually.of_forall (resamplingNodeMean_norm_le prior hD hm eta hab.le n i)

theorem integral_resamplingNodeMean_norm_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    (∫ h,‖resamplingNodeMean prior eta hab.le n i h‖ ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤
      6*(signalGrowthRadius b D+1)*(1+Real.sqrt (2*Real.exp (2*b)*D+2*Fintype.card ι)) := by
  let : IsProbabilityMeasure (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
    unfold dyadicResamplingHistoryLaw; infer_instance
  have hz := (memLp_resamplingNodeState prior (memLp_prior_of_nn_moment prior hm) eta heta hab n i).integrable (by norm_num)
  calc
    _ ≤ ∫ h,6*(signalGrowthRadius b D+1)*
        (1+‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h‖)
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n) :=
      integral_mono (integrable_resamplingNodeMean prior hD hm eta heta hab n i).norm
        (((integrable_const (1:ℝ)).add hz.norm).const_mul _)
        (resamplingNodeMean_norm_le prior hD hm eta hab.le n i)
    _ = 6*(signalGrowthRadius b D+1)*(1+∫ h,
        ‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h‖
        ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) := by
      rw [integral_const_mul,integral_add (integrable_const _) hz.norm]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith [integral_resamplingNodeState_norm_le prior hD hm eta heta hab n i]) (by
        positivity [(signalGrowthRadius_pos b hD).le])

/-- Every original finite prior second moment supplies the bounded parameter itself. -/
theorem prior_nn_moment_le_actual_secondMoment (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) :
    (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal (∫ x,‖x‖^2 ∂prior) := by
  simpa only [id_eq] using (ofReal_integral_eq_lintegral_ofReal hprior.integrable_norm_pow'
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).symm.le

theorem integral_resamplingNodeState_norm_le_of_memLp (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    (∫ h,‖resamplingNodeState eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h‖
      ∂dyadicResamplingHistoryLaw prior eta hab.le n (2^n))≤
      Real.sqrt (2*Real.exp (2*b)*(∫ x,‖x‖^2 ∂prior)+2*Fintype.card ι) :=
  integral_resamplingNodeState_norm_le prior (integral_nonneg (fun _ => sq_nonneg _))
    (prior_nn_moment_le_actual_secondMoment prior hprior) eta heta hab n i

/-- The entire original initial/Brownian base remains unchanged under every P_N. -/
theorem dyadicResamplingBase_law (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) :
    (dyadicResamplingHistoryLaw prior eta hab n (2^n)).map (recordedBase (2^n)) =
      (Channel.outputLaw prior a).prod (vectorPathLaw hab ι) :=
  resamplingHistoryLaw_base prior eta (dyadicMeshWidth a b n) (dyadicResamplingTimes hab n) _ _

def resamplingBasePath (N : ℕ) (h : History N) : VectorPath a b ι := (recordedBase N h).2

theorem measurable_resamplingBasePath (N : ℕ) : Measurable (resamplingBasePath (ι := ι) (a := a) (b := b) N) :=
  measurable_snd.comp (measurable_recordedBase N)

theorem resamplingBasePath_law (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) :
    (dyadicResamplingHistoryLaw prior eta hab n (2^n)).map (resamplingBasePath (2^n)) = vectorPathLaw hab ι := by
  change (dyadicResamplingHistoryLaw prior eta hab n (2^n)).map (Prod.snd ∘ recordedBase (2^n))=_
  rw [←Measure.map_map measurable_snd (measurable_recordedBase _),dyadicResamplingBase_law,
    Measure.map_snd_prod]
  simp

theorem memLp_resamplingBasePath (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) :
    MemLp (resamplingBasePath (2^n)) 2 (dyadicResamplingHistoryLaw prior eta hab n (2^n)) :=
  (memLp_vectorPath_two hab).comp_measurePreserving
    ⟨measurable_resamplingBasePath _,resamplingBasePath_law prior eta hab n⟩

theorem integral_resamplingBasePath_norm (prior : Measure E) [IsProbabilityMeasure prior]
    (eta : ℝ) (hab : a≤b) (n : ℕ) :
    (∫ h,‖resamplingBasePath (2^n) h‖ ∂dyadicResamplingHistoryLaw prior eta hab n (2^n)) =
      ∫ w : VectorPath a b ι,‖w‖ ∂vectorPathLaw hab ι := by
  change (∫ h,(fun w : VectorPath a b ι => ‖w‖) (resamplingBasePath (2^n) h)
    ∂dyadicResamplingHistoryLaw prior eta hab n (2^n))=_
  rw [←integral_map (measurable_resamplingBasePath _).aemeasurable (by fun_prop),resamplingBasePath_law]

theorem integral_resamplingInitial_norm_le (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
    (eta : ℝ) (hab : a≤b) (n : ℕ) :
    (∫ h,‖(recordedBase (2^n) h).1‖ ∂dyadicResamplingHistoryLaw prior eta hab n (2^n))≤
      Real.sqrt (2*Real.exp (2*a)*D+2*Fintype.card ι) := by
  have hinit : (dyadicResamplingHistoryLaw prior eta hab n (2^n)).map
      (fun h => (recordedBase (2^n) h).1) = Channel.outputLaw prior a := by
    change (dyadicResamplingHistoryLaw prior eta hab n (2^n)).map (Prod.fst ∘ recordedBase (2^n))=_
    rw [←Measure.map_map measurable_fst (measurable_recordedBase _),dyadicResamplingBase_law,
      Measure.map_fst_prod]
    simp
  change (∫ h,(fun z : E => ‖z‖) ((recordedBase (2^n) h).1)
    ∂dyadicResamplingHistoryLaw prior eta hab n (2^n))≤_
  rw [←integral_map (φ := fun h : History (2^n) => (recordedBase (2^n) h).1)
    (f := fun z : E => ‖z‖) (measurable_fst.comp (measurable_recordedBase _)).aemeasurable (by fun_prop),hinit]
  exact (integral_norm_le_sqrt_integral_sq (memLp_channelOutput_two prior
    (memLp_prior_of_nn_moment prior hm) a)).trans
      (Real.sqrt_le_sqrt (integral_channelOutput_norm_sq_le prior hD hm a))

/-- The actual mean integrability input is supplied by prior L2 itself. -/
theorem integrable_resamplingNodeMean_of_memLp (prior : Measure E) [IsProbabilityMeasure prior]
    (hprior : MemLp id 2 prior) (eta : ℝ) (heta : 0≤eta) (hab : a<b) (n : ℕ) (i : Fin (2^n+1)) :
    Integrable (resamplingNodeMean prior eta hab.le n i)
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)) :=
  integrable_resamplingNodeMean prior (integral_nonneg (fun _ => sq_nonneg _))
    (prior_nn_moment_le_actual_secondMoment prior hprior) eta heta hab n i

end SqrtDiffusion.Diffusion
