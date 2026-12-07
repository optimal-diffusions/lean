import SqrtDiffusion.Diffusion.ResamplingTightness
import SqrtDiffusion.Diffusion.ReversePathMoments
import SqrtDiffusion.Diffusion.ForcedReverseComparison

/-! # Actual common-base reverse path and fixed-radius comparison

The reference path retains one fixed original base law. The forcing error is
literal and its convergence is not assumed or concluded in this module.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Preorder Brownian
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {D eta a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × VectorPath a b ι) E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable (heta : 0≤eta) (hab : a≤b)

/-- The same actual reverse solution is applied to the preserved original base. -/
def resamplingReferencePath (n : ℕ) (h : History (2^n)) : VectorPath a b ι :=
  reverseSolutionPath prior hD hm heta hab (recordedBase (2^n) h)

theorem measurable_resamplingReferencePath (n : ℕ) :
    Measurable (resamplingReferencePath prior hD hm heta hab n) :=
  (measurable_reverseSolutionPath prior hD hm heta hab).comp (measurable_recordedBase _)

/-- The reference path law is one fixed path pushforward, without a q-marginal assertion. -/
theorem resamplingReferencePath_law (n : ℕ) :
    (dyadicResamplingHistoryLaw prior eta hab n (2^n)).map
      (resamplingReferencePath prior hD hm heta hab n) =
    ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)).map
      (reverseSolutionPath prior hD hm heta hab) := by
  change (dyadicResamplingHistoryLaw prior eta hab n (2^n)).map
    (reverseSolutionPath prior hD hm heta hab ∘ recordedBase (2^n))=_
  rw [←Measure.map_map (measurable_reverseSolutionPath prior hD hm heta hab)
    (measurable_recordedBase _),dyadicResamplingBase_law]

private theorem memLp_reversePath_from_channelStart :
    MemLp (reverseSolutionPath prior hD hm heta hab) 2
      ((Channel.outputLaw prior a).prod (vectorPathLaw hab ι)) := by
  have hx := memLp_channelOutput_two prior (memLp_prior_of_nn_moment prior hm) a
  have hh := memLp_reverseHistoryPath prior hD hm heta hab (Channel.outputLaw prior a) measurable_id hx
  have he : reverseHistoryPath prior hD hm heta hab (id : E → E) =
      reverseSolutionPath prior hD hm heta hab := by funext p; rfl
  rw [he] at hh
  exact hh

theorem memLp_resamplingReferencePath (n : ℕ) :
    MemLp (resamplingReferencePath prior hD hm heta hab n) 2
      (dyadicResamplingHistoryLaw prior eta hab n (2^n)) :=
  (memLp_reversePath_from_channelStart prior hD hm heta hab).comp_measurePreserving
    ⟨measurable_recordedBase _,dyadicResamplingBase_law prior eta hab n⟩

/-- The genuine squared norm expectation is the same finite value at every mesh. -/
theorem integral_resamplingReferencePath_norm_sq (n : ℕ) :
    (∫ h,‖resamplingReferencePath prior hD hm heta hab n h‖^2
      ∂dyadicResamplingHistoryLaw prior eta hab n (2^n)) =
      ∫ p,‖reverseSolutionPath prior hD hm heta hab p‖^2
        ∂(Channel.outputLaw prior a).prod (vectorPathLaw hab ι) := by
  change (∫ h,(fun z : VectorPath a b ι => ‖z‖^2)
    (resamplingReferencePath prior hD hm heta hab n h)
      ∂dyadicResamplingHistoryLaw prior eta hab n (2^n))=_
  rw [←integral_map (f := fun z : VectorPath a b ι => ‖z‖^2)
    (measurable_resamplingReferencePath prior hD hm heta hab n).aemeasurable
    (by fun_prop),resamplingReferencePath_law,
    integral_map (measurable_reverseSolutionPath prior hD hm heta hab).aemeasurable (by fun_prop)]

theorem resamplingReferencePath_exit_probability_le (n : ℕ) {R : ℝ} (hR : 0<R) :
    (dyadicResamplingHistoryLaw prior eta hab n (2^n)).real
      {h | R<‖resamplingReferencePath prior hD hm heta hab n h‖} ≤
      (∫ p,‖reverseSolutionPath prior hD hm heta hab p‖^2
        ∂(Channel.outputLaw prior a).prod (vectorPathLaw hab ι))/R^2 := by
  let P := dyadicResamplingHistoryLaw prior eta hab n (2^n)
  let : IsProbabilityMeasure P := by dsimp [P,dyadicResamplingHistoryLaw]; infer_instance
  have hi := (memLp_resamplingReferencePath prior hD hm heta hab n).integrable_norm_pow'
  have hb := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hi (R^2)
  have hs : {h | R<‖resamplingReferencePath prior hD hm heta hab n h‖}⊆
      {h | R^2≤‖resamplingReferencePath prior hD hm heta hab n h‖^2} := by
    intro h hh
    have hn := norm_nonneg (resamplingReferencePath prior hD hm heta hab n h)
    change R<‖resamplingReferencePath prior hD hm heta hab n h‖ at hh
    change R^2≤‖resamplingReferencePath prior hD hm heta hab n h‖^2
    nlinarith
  apply (measureReal_mono hs).trans
  apply (le_div_iff₀ (sq_pos_of_pos hR)).mpr
  rw [←integral_resamplingReferencePath_norm_sq prior hD hm heta hab n]
  simpa only [mul_comm] using hb

omit hab in
/-- A single actual local-Lipschitz coefficient works for every original finite experiment. -/
theorem exists_resamplingPathComparison_coefficient (hab : a<b) (R : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ n (h : History (2^n)),
      ‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖≤R →
      ‖resamplingReferencePath prior hD hm heta hab.le n h‖≤R →
      ‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h-
        resamplingReferencePath prior hD hm heta hab.le n h‖≤
        C*‖resamplingForcingErrorPath prior (memLp_prior_of_nn_moment prior hm) eta
          (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖ := by
  have hp := memLp_prior_of_nn_moment prior hm
  obtain ⟨K,hK⟩ := exists_reverseDrift_uniform_lipschitz prior hp eta a b R
  refine ⟨2*Real.exp (K*(b-a)),by positivity,?_⟩
  intro n h hZ hRef
  have hz := dyadicResamplingInterpolationPath_isForced prior hp heta hab n h
  have hr := reverseSolutionPath_isSolution prior hD hm heta hab.le (recordedBase (2^n) h)
  have hc := hz.norm_sub_le prior hp hr hZ hRef K hK
  simp only [sub_self,norm_zero,zero_add,add_sub_cancel_left] at hc
  calc
    _ ≤ (2*‖resamplingForcingErrorPath prior hp eta (dyadicMeshWidth a b n) hab.le
        (dyadicResamplingTimes hab.le n) h‖)*Real.exp (K*(b-a)) := hc
    _ = _ := by ring

omit hab in
/-- Fix the radius before the mesh limit; no radius-dependent factor multiplies exit tails. -/
theorem exists_resamplingPathComparison_event_cover (hab : a<b) (R : ℝ) :
    ∃ C : ℝ,0<C ∧ ∀ n (lambda : ℝ),
      {h : History (2^n) | lambda<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le
        (dyadicResamplingTimes hab.le n) h-resamplingReferencePath prior hD hm heta hab.le n h‖} ⊆
      ({h | R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} ∪
        {h | R<‖resamplingReferencePath prior hD hm heta hab.le n h‖}) ∪
      {h | lambda/C<‖resamplingForcingErrorPath prior (memLp_prior_of_nn_moment prior hm) eta
        (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} := by
  obtain ⟨C,hC,hbound⟩ := exists_resamplingPathComparison_coefficient prior hD hm heta hab R
  refine ⟨C,hC,fun n lambda h hh => ?_⟩
  by_cases h1 : R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖
  · exact Or.inl (Or.inl h1)
  by_cases h2 : R<‖resamplingReferencePath prior hD hm heta hab.le n h‖
  · exact Or.inl (Or.inr h2)
  apply Or.inr
  apply (div_lt_iff₀ hC).mpr
  have hb := hbound n h (le_of_not_gt h1) (le_of_not_gt h2)
  change lambda<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le
    (dyadicResamplingTimes hab.le n) h-resamplingReferencePath prior hD hm heta hab.le n h‖ at hh
  nlinarith

omit hab in
/-- The fixed-radius probability bound has only actual path/error events as inputs. -/
theorem exists_resamplingPathComparison_probability_le (hab : a<b) {R : ℝ} (hR : 0<R) :
    ∃ C : ℝ,0<C ∧ ∀ n (lambda : ℝ),
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
        {h | lambda<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h-
          resamplingReferencePath prior hD hm heta hab.le n h‖}≤
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
        {h | R<‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖}+
      (∫ p,‖reverseSolutionPath prior hD hm heta hab.le p‖^2
        ∂(Channel.outputLaw prior a).prod (vectorPathLaw hab.le ι))/R^2+
      (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
        {h | lambda/C<‖resamplingForcingErrorPath prior (memLp_prior_of_nn_moment prior hm) eta
          (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} := by
  obtain ⟨C,hC,hcover⟩ := exists_resamplingPathComparison_event_cover prior hD hm heta hab R
  refine ⟨C,hC,fun n lambda => ?_⟩
  let P := dyadicResamplingHistoryLaw prior eta hab.le n (2^n)
  let : IsProbabilityMeasure P := by dsimp [P,dyadicResamplingHistoryLaw]; infer_instance
  exact (measureReal_mono (hcover n lambda)).trans
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add le_rfl
        (resamplingReferencePath_exit_probability_le prior hD hm heta hab.le n hR))) le_rfl))

end SqrtDiffusion.Diffusion
