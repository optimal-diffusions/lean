import SqrtDiffusion.Diffusion.ResamplingLocalizedConsistency
import SqrtDiffusion.Diffusion.ResamplingNoiseError
import SqrtDiffusion.Diffusion.ResamplingTightness

/-! # Vanishing of the genuine forcing error on the original varying experiments -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory Set Preorder Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "History" => RecordedHistory (E × Brownian.VectorPath a b ι) E
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- The source error event is measurable before taking its varying-law probability. -/
theorem measurableSet_resamplingForcingError (hprior : MemLp id 2 prior)
    (eta : ℝ) (hab : a < b) (n : ℕ) (r : ℝ) :
    MeasurableSet {h : History (2^n) | r < ‖resamplingForcingErrorPath prior hprior eta
      (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} :=
  measurableSet_lt measurable_const (measurable_dyadicResamplingForcingErrorPath prior hprior eta hab n).norm

/-- Original prior L2 and eta nonnegativity suffice: every term and compact modulus is derived. -/
theorem tendsto_resamplingForcingError_probability (hprior : MemLp id 2 prior)
    (eta : ℝ) (heta : 0 ≤ eta) (hab : a < b) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => (dyadicResamplingHistoryLaw prior eta hab.le n (2^n)).real
      {h | r < ‖resamplingForcingErrorPath prior hprior eta (dyadicMeshWidth a b n)
        hab.le (dyadicResamplingTimes hab.le n) h‖}) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  obtain ⟨R,hR,hExit⟩ := resamplingInterpolation_uniformly_tight prior hprior eta heta hab
    (show 0 < epsilon/2 by positivity)
  obtain ⟨K,C,hK,hC,hdet⟩ := exists_eventually_resamplingForcingError_bound prior hprior eta heta hab R
  let T := b-a
  have hT : 0 < T := sub_pos.mpr hab
  let cA := 1+2*T*K
  let cV := 1+T*K
  let cM := T*K*Real.sqrt (2*eta)
  have hcV : 0 ≤ cV := by dsimp [cV]; positivity
  have hcM : 0 ≤ cM := by dsimp [cM]; positivity
  let D := 1+cA+cV+cM+T
  have hD : 0 < D := by dsimp [D,cA,cV,cM]; positivity
  let alpha := r/(4*D)
  have ha : 0 < alpha := by positivity
  have halpha : D*alpha = r/4 := by dsimp [alpha]; field_simp
  let P (n : ℕ) := dyadicResamplingHistoryLaw prior eta hab.le n (2^n)
  let Exit (n : ℕ) : Set (History (2^n)) :=
    {h | R < ‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖}
  let Post (n : ℕ) := finiteMaximumEvent (resamplingCenteredIncrement prior eta hab.le n) alpha
  let Vbad (n : ℕ) : Set (History (2^n)) := {h | alpha < resamplingCoefficientVariation prior eta hab.le n h}
  let Nbad (n : ℕ) : Set (History (2^n)) := {h | alpha < resamplingNoiseError eta hab.le n h}
  let Mbad (n : ℕ) : Set (History (2^n)) :=
    {h | alpha < continuousPathModulus (dyadicMeshWidth a b n) (resamplingBasePath (2^n) h)}
  have hsum : Tendsto (fun n => (P n).real (Post n)+(P n).real (Vbad n)+
      (P n).real (Nbad n)+(P n).real (Mbad n)) atTop (𝓝 0) := by
    have hh := (((tendsto_resamplingMaximum_probability prior eta heta hab ha).add
      (tendsto_resamplingCoefficientVariation_probability_of_memLp prior hprior eta heta hab ha)).add
      (tendsto_resamplingNoiseError_probability prior eta heta hab ha)).add
      (tendsto_measureReal_resamplingPathModulus prior eta hab.le ha)
    simpa only [zero_add] using hh
  have hrem : Tendsto (fun n => T*K*dyadicMeshWidth a b n*C) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using ((tendsto_dyadicMeshWidth a b).const_mul (T*K)).mul_const C
  filter_upwards [hdet alpha ha,hrem.eventually (gt_mem_nhds (show 0 < r/4 by positivity)),
    hsum.eventually (gt_mem_nhds (show 0 < epsilon/2 by positivity))] with n hnDet hnRem hnSum
  let : IsProbabilityMeasure (P n) := by dsimp [P,dyadicResamplingHistoryLaw]; infer_instance
  have hcover : {h : History (2^n) | r < ‖resamplingForcingErrorPath prior hprior eta
      (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} ⊆
      Exit n ∪ (Post n ∪ (Vbad n ∪ (Nbad n ∪ Mbad n))) := by
    intro h he
    by_contra hn
    have hn' : h ∉ Exit n ∧ h ∉ Post n ∧ h ∉ Vbad n ∧ h ∉ Nbad n ∧ h ∉ Mbad n := by
      simpa only [Set.mem_union,not_or] using hn
    obtain ⟨hz,hp,hv,hnoise,hm⟩ := hn'
    have hZ : ‖resamplingInterpolationPath eta (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖ ≤ R :=
      le_of_not_gt hz
    have hpost (k : Fin (2^n+1)) : ‖cellPartialSum (fun i => resamplingPosteriorStep prior eta
        (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h) k‖ ≤ alpha := by
      apply le_of_not_gt
      intro hk
      apply hp
      refine ⟨k,?_⟩
      change alpha ≤ ‖cellPartialSum (fun i => resamplingPosteriorStep prior eta
        (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n) i h) k‖
      exact hk.le
    have hv' := mul_le_mul_of_nonneg_left (show resamplingCoefficientVariation prior eta hab.le n h ≤ alpha from
      le_of_not_gt hv) hcV
    have hm' := mul_le_mul_of_nonneg_left (show continuousPathModulus (dyadicMeshWidth a b n)
      (resamplingBasePath (2^n) h) ≤ alpha from le_of_not_gt hm) hcM
    have hnoise' : resamplingNoiseError eta hab.le n h ≤ alpha := le_of_not_gt hnoise
    have hb := hnDet alpha h hpost hZ
    change ‖resamplingForcingErrorPath prior hprior eta (dyadicMeshWidth a b n) hab.le
      (dyadicResamplingTimes hab.le n) h‖ ≤
      cA*alpha+cV*resamplingCoefficientVariation prior eta hab.le n h+resamplingNoiseError eta hab.le n h+
      cM*continuousPathModulus (dyadicMeshWidth a b n) (resamplingBasePath (2^n) h)+
      T*(K*dyadicMeshWidth a b n*C+alpha) at hb
    have hu : cA*alpha+cV*resamplingCoefficientVariation prior eta hab.le n h+resamplingNoiseError eta hab.le n h+
        cM*continuousPathModulus (dyadicMeshWidth a b n) (resamplingBasePath (2^n) h)+
        T*(K*dyadicMeshWidth a b n*C+alpha) ≤ D*alpha+T*K*dyadicMeshWidth a b n*C := by
      dsimp [D]
      nlinarith [hv',hm',hnoise']
    have hh := hb.trans hu
    rw [halpha] at hh
    change r < _ at he
    linarith
  have hprob : (P n).real {h | r < ‖resamplingForcingErrorPath prior hprior eta
      (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h‖} ≤
      (P n).real (Exit n)+(P n).real (Post n)+(P n).real (Vbad n)+
      (P n).real (Nbad n)+(P n).real (Mbad n) := by
    apply (measureReal_mono hcover).trans
    have h1 := measureReal_union_le (μ := P n) (Exit n) (Post n ∪ (Vbad n ∪ (Nbad n ∪ Mbad n)))
    have h2 := measureReal_union_le (μ := P n) (Post n) (Vbad n ∪ (Nbad n ∪ Mbad n))
    have h3 := measureReal_union_le (μ := P n) (Vbad n) (Nbad n ∪ Mbad n)
    have h4 := measureReal_union_le (μ := P n) (Nbad n) (Mbad n)
    linarith
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have hh := hExit n
  change (P n).real (Exit n) ≤ epsilon/2 at hh
  linarith

end SqrtDiffusion.Diffusion
