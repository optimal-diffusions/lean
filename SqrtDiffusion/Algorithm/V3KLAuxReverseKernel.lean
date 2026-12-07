import SqrtDiffusion.Algorithm.V3KLAuxReverseKernelChain
import SqrtDiffusion.Diffusion.ReverseChannelMarginals
import SqrtDiffusion.Diffusion.ResamplingNodeMoments
import Mathlib.Probability.Kernel.CompProdEqIff

/-! # The strength-one reverse transition kernel is the localization kernel

Under the channel law `q_s`, the transition kernel of the constructed strength-one reverse
diffusion over `[s, u]` agrees almost everywhere with the localization kernel at precision
`e^{2(u-s)}-1`. The pair law of the initial state and the endpoint of the reverse solution is
identified with that of the strength-one dyadic posterior resampling chain (computed in
`V3KLAuxReverseKernelChain`) by the proved uniform proximity of the two constructions;
disintegration uniqueness then gives the kernel identity.
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.V3KL.Aux
open MeasureTheory ProbabilityTheory Set Filter BoundedContinuousFunction
  SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology

section Proximity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]

omit [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F] in
theorem norm_probCharDual_sub_le' (L : StrongDual ℝ F) (x y : F) :
    ‖probCharDual L x - probCharDual L y‖ ≤ ‖L‖ * ‖x - y‖ := by
  have he : probCharDual L x - probCharDual L y =
      Complex.exp ((L y : ℂ) * Complex.I) *
        (Complex.exp (((L x - L y : ℝ) : ℂ) * Complex.I) - 1) := by
    simp only [probCharDual_apply, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hb := Real.norm_exp_I_mul_ofReal_sub_one_le (x := L x - L y)
  rw [mul_comm Complex.I] at hb
  exact hb.trans (by simpa only [← map_sub] using L.le_opNorm (x - y))

omit [SecondCountableTopology F] [CompleteSpace F] in
theorem integrable_probCharDual_comp' {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (L : StrongDual ℝ F)
    {X : Ω → F} (hX : Measurable X) : Integrable (fun ω => probCharDual L (X ω)) P := by
  apply (integrable_const (1 : ℝ)).mono'
    ((probCharDual L).continuous.measurable.comp hX).aestronglyMeasurable
  exact ae_of_all _ (fun ω => (Complex.norm_exp_ofReal_mul_I (L (X ω))).le)

omit [CompleteSpace F] in
theorem norm_charFunDual_map_sub_le' {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X Y : Ω → F}
    (hX : Measurable X) (hY : Measurable Y) (L : StrongDual ℝ F)
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon) :
    ‖charFunDual (P.map X) L - charFunDual (P.map Y) L‖ ≤
      ‖L‖ * epsilon + 2 * P.real {ω | epsilon < ‖X ω - Y ω‖} := by
  classical
  let bad := {ω | epsilon < ‖X ω - Y ω‖}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const (hX.sub hY).norm
  have hxi := integrable_probCharDual_comp' P L hX
  have hyi := integrable_probCharDual_comp' P L hY
  have hi : Integrable (bad.indicator (fun _ => (2 : ℝ))) P :=
    (integrable_const 2).indicator hbad
  have henv : Integrable (fun ω => ‖L‖ * epsilon + bad.indicator (fun _ => (2 : ℝ)) ω) P :=
    (integrable_const _).add hi
  have hb (ω : Ω) : ‖probCharDual L (X ω) - probCharDual L (Y ω)‖ ≤
      ‖L‖ * epsilon + bad.indicator (fun _ => (2 : ℝ)) ω := by
    by_cases hw : ω ∈ bad
    · rw [indicator_of_mem hw]
      have hh := norm_sub_le (probCharDual L (X ω)) (probCharDual L (Y ω))
      simp only [probCharDual_apply, Complex.norm_exp_ofReal_mul_I] at hh
      exact hh.trans (by nlinarith [mul_nonneg (norm_nonneg L) hepsilon])
    · rw [indicator_of_notMem hw, add_zero]
      have hd : ‖X ω - Y ω‖ ≤ epsilon := le_of_not_gt hw
      exact (norm_probCharDual_sub_le' L (X ω) (Y ω)).trans
        (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
  change ‖(∫ z, probCharDual L z ∂P.map X) - (∫ z, probCharDual L z ∂P.map Y)‖ ≤ _
  rw [integral_map hX.aemeasurable (probCharDual L).continuous.measurable.aestronglyMeasurable,
    integral_map hY.aemeasurable (probCharDual L).continuous.measurable.aestronglyMeasurable,
    ← integral_sub hxi hyi]
  apply (norm_integral_le_of_norm_le henv (ae_of_all _ hb)).trans_eq
  rw [integral_add (integrable_const _) hi, integral_const, integral_indicator_const _ hbad]
  simp only [probReal_univ, smul_eq_mul, one_mul, mul_comm]
  rfl

/-- Proximity in probability on varying carriers identifies two fixed laws on a Banach space
(a version of `SqrtDiffusion.measure_eq_of_varying_proximity` for general `F`). -/
theorem measure_eq_of_varying_proximity' {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X Y : ∀ n, Ω n → F) (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    {mu nu : Measure F} [IsProbabilityMeasure mu] [IsProbabilityMeasure nu]
    (hmu : ∀ n, (P n).map (X n) = mu) (hnu : ∀ n, (P n).map (Y n) = nu)
    (hclose : ∀ epsilon > 0,
      Tendsto (fun n => (P n).real {ω | epsilon < ‖X n ω - Y n ω‖}) atTop (𝓝 0)) :
    mu = nu := by
  apply Measure.ext_of_charFunDual
  funext L
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro r hr
  let epsilon := r / (‖L‖ + 1)
  have hepsilon : 0 < epsilon := by positivity
  have hb (n : ℕ) : ‖charFunDual mu L - charFunDual nu L‖ ≤
      ‖L‖ * epsilon + 2 * (P n).real {ω | epsilon < ‖X n ω - Y n ω‖} := by
    rw [← hmu n, ← hnu n]
    exact norm_charFunDual_map_sub_le' (P n) (hX n) (hY n) L hepsilon.le
  have hl : Tendsto (fun n => ‖L‖ * epsilon + 2 * (P n).real {ω | epsilon < ‖X n ω - Y n ω‖})
      atTop (𝓝 (‖L‖ * epsilon)) := by
    simpa only [mul_zero, add_zero] using
      tendsto_const_nhds.add ((hclose epsilon hepsilon).const_mul 2)
  have hd := ge_of_tendsto hl (Eventually.of_forall hb)
  calc
    _ ≤ ‖L‖ * epsilon := hd
    _ ≤ (‖L‖ + 1) * epsilon := by nlinarith [hepsilon.le]
    _ = 0 + r := by dsimp [epsilon]; field_simp; ring

end Proximity

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The pair law of the initial state and the endpoint of the reverse solution. -/
theorem prod_map_reverseEndpointPair_eq_compProd (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    {eta : ℝ} (heta : 0 ≤ eta) {a b : ℝ} (hab : a ≤ b) (mu : Measure E) [IsProbabilityMeasure mu] :
    (mu.prod (vectorPathLaw hab ι)).map
      (fun p => (p.1, reverseSolutionPath prior hD hm heta hab p ⟨b, hab, le_rfl⟩)) =
      mu ⊗ₘ reverseTransitionKernel prior hD hm heta hab := by
  have hs := measurable_reverseSolutionPath_eval prior hD hm heta hab ⟨b, hab, le_rfl⟩
  apply Measure.ext_of_lintegral
  intro f hf
  have hg : Measurable (fun p : E × VectorPath a b ι =>
      f (p.1, reverseSolutionPath prior hD hm heta hab p ⟨b, hab, le_rfl⟩)) :=
    hf.comp (measurable_fst.prodMk hs)
  rw [lintegral_map hf (measurable_fst.prodMk hs), lintegral_prod _ hg.aemeasurable,
    Measure.lintegral_compProd hf]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun w : VectorPath a b ι =>
      reverseSolutionPath prior hD hm heta hab (x, w) ⟨b, hab, le_rfl⟩) :=
    hs.comp measurable_prodMk_left
  rw [reverseTransitionKernel_apply,
    lintegral_map (f := fun y => f (x, y)) (hf.comp measurable_prodMk_left) hx]

/-- Pair-law identification on `[a, b]`, `a < b`: started from `q_a`, the strength-one
reverse solution has the Gaussian-channel pair law. -/
theorem outputLaw_compProd_reverseTransitionKernel_one_eq_chanPair
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    {a b : ℝ} (hab : a < b) :
    Channel.outputLaw prior a ⊗ₘ reverseTransitionKernel prior hD hm zero_le_one hab.le =
      chanPair prior a (b - a) := by
  let P (n : ℕ) := dyadicResamplingHistoryLaw prior 1 hab.le n (2^n)
  have : ∀ n, IsProbabilityMeasure (P n) := by
    intro n
    dsimp [P, dyadicResamplingHistoryLaw]
    infer_instance
  let X (n : ℕ) (h : RecordedHistory (E × VectorPath a b ι) E (2^n)) : E × E :=
    ((recordedBase (2^n) h).1,
      resamplingNodeState 1 (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n)
        (Fin.last (2^n)) h)
  let Y (n : ℕ) (h : RecordedHistory (E × VectorPath a b ι) E (2^n)) : E × E :=
    ((recordedBase (2^n) h).1,
      resamplingReferencePath prior hD hm zero_le_one hab.le n h ⟨b, hab.le, le_rfl⟩)
  have hX (n : ℕ) : Measurable (X n) :=
    (measurable_fst.comp (measurable_recordedBase _)).prodMk
      (measurable_resamplingNodeState _ _ _ _)
  have hY (n : ℕ) : Measurable (Y n) :=
    (measurable_fst.comp (measurable_recordedBase _)).prodMk
      ((ContinuousMap.measurable_eval _).comp
        (measurable_resamplingReferencePath prior hD hm zero_le_one hab.le n))
  have hmu (n : ℕ) : (P n).map (X n) = chanPair prior a (b - a) := by
    have h := dyadicResampling_initStatePair_law prior hab n (2^n) le_rfl
    rw [dyadicMeshPoint_last] at h
    exact h
  have hnu (n : ℕ) : (P n).map (Y n) =
      Channel.outputLaw prior a ⊗ₘ reverseTransitionKernel prior hD hm zero_le_one hab.le := by
    rw [← prod_map_reverseEndpointPair_eq_compProd]
    change (P n).map ((fun p => (p.1, reverseSolutionPath prior hD hm zero_le_one hab.le p
      ⟨b, hab.le, le_rfl⟩)) ∘ recordedBase (2^n)) = _
    rw [← Measure.map_map (measurable_fst.prodMk
      (measurable_reverseSolutionPath_eval prior hD hm zero_le_one hab.le _))
      (measurable_recordedBase _)]
    dsimp only [P, dyadicResamplingHistoryLaw]
    rw [resamplingHistoryLaw_base]
  refine (measure_eq_of_varying_proximity' P X Y hX hY hmu hnu ?_).symm
  intro epsilon hepsilon
  apply squeeze_zero (fun _ => measureReal_nonneg) ?_
    (tendsto_resamplingPath_distance_probability prior hD hm zero_le_one hab hepsilon)
  intro n
  apply measureReal_mono (μ := P n)
  intro h hh
  have hnode := resamplingInterpolationPath_dyadic_node (eta := 1) hab n h (Fin.last (2^n))
  have ht : dyadicResamplingTimes hab.le n (Fin.last (2^n)) = (⟨b, hab.le, le_rfl⟩ : Icc a b) := by
    apply Subtype.ext
    exact dyadicMeshPoint_last a b n
  rw [ht] at hnode
  have hn := ContinuousMap.norm_coe_le_norm
    (resamplingInterpolationPath 1 (dyadicMeshWidth a b n) hab.le (dyadicResamplingTimes hab.le n) h -
      resamplingReferencePath prior hD hm zero_le_one hab.le n h) ⟨b, hab.le, le_rfl⟩
  have hxy : ‖X n h - Y n h‖ =
      ‖resamplingNodeState 1 (dyadicMeshWidth a b n) (dyadicResamplingTimes hab.le n)
        (Fin.last (2^n)) h -
        resamplingReferencePath prior hD hm zero_le_one hab.le n h ⟨b, hab.le, le_rfl⟩‖ := by
    simp [X, Y, Prod.norm_def]
  change epsilon < ‖X n h - Y n h‖ at hh
  rw [hxy] at hh
  change epsilon < _
  apply lt_of_lt_of_le hh
  simpa only [ContinuousMap.sub_apply, hnode] using hn

/-- Pair form: started from `q_s`, the strength-one reverse diffusion over `[s, u]` has the
localization coupling at precision `e^{2(u-s)}-1` as the joint law of its endpoints. -/
theorem outputLaw_compProd_reverseTransitionKernel_one
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    {s u : ℝ} (hsu : s < u) :
    Channel.outputLaw prior s ⊗ₘ
        reverseTransitionKernel prior hD hm (zero_le_one : (0 : ℝ) ≤ 1) hsu.le =
      Oracle.localizationCoupling prior s (Real.exp (2 * (u - s)) - 1) := by
  rw [outputLaw_compProd_reverseTransitionKernel_one_eq_chanPair prior hD hm hsu,
    ← Oracle.outputLaw_compProd_localizationKernel,
    ← posteriorResamplingKernel_one_eq_localizationKernel prior s (u - s) (sub_nonneg.mpr hsu.le),
    outputLaw_compProd_oneKernel prior s (u - s) (sub_nonneg.mpr hsu.le)]

/-- The strength-one reverse transition kernel equals the localization kernel almost
everywhere under the channel law. -/
theorem reverseTransitionKernel_one_ae_eq_localizationKernel
    (prior : Measure E) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    {s u : ℝ} (hsu : s < u) :
    ∀ᵐ x ∂(Channel.outputLaw prior s),
      reverseTransitionKernel prior hD hm (zero_le_one : (0 : ℝ) ≤ 1) hsu.le x =
        Oracle.localizationKernel prior s (Real.exp (2 * (u - s)) - 1) x := by
  apply Kernel.ae_eq_of_compProd_eq
  rw [outputLaw_compProd_reverseTransitionKernel_one prior hD hm hsu,
    Oracle.outputLaw_compProd_localizationKernel]

end SqrtDiffusion.Algorithm.V3KL.Aux
