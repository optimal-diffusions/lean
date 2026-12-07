import SqrtDiffusion.Algorithm.NovemberFORSHeatRatioCalculus
import SqrtDiffusion.Algorithm.NovemberFORSGaussianPathTape
import SqrtDiffusion.Algorithm.NovemberPaperCappedFORSMarks
import SqrtDiffusion.Algorithm.Execution.ExactVarianceScore
import SqrtDiffusion.Diffusion.PosteriorLinearGrowth
import SqrtDiffusion.Diffusion.TruncatedReverseField
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Fundamental theorem for the actual untruncated FORS score mark

Integrating the directional derivative along the raw interpolation path
recovers the logarithmic density ratio up to an additive constant *independent
of the candidate*. The endpoint of the path at time zero is anchor + noise;
it is not the anchor alone. -/

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Simulation
open scoped RealInnerProductSpace ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem factor_heatDenoiser_eq (prior : Measure V) [IsFiniteMeasure prior] (u : ℝ) (x : V) :
    heatDenoiser prior u x =
      Oracle.noiseScale u • Channel.posteriorMean prior u ((Oracle.noiseScale u)⁻¹ • x) := by
  rw [heatDenoiser, Oracle.physicalScore, ← Oracle.noiseScale_sq]
  have hsq : Oracle.noiseScale u ^ 2 * (Oracle.noiseScale u)⁻¹ = Oracle.noiseScale u := by
    field_simp
  rw [smul_smul, hsq, smul_sub, smul_smul, mul_inv_cancel₀ (Oracle.noiseScale_pos u).ne', one_smul]
  abel

theorem continuous_heatDenoiser_at_clock (prior : Measure V) [IsProbabilityMeasure prior]
    (hm : MemLp id 2 prior) (u : ℝ) : Continuous (heatDenoiser prior u) := by
  have hc : Continuous (fun z : V => Channel.posteriorMean prior u z) :=
    (Diffusion.continuous_posteriorMean_joint prior hm).comp (continuous_const.prodMk continuous_id)
  simp only [funext (factor_heatDenoiser_eq prior u)]
  exact (hc.comp (continuous_id.const_smul ((Oracle.noiseScale u)⁻¹))).const_smul (Oracle.noiseScale u)

/-- Exact, untruncated directional score, with the programmed order of inner-product arguments. -/
def truePathWeight (prior : Measure V) [IsFiniteMeasure prior] (v u : ℝ) (y : V)
    (w : V × V) : ℝ :=
  (Oracle.noiseVariance u)⁻¹ * ⟪w.2,heatDenoiser prior u w.1 - heatDenoiser prior v y⟫

/-- True score mark on one raw execution tape with a fixed physical candidate. -/
def truePathMark (prior : Measure V) [IsFiniteMeasure prior] (v u : ℝ) (y g : V)
    (τ : ℝ) (x : V) (w : FactorTape d) : ℝ :=
  truePathWeight prior v u y (candidateTapePathPair g τ (x,w))

theorem continuous_truePathWeight (prior : Measure V) [IsProbabilityMeasure prior]
    (hm : MemLp id 2 prior) (v u : ℝ) (y : V) : Continuous (truePathWeight prior v u y) := by
  exact continuous_const.mul (continuous_snd.inner (((continuous_heatDenoiser_at_clock prior hm u).comp
    continuous_fst).sub continuous_const))

/-- The chain rule and FTC, before *any* of the normal randomizations.
The claim holds for every fixed candidate, noise, and anchor. -/
theorem truePathWeight_time_integral (prior : Measure V) [IsProbabilityMeasure prior]
    (hm : MemLp id 2 prior) {v u : ℝ} (hu : v < u) (y x z anchor : V) :
    (∫ r, truePathWeight prior v u y (factorPathPair r (x,z,anchor)) ∂uniformCoin) =
      unnormalizedHeatLogRatio prior v u y x -
        unnormalizedHeatLogRatio prior v u y (anchor+z) := by
  let L := unnormalizedHeatLogRatio prior v u y
  let p := fun r : ℝ => (factorPathPair r (x,z,anchor)).1
  let w := fun r : ℝ => truePathWeight prior v u y (factorPathPair r (x,z,anchor))
  have hd (r : ℝ) : HasDerivAt (fun q => L (p q)) (w r) r := by
    have h := (hasFDerivAt_unnormalizedHeatLogRatio prior hm v u hu y (p r)).comp_hasDerivAt r
      (hasDerivAt_factorPath x anchor z r)
    simpa only [L,p,w,truePathWeight,factorPathPair,Function.comp_def, smul_apply,
      innerSL_apply_apply,smul_eq_mul,real_inner_comm (heatDenoiser prior u _ - heatDenoiser prior v y)] using h
  have hc : Continuous w := (continuous_truePathWeight prior hm v u y).comp (by
    dsimp only [factorPathPair,a,b,adot,bdot]
    fun_prop)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable 0 1)
  change (∫ r in Icc (0:ℝ) 1, w r) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1), H]
  simp [L,p,factorPathPair,path_coefficients_one.1,path_coefficients_one.2,
    path_coefficients_zero.1,path_coefficients_zero.2]

private theorem memLp_factor_time {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun w : FactorTape d => f w.1) ⊤ (factorLaw d) := by
  have h : MemLp f ⊤ uniformCoin := by
    obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0:ℝ) 1) hf.continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' measurableSet_Icc).2
      (.of_forall fun r hr => hC r hr))
  exact h.comp_fst _

private theorem memLp_factor_pair (x g : V) (τ : ℝ) :
    MemLp (fun w : FactorTape d => (candidateTapePathPair g τ (x,w)).1) 2 (factorLaw d) ∧
    MemLp (fun w : FactorTape d => (candidateTapePathPair g τ (x,w)).2) 2 (factorLaw d) := by
  let G := stdGaussian V
  have hG : MemLp (id : V → V) 2 G := IsGaussian.memLp_two_id
  have hz : MemLp (fun w : FactorTape d => Real.sqrt (τ/2) • w.2.1) 2 (factorLaw d) :=
    ((hG.comp_fst G).comp_snd uniformCoin).const_smul (Real.sqrt (τ/2))
  have ha : MemLp (fun w : FactorTape d => g+Real.sqrt (τ/2) • w.2.2) 2 (factorLaw d) :=
    (memLp_const g).add (((hG.comp_snd G).comp_snd uniformCoin).const_smul (Real.sqrt (τ/2)))
  have hca : Continuous a := by unfold a; fun_prop
  have hcb : Continuous b := by unfold b; fun_prop
  have hcd : Continuous adot := by unfold adot; fun_prop
  have hce : Continuous bdot := by unfold bdot; fun_prop
  have hx : MemLp (fun _ : FactorTape d => x) 2 (factorLaw d) := memLp_const x
  have hw₀ := (memLp_factor_time (d:=d) hca).smul (r:=2) hx
  have hw₁ := (memLp_factor_time (d:=d) (f:=fun r=>1-a r) (continuous_const.sub hca)).smul (r:=2) ha
  have hw₂ := (memLp_factor_time (d:=d) hcb).smul (r:=2) hz
  have hv₀ := (memLp_factor_time (d:=d) hcd).smul (r:=2) (hx.sub ha)
  have hv₁ := (memLp_factor_time (d:=d) hce).smul (r:=2) hz
  exact ⟨(hw₀.add hw₁).add hw₂, hv₀.add hv₁⟩

/-- A square-integrable path point gives a square-integrable denoiser, by
the existing linear-growth estimate. No compact-support hypothesis is needed. -/
private theorem memLp_heatDenoiser {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (prior : Measure V) [IsProbabilityMeasure prior] {D : ℝ}
    (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (u : ℝ) {p : Ω → V} (hp : MemLp p 2 μ) :
    MemLp (fun w => heatDenoiser prior u (p w)) 2 μ := by
  let z := fun w => (Oracle.noiseScale u)⁻¹ • p w
  have hz : MemLp z 2 μ := hp.const_smul ((Oracle.noiseScale u)⁻¹)
  have hc : Continuous (fun x : V => Channel.posteriorMean prior u x) :=
    (Diffusion.continuous_posteriorMean_joint prior (Diffusion.memLp_prior_of_nn_moment prior hm)).comp
      (continuous_const.prodMk continuous_id)
  have h : MemLp (fun w => Channel.posteriorMean prior u (z w)) 2 μ :=
    (((hz.norm.add (memLp_const (Diffusion.signalGrowthRadius u D))).add (memLp_const 1)).const_mul 6).mono'
      (hc.measurable.comp_aemeasurable hz.aemeasurable).aestronglyMeasurable
      (.of_forall fun w => Diffusion.posteriorMean_linear_growth prior hD hm u le_rfl (z w))
  have he : (fun w => heatDenoiser prior u (p w)) =
      Oracle.noiseScale u • fun w => Channel.posteriorMean prior u (z w) := by
    funext w
    exact factor_heatDenoiser_eq prior u (p w)
  rw [he]
  exact h.const_smul _

theorem truePathMark_integrable (prior : Measure V) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    (v u : ℝ) (y g : V) (τ : ℝ) (x : V) :
    Integrable (truePathMark prior v u y g τ x) (factorLaw d) := by
  obtain ⟨hp,hv⟩ := memLp_factor_pair x g τ
  have hf := (memLp_heatDenoiser prior hD hm u hp).sub (memLp_const (heatDenoiser prior v y))
  have hi := hv.norm.integrable_mul hf.norm
  apply Integrable.const_mul _ (c:=(Oracle.noiseVariance u)⁻¹)
  exact hi.mono' (hv.aestronglyMeasurable.inner hf.aestronglyMeasurable)
    (.of_forall fun w => abs_real_inner_le_norm _ _)

/-- The candidate-independent anchoring constant on the raw independent
normal pair. The integrability of the anchor log-ratio is a consequence
of the FTC and the integrability of the true directional mark. -/
theorem truePathMark_integral (prior : Measure V) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    {v u : ℝ} (hu : v < u) (y g : V) (τ : ℝ) (x : V) :
    let L := unnormalizedHeatLogRatio prior v u y
    (∫ w, truePathMark prior v u y g τ x w ∂factorLaw d) =
      L x - ∫ z : V × V, L ((g+Real.sqrt (τ/2) • z.2)+Real.sqrt (τ/2) • z.1)
        ∂(stdGaussian V).prod (stdGaussian V) := by
  intro L
  let G := (stdGaussian V).prod (stdGaussian V)
  let W := truePathMark prior v u y g τ x
  let A := fun z : V × V => L ((g+Real.sqrt (τ/2) • z.2)+Real.sqrt (τ/2) • z.1)
  have hI : Integrable W (uniformCoin.prod G) := truePathMark_integrable prior hD hm v u y g τ x
  have h (z : V × V) : (∫ r, W (r,z) ∂uniformCoin) = L x-A z :=
    truePathWeight_time_integral prior (Diffusion.memLp_prior_of_nn_moment prior hm) hu y x
      (Real.sqrt (τ/2) • z.1) (g+Real.sqrt (τ/2) • z.2)
  have hdiff : Integrable (fun z => L x-A z) G := hI.integral_prod_right.congr
    (.of_forall fun z => h z)
  have hA : Integrable A G := by
    exact ((integrable_const (L x)).sub hdiff).congr (.of_forall fun z => sub_sub_cancel _ _)
  change (∫ w, W w ∂uniformCoin.prod G) = _
  rw [integral_prod_symm _ hI]
  simp_rw [h]
  change (∫ z, L x - A z ∂G) = L x - ∫ z, A z ∂G
  rw [integral_sub (integrable_const (L x)) hA]
  simp only [integral_const,probReal_univ,one_smul]

/-- The random starting point is itself a draw from the very same physical
proposal Gaussian. This is a marginal statement, not a coupling of the
starting point to the candidate. -/
theorem truePath_start_hasLaw (g : V) {τ : ℝ} (hτ : 0 ≤ τ) :
    HasLaw (fun z : V × V => (g+Real.sqrt (τ/2) • z.2)+Real.sqrt (τ/2) • z.1)
      (CCDR.forsGaussian g τ) ((stdGaussian V).prod (stdGaussian V)) := by
  let A := fun z : V × V => (g+Real.sqrt (τ/2) • z.2)+Real.sqrt (τ/2) • z.1
  have hA : Measurable A := by dsimp [A]; fun_prop
  have h := measurePreserving_fst.fun_comp_hasLaw (factorPathPair_raw_hasLaw g 0 hτ)
  have hA' : (fun w : V × V × V => (factorPathPair 0 (drawPathInput g τ w)).1) =
      A ∘ Prod.snd := by
    funext w
    simp only [factorPathPair,drawPathInput,path_coefficients_zero.1,path_coefficients_zero.2,
      zero_smul,sub_zero,one_smul,zero_add]
    rfl
  refine ⟨hA.aemeasurable, ?_⟩
  have hmap := h.map_eq
  change Measure.map (fun w : V × V × V => (factorPathPair 0 (drawPathInput g τ w)).1) _ = _ at hmap
  rw [hA',←Measure.map_map hA measurable_snd,measurePreserving_snd.map_eq] at hmap
  exact hmap

/-- The true untruncated mark averages exactly to the heat/proposal log
ratio centered under the physical proposal. Both the time and Gaussian marks
are those of the factor program; the equality is pointwise in the candidate. -/
theorem truePathMark_integral_centered (prior : Measure V) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal D)
    {v u : ℝ} (hu : v < u) (y g : V) {τ : ℝ} (hτ : 0 ≤ τ) (x : V) :
    (∫ w, truePathMark prior v u y g τ x w ∂factorLaw d) =
      unnormalizedHeatLogRatio prior v u y x -
        ∫ z, unnormalizedHeatLogRatio prior v u y z ∂CCDR.forsGaussian g τ := by
  rw [truePathMark_integral prior hD hm hu]
  congr 1
  apply (truePath_start_hasLaw g hτ).integral_comp (f := unnormalizedHeatLogRatio prior v u y)
  have hc : Continuous (unnormalizedHeatLogRatio prior v u y) :=
    continuous_iff_continuousAt.mpr fun z => (hasFDerivAt_unnormalizedHeatLogRatio prior
      (Diffusion.memLp_prior_of_nn_moment prior hm) v u hu y z).continuousAt
  exact hc.aestronglyMeasurable

/-- Applying the program's clipping/affine acceptance map to the unclipped
true score mark recovers the literal finite-interpreter weight. -/
theorem truePathMark_exactVarianceScore (prior : Measure V) [IsFiniteMeasure prior]
    (B v u : ℝ) (y g : V) (τ : ℝ) (x : V) (w : FactorTape d) :
    physicalFORSWeight B u τ (SqrtDiffusion.Algorithm.Execution.exactVarianceScore prior)
      g (heatDenoiser prior v y) x w =
      (B+max (-B) (min B (truePathMark prior v u y g τ x w)))/(2*B) := by
  simp only [physicalFORSWeight, truePathMark, truePathWeight, candidateTapePathPair,
    factorPathPair, heatDenoiser, SqrtDiffusion.Algorithm.Execution.exactVarianceScore_at_time]

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
