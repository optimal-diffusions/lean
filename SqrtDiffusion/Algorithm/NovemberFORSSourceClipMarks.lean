import SqrtDiffusion.Algorithm.NovemberFORSSourceBootstrap
import SqrtDiffusion.Algorithm.NovemberFORSSourceSymmetricClip

/-! The error from actually clipping an unbounded score mark is controlled
by a high exponential moment, with the crucial exp(-ell·B) gain, not an
additive constant. The bounded clipped reference can then be replaced by
its Gaussian proposal, for nonnegative tests. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω : Type*} [MeasurableSpace Ω]

def sourceClip (B w : ℝ) : ℝ := max (-B) (min B w)

theorem sourceClip_mem {B : ℝ} (hB : 0≤B) (w : ℝ) : |sourceClip B w| ≤ B :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem sourceClip_abs_difference {B : ℝ} (hB : 0≤B) (w : ℝ) :
    |w-sourceClip B w| = max (|w|-B) 0 := by
  by_cases h₁ : w ≤ -B
  · have hwb : w≤B := by linarith
    rw [sourceClip,min_eq_right hwb,max_eq_left h₁,abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith),max_eq_left (by linarith)]
    ring
  · by_cases h₂ : B≤w
    · rw [sourceClip,min_eq_left h₂,max_eq_right (by linarith),
        abs_of_nonneg (by linarith),abs_of_nonneg (by linarith),max_eq_left (by linarith)]
    · have hb := le_of_not_ge h₁
      have hb' := le_of_not_ge h₂
      rw [sourceClip,min_eq_right hb',max_eq_right hb,sub_self,abs_zero,
        max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨hb,hb'⟩))]

theorem sourceClip_measurable (B : ℝ) : Measurable (sourceClip B) :=
  measurable_const.max (measurable_const.min measurable_id)

/-- Jensen first over the actual mark law; the argument and the governing
exponential moment are not required to be bounded. -/
theorem clip_mean_loss (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : Ω → ℝ) (hm : Measurable w) (hi : Integrable w μ)
    {B k ell : ℝ} (hB : 0≤B) (hk : 0≤k) (hℓ : k≤ell)
    (hE : Integrable (fun x=>Real.exp (ell*|w x|)) μ) :
    Real.exp (k*|(∫ x,w x ∂μ)-(∫ x,sourceClip B (w x) ∂μ)|) - 1 ≤
      Real.exp (-ell*B)*(∫ x,Real.exp (ell*|w x|) ∂μ) := by
  let c := fun x=> sourceClip B (w x)
  let f := fun x=> |w x - c x|
  have hcM : Measurable c := (sourceClip_measurable B).comp hm
  have hcI : Integrable c μ := fors_integrable_of_bound μ hcM (fun x=>sourceClip_mem hB _)
  have hfM : Measurable f := continuous_abs.measurable.comp (hm.sub hcM)
  have hfI : Integrable f μ := (hi.sub hcI).abs
  have hfn (x : Ω) : f x = max (|w x|-B) 0 := sourceClip_abs_difference hB _
  have hfn' (x : Ω) : f x ≤ |w x| := by
    rw [hfn]; exact max_le (by linarith) (abs_nonneg _)
  have hdom (x : Ω) : Real.exp (k*f x) ≤ Real.exp (ell*|w x|) :=
    Real.exp_le_exp.mpr <| (mul_le_mul_of_nonneg_left (hfn' x) hk).trans
      (mul_le_mul_of_nonneg_right hℓ (abs_nonneg _))
  have hcf : Integrable (fun x=>Real.exp (k*f x)) μ :=
    hE.mono' (measurable_const.mul hfM).exp.aestronglyMeasurable (.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]; exact hdom x)
  have hJ := Posterior.exp_integral_le_integral_exp_real (fun x=>k*f x) (hfI.const_mul _) hcf
  rw [integral_const_mul] at hJ
  have hn := norm_integral_le_integral_norm (μ:=μ) (f:=fun x=>w x - c x)
  change ‖∫ x,w x-c x ∂μ‖ ≤ ∫ x,‖w x-c x‖ ∂μ at hn
  simp_rw [Real.norm_eq_abs] at hn
  rw [integral_sub hi hcI] at hn
  have hL := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn hk)).trans hJ
  have he := integral_mono (hcf.sub (integrable_const (1:ℝ))) (hE.const_mul (Real.exp (-ell*B)))
    (fun x=>by change Real.exp (k*f x)-1≤Real.exp (-ell*B)*Real.exp (ell*|w x|); rw [hfn]; exact exp_clip_excess_le (w x) B k ell hB hk hℓ)
  change (∫ x,Real.exp (k*f x)-1 ∂μ) ≤ ∫ x,Real.exp (-ell*B)*Real.exp (ell*|w x|) ∂μ at he
  rw [integral_sub hcf (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul,integral_const_mul] at he
  change Real.exp (k*|(∫ x,w x ∂μ)-(∫ x,c x ∂μ)|)-1≤_
  linarith only [hL,he]

/-- A bounded log tilt costs only exp(2B) times a *nonnegative error*,
so applying this to exp(k·|h|)−1 does not introduce a constant floor. -/
theorem bounded_tilt_expectation (q : Measure Ω) [IsProbabilityMeasure q]
    (c f : Ω → ℝ) (hc : Measurable c) (hf : Measurable f) {B : ℝ}
    (hb : ∀ x,|c x|≤B) (hfi : Integrable f q) (hfn : ∀ x,0≤f x) :
    Integrable f (q.tilted c) ∧ (∫ x,f x ∂q.tilted c) ≤ Real.exp (2*B)*(∫ x,f x ∂q) := by
  let Z := ∫ x,Real.exp (c x) ∂q
  let r := fun x=> Real.exp (c x)/Z
  have hZlow := (fors_partition_bounds q hc hb).1
  have hZ : 0<Z := (Real.exp_pos _).trans_le hZlow
  have hrM : Measurable r := hc.exp.div_const _
  have hr0 (x : Ω) : 0≤r x := div_nonneg (Real.exp_nonneg _) hZ.le
  have hr1 (x : Ω) : r x ≤ Real.exp (2*B) := by
    have hu := (abs_le.mp (hb x)).2
    apply (div_le_iff₀ hZ).mpr
    apply (Real.exp_le_exp.mpr hu).trans
    have he := mul_le_mul_of_nonneg_left hZlow (Real.exp_nonneg (2*B))
    rw [←Real.exp_add,show 2*B+-B=B by ring] at he
    exact he
  have hi : Integrable (fun x=>r x * f x) q := (hfi.const_mul (Real.exp (2*B))).mono'
    (hrM.mul hf).aestronglyMeasurable (.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hr0 x) (hfn x))]
      exact mul_le_mul_of_nonneg_right (hr1 x) (hfn x))
  have he := integral_mono hi (hfi.const_mul (Real.exp (2*B)))
    (fun x=>mul_le_mul_of_nonneg_right (hr1 x) (hfn x))
  rw [integral_const_mul] at he
  exact ⟨(fors_integrable_withDensity_ofReal_iff q hrM hr0 _).mpr hi,
    (fors_integral_withDensity_ofReal q hrM hr0 f).trans_le he⟩

end SqrtDiffusion.Simulation.CCDR
