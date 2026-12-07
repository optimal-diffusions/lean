import SqrtDiffusion.Algorithm.NovemberFORSSourceClipMarks

/-! Relative clipping accuracy on the actual normalized tilted reference.
Only the raw mark exponential moment is assumed. In particular a reverse
density moment or a per-row entropy estimate is not an input. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

def markMean (μ : Measure A) (W : Ω → A → ℝ) (x : Ω) : ℝ := ∫ z,W x z ∂μ
def clippedMean (μ : Measure A) (B : ℝ) (W : Ω → A → ℝ) (x : Ω) : ℝ :=
  ∫ z,sourceClip B (W x z) ∂μ

theorem clippedMean_measurable (μ : Measure A) [IsProbabilityMeasure μ] (B : ℝ) (W : Ω → A → ℝ)
    (hm : Measurable (Function.uncurry W)) : Measurable (clippedMean μ B W) :=
  ((sourceClip_measurable B).comp hm).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace Ω] in
theorem clippedMean_abs_le (μ : Measure A) [IsProbabilityMeasure μ] {B : ℝ} (hB : 0≤B)
    (W : Ω → A → ℝ) (x : Ω) : |clippedMean μ B W x|≤B := by
  have h := norm_integral_le_integral_norm (μ:=μ) (f:=fun z=>sourceClip B (W x z))
  simp_rw [Real.norm_eq_abs] at h
  have hi := integral_mono_of_nonneg (.of_forall (fun z=>abs_nonneg (sourceClip B (W x z))))
    (integrable_const (μ:=μ) B) (.of_forall (fun z=>sourceClip_mem hB (W x z)))
  simpa only [clippedMean,integral_const,probReal_univ,one_smul] using h.trans hi

set_option maxHeartbeats 1200000 in
/-- C.1/F.3: the expectation of the squared-ratio envelope *minus one*
retains the small clipping factor. All mark sections are handled a.e. -/
theorem source_clipping_partition_bound (q : Measure Ω) [IsProbabilityMeasure q]
    (μ : Measure A) [IsProbabilityMeasure μ] (W : Ω → A → ℝ)
    (hm : Measurable (Function.uncurry W)) {B ell : ℝ} (hB : 0≤B) (hℓ : 4≤ell)
    (hi : Integrable (fun p : Ω × A => Real.exp (ell*|W p.1 p.2|)) (q.prod μ)) :
    let c := clippedMean μ B W
    let h := fun x=> markMean μ W x - c x
    let R := q.tilted c
    let M := ∫ p : Ω × A,Real.exp (ell*|W p.1 p.2|) ∂q.prod μ
    Integrable (fun x=> Real.exp (4*|h x|)) R ∧
      (∫ x,Real.exp (4*|h x|) ∂R) ≤ 1+Real.exp ((2-ell)*B)*M := by
  intro c h R M
  let U := fun p : Ω × A => Real.exp (ell*|W p.1 p.2|)
  let m := fun x=>∫ z,U (x,z) ∂μ
  let f := fun x=>Real.exp (4*|h x|)-1
  have hcM := clippedMean_measurable μ B W hm
  have hfm : Measurable f := ((measurable_const.mul (continuous_abs.measurable.comp
    (hm.stronglyMeasurable.integral_prod_right'.measurable.sub hcM))).exp).sub_const 1
  have hf0 (x : Ω) : 0≤f x := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hcB := clippedMean_abs_le μ hB W
  have hwI : Integrable (Function.uncurry W) (q.prod μ) := hi.mono' hm.aestronglyMeasurable (.of_forall fun p => by
    rw [Real.norm_eq_abs]
    have ha := abs_nonneg (W p.1 p.2)
    have hm' := mul_le_mul_of_nonneg_right hℓ ha
    change |W p.1 p.2| ≤ Real.exp (ell*|W p.1 p.2|)
    linarith only [ha,hm',Real.add_one_le_exp (ell*|W p.1 p.2|)])
  have hmi : Integrable m q := hi.integral_prod_left
  have hdom : ∀ᵐ x ∂q, f x ≤ Real.exp (-ell*B)*m x := by
    filter_upwards [hwI.prod_right_ae,hi.prod_right_ae] with x hx hz
    exact clip_mean_loss μ (W x) hm.of_uncurry_left hx hB (by norm_num) hℓ hz
  have hfI : Integrable f q := (hmi.const_mul (Real.exp (-ell*B))).mono' hfm.aestronglyMeasurable (by
    filter_upwards [hdom] with x hx
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hf0 x),Pi.mul_apply] using hx)
  obtain ⟨hIf,hR⟩ := bounded_tilt_expectation q c f hcM hfm hcB hfI hf0
  have hQ := integral_mono_ae hfI (hmi.const_mul (Real.exp (-ell*B))) hdom
  rw [integral_const_mul] at hQ
  have hmM : (∫ x,m x ∂q)=M := (integral_prod U hi).symm
  rw [hmM] at hQ
  have hR' := hR.trans (mul_le_mul_of_nonneg_left hQ (Real.exp_nonneg _))
  rw [←mul_assoc,←Real.exp_add,show 2*B+(-ell*B)=(2-ell)*B by ring] at hR'
  have hci : Integrable (fun x=>Real.exp (c x)) q := fors_integrable_exp_of_bound q hcM (fun x=>(abs_le.mp (hcB x)).2)
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted hci
  have hsum : (fun x=>Real.exp (4*|h x|)) = fun x=>f x+1 := by funext x; dsimp [f]; ring
  rw [hsum,integral_add hIf (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul]
  exact ⟨hIf.add (integrable_const _),by linarith only [hR']⟩

set_option maxHeartbeats 1200000 in
/-- Both density moments against their correct laws, and the *finite
forward KL itself*; the only hypothesis on the error is the uncut mark
moment, not a KL or chi-square premise. -/
theorem source_clipped_true_row_KL (q : Measure Ω) [IsProbabilityMeasure q]
    (μ : Measure A) [IsProbabilityMeasure μ] (W : Ω → A → ℝ)
    (hm : Measurable (Function.uncurry W)) {B ell : ℝ} (hB : 0≤B) (hℓ : 4≤ell)
    (hi : Integrable (fun p : Ω × A => Real.exp (ell*|W p.1 p.2|)) (q.prod μ)) :
    let c := clippedMean μ B W
    let h := fun x=> markMean μ W x - c x
    let R := q.tilted c
    let P := q.tilted (markMean μ W)
    let r := fun x=> Real.exp (h x)/(∫ y,Real.exp (h y) ∂R)
    let e := Real.exp ((2-ell)*B)*(∫ p : Ω × A,Real.exp (ell*|W p.1 p.2|) ∂q.prod μ)
    P = R.withDensity (fun x=>ENNReal.ofReal (r x)) ∧
    Integrable (fun x=>(r x)^2) R ∧ Integrable (fun x=>(r x)⁻¹^2) P ∧
    (∫ x,(r x)^2 ∂R) ≤ 1+e ∧ (∫ x,(r x)⁻¹^2 ∂P) ≤ 1+e ∧
    klDiv P R ≠ ∞ ∧ (klDiv P R).toReal ≤ e := by
  intro c h R P r e
  have hcM := clippedMean_measurable μ B W hm
  have hhM : Measurable h := hm.stronglyMeasurable.integral_prod_right'.measurable.sub hcM
  have hcB := clippedMean_abs_le μ hB W
  have hci : Integrable (fun x=>Real.exp (c x)) q := fors_integrable_exp_of_bound q hcM (fun x=>(abs_le.mp (hcB x)).2)
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted hci
  have hPR : R.tilted h = P := by
    change (q.tilted c).tilted h = q.tilted (markMean μ W)
    rw [tilted_tilted hci]
    congr 1
    funext x; change c x+(markMean μ W x - c x)=markMean μ W x; ring
  have ⟨hI,hU⟩ := source_clipping_partition_bound q μ W hm hB hℓ hi
  obtain ⟨hr2,hs2,hF,hS⟩ := tilt_symmetric_second_moment R h hhM hI
  have hhi : Integrable (fun x=>Real.exp (h x)) R := hI.mono' hhM.exp.aestronglyMeasurable (.of_forall fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith only [le_abs_self (h x),abs_nonneg (h x)]))
  let : IsProbabilityMeasure P := hPR ▸ isProbabilityMeasure_tilted hhi
  have hp : P = R.withDensity (fun x=>ENNReal.ofReal (r x)) := hPR.symm
  have hr0 (x : Ω) : 0≤r x := div_nonneg (Real.exp_nonneg _) (integral_nonneg fun _=>Real.exp_nonneg _)
  have hrM : Measurable r := hhM.exp.div_const _
  have he : 0≤e := mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _=>Real.exp_nonneg _)
  have hfe : (∫ x,(r x)^2 ∂R)≤1+e := hF.trans hU
  have hfe' : (∫ x,(r x)^2 ∂R)≤Real.exp e := by linarith only [hfe, Real.add_one_le_exp e]
  have hkl := fors_kl_reference_transfer P P R r hrM hr0 hp hr2 he hfe' (by simp)
  rw [klDiv_self] at hkl
  rw [hPR] at hs2 hS
  exact ⟨hp,hr2,hs2,hfe,hS.trans hU,hkl.1,by simpa using hkl.2⟩

end SqrtDiffusion.Simulation.CCDR
