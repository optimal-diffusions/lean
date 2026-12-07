import SqrtDiffusion.Algorithm.NovemberFORSSourceClipMoment
import Mathlib.MeasureTheory.Function.L2Space

/-! Reverse chi-square transport in CCDR F.3. To go from the clipped
reference to the true heat row one needs the squared density of the
clipped law against the true one, not its transpose. -/
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

theorem reciprocal_density (P R : Measure Ω) (r : Ω → ℝ) (hm : Measurable r)
    (hp : ∀ x,0<r x) (hP : P=R.withDensity (fun x=>ENNReal.ofReal (r x))) :
    R = P.withDensity (fun x=>ENNReal.ofReal ((r x)⁻¹)) := by
  have hsM : Measurable (fun x => (r x)⁻¹) := hm.inv
  rw [hP,←withDensity_mul R hm.ennreal_ofReal hsM.ennreal_ofReal]
  have he : (fun x=> ENNReal.ofReal (r x) * ENNReal.ofReal ((r x)⁻¹)) = (fun _=>1) := by
    funext x
    rw [←ENNReal.ofReal_mul (hp x).le,mul_inv_cancel₀ (hp x).ne',ENNReal.ofReal_one]
  change R = R.withDensity (fun x=>ENNReal.ofReal (r x)*ENNReal.ofReal ((r x)⁻¹))
  rw [he]
  simp

/-- An actual Cauchy-Schwarz estimate on the changed law, including
integrability on the new side; no absolute continuity gap. -/
theorem reverse_L2_transport (P R : Measure Ω) (s f : Ω → ℝ)
    (hs : Measurable s) (hf : Measurable f) (hs0 : ∀ x,0≤s x) (hf0 : ∀ x,0≤f x)
    (hP : R=P.withDensity (fun x=>ENNReal.ofReal (s x)))
    (hs2 : Integrable (fun x=>(s x)^2) P) (hf2 : Integrable (fun x=>(f x)^2) P) :
    Integrable f R ∧ (∫ x,f x ∂R)^2 ≤ (∫ x,(s x)^2 ∂P)*(∫ x,(f x)^2 ∂P) := by
  have hsL : MemLp s 2 P := (memLp_two_iff_integrable_sq hs.aestronglyMeasurable).mpr hs2
  have hfL : MemLp f 2 P := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
  have hsL' : MemLp s (ENNReal.ofReal (2:ℝ)) P := by simpa using hsL
  have hfL' : MemLp f (ENNReal.ofReal (2:ℝ)) P := by simpa using hfL
  have hi : Integrable (fun x=>s x*f x) P := hsL.integrable_mul hfL
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ:=P) (.of_forall hs0) (.of_forall hf0) hsL' hfL'
  simp_rw [Real.rpow_two,←Real.sqrt_eq_rpow] at hcs
  have hnn : 0 ≤ ∫ x,s x*f x ∂P := integral_nonneg (fun x=>mul_nonneg (hs0 x) (hf0 x))
  have hsq := pow_le_pow_left₀ hnn hcs 2
  rw [mul_pow,Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _),Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _)] at hsq
  rw [hP]
  exact ⟨(fors_integrable_withDensity_ofReal_iff P hs hs0 _).mpr hi,
    by rw [fors_integral_withDensity_ofReal P hs hs0]; exact hsq⟩

set_option maxHeartbeats 1400000 in
/-- The self-consistency inequality used by `clip_bootstrap_integral` now
comes from the actual normalized true and clipped rows. The Gaussian path
lemma supplies `hproj`, and the terminal step only needs the *true* bridge
moment of f². -/
theorem source_true_row_selfBound (q : Measure Ω) [IsProbabilityMeasure q]
    (μ : Measure A) [IsProbabilityMeasure μ] (W : Ω → A → ℝ)
    (hm : Measurable (Function.uncurry W)) {B ell : ℝ} (hB : 0≤B) (hℓ : 4≤ell)
    (hmom : Integrable (fun p : Ω × A => Real.exp (ell*|W p.1 p.2|)) (q.prod μ))
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ x,0≤f x)
    (hf2 : Integrable (fun x=>(f x)^2) (q.tilted (markMean μ W)))
    {C : ℝ} (hC : 0≤C) (hproj :
      (∫ p : Ω × A,Real.exp (ell*|W p.1 p.2|) ∂q.prod μ) ≤ C*(∫ x,f x ∂q)) :
    let R := q.tilted (clippedMean μ B W)
    let P := q.tilted (markMean μ W)
    let e := Real.exp ((2-ell)*B)*(∫ p : Ω × A,Real.exp (ell*|W p.1 p.2|) ∂q.prod μ)
    klDiv P R ≠ ∞ ∧ (klDiv P R).toReal ≤ e ∧
      e^2 ≤ (1+e)*(C^2*Real.exp ((8-2*ell)*B)*(∫ x,(f x)^2 ∂P)) := by
  intro R P e
  let c := clippedMean μ B W
  let h := fun x=>markMean μ W x-c x
  let Z := ∫ y,Real.exp (h y) ∂R
  let r := fun x=>Real.exp (h x)/Z
  have hcM := clippedMean_measurable μ B W hm
  have hcB := clippedMean_abs_le μ hB W
  have hci : Integrable (fun x=>Real.exp (c x)) q := fors_integrable_exp_of_bound q hcM (fun x=>(abs_le.mp (hcB x)).2)
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted hci
  have hhM : Measurable h := hm.stronglyMeasurable.integral_prod_right'.measurable.sub hcM
  obtain ⟨hbase,_⟩ := source_clipping_partition_bound q μ W hm hB hℓ hmom
  have hi : Integrable (fun x=>Real.exp (h x)) R := hbase.mono' hhM.exp.aestronglyMeasurable (.of_forall fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (by linarith only [le_abs_self (h x),abs_nonneg (h x)]))
  have hZ : 0<Z := integral_exp_pos hi
  have hrM : Measurable r := hhM.exp.div_const _
  have hr0 (x : Ω) : 0<r x := div_pos (Real.exp_pos _) hZ
  obtain ⟨hp,_,hs2,_,hS,hKL,hkl⟩ := source_clipped_true_row_KL q μ W hm hB hℓ hmom
  have hR := reciprocal_density P R r hrM hr0 hp
  obtain ⟨hfi,hCS⟩ := reverse_L2_transport P R (fun x=>(r x)⁻¹) f hrM.inv hf
    (fun x=>inv_nonneg.mpr (hr0 x).le) hf0 hR hs2 hf2
  obtain ⟨_,hchange⟩ := bounded_tilt_expectation R (-c) f hcM.neg hf
    (fun x=>by simpa only [Pi.neg_apply,abs_neg] using hcB x) hfi hf0
  have ht : R.tilted (-c) = q := tilted_neg_same hci
  rw [ht] at hchange
  let cst := C*Real.exp ((4-ell)*B)
  have hcc : 0≤cst := mul_nonneg hC (Real.exp_nonneg _)
  have he : 0≤e := mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun _=>Real.exp_nonneg _)
  have hE : e ≤ cst*(∫ x,f x ∂R) := calc
    _ ≤ Real.exp ((2-ell)*B)*(C*(∫ x,f x ∂q)) := mul_le_mul_of_nonneg_left hproj (Real.exp_nonneg _)
    _ ≤ Real.exp ((2-ell)*B)*(C*(Real.exp (2*B)*(∫ x,f x ∂R))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchange hC) (Real.exp_nonneg _)
    _ = _ := by
      dsimp only [cst]
      rw [show (4-ell)*B=(2-ell)*B+2*B by ring,Real.exp_add]; ring
  have hQ := pow_le_pow_left₀ he hE 2
  rw [show (cst*(∫ x,f x ∂R))^2 = cst^2*(∫ x,f x ∂R)^2 by ring] at hQ
  have hsq := hCS.trans (mul_le_mul_of_nonneg_right hS (integral_nonneg fun _=>sq_nonneg _))
  have hconst : cst^2=C^2*Real.exp ((8-2*ell)*B) := by
    dsimp only [cst]; rw [mul_pow,pow_two (Real.exp _),←Real.exp_add]; congr 2; ring
  refine ⟨hKL,hkl,?_⟩
  calc
    _ ≤ cst^2*((1+e)*(∫ x,(f x)^2 ∂P)) := hQ.trans (mul_le_mul_of_nonneg_left hsq (sq_nonneg _))
    _ = (1+e)*(C^2*Real.exp ((8-2*ell)*B)*(∫ x,(f x)^2 ∂P)) := by rw [hconst]; ring

end SqrtDiffusion.Simulation.CCDR
