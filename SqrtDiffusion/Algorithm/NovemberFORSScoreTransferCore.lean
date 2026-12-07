import SqrtDiffusion.Probability.MeasurableEntropyLimit
import SqrtDiffusion.Posterior.RealCenteredTiltMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Measure.Tilted

/-! Relative-entropy transfer via an actual squared relative density.
The proof uses bounded entropy tests, so the destination KL is proved
finite rather than assumed to exist as a real-valued integral. -/
noncomputable section
open MeasureTheory InformationTheory Real
open scoped ENNReal
namespace SqrtDiffusion.Simulation.CCDR

variable {Ω : Type*} [MeasurableSpace Ω]

theorem fors_integrable_of_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ x, |g x| ≤ b) :
    Integrable g μ :=
  (integrable_const b).mono' hg.aestronglyMeasurable (.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hb x)

theorem fors_integrable_exp_of_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ x,g x ≤ b) :
    Integrable (fun x => Real.exp (g x)) μ :=
  fors_integrable_of_bound μ hg.exp (fun x => by
    rw [Real.abs_exp]
    exact Real.exp_le_exp.mpr (hb x))

theorem fors_partition_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {b : ℝ} (hb : ∀ x, |g x| ≤ b) :
    Real.exp (-b) ≤ (∫ x, Real.exp (g x) ∂μ) ∧
      (∫ x, Real.exp (g x) ∂μ) ≤ Real.exp b := by
  have hh (x : Ω) : -b ≤ g x ∧ g x ≤ b := abs_le.mp (hb x)
  have hi := fors_integrable_exp_of_bound μ hg (fun x => (hh x).2)
  exact ⟨by simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (integrable_const (Real.exp (-b))) hi (fun x => Real.exp_le_exp.mpr (hh x).1),
    by simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hi (integrable_const (Real.exp b)) (fun x => Real.exp_le_exp.mpr (hh x).2)⟩

theorem fors_integral_withDensity_ofReal (R : Measure Ω) {r : Ω → ℝ} (hr : Measurable r)
    (hr0 : ∀ x,0 ≤ r x) (g : Ω → ℝ) :
    (∫ x, g x ∂R.withDensity (fun x => ENNReal.ofReal (r x))) = ∫ x,r x*g x ∂R := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ hr.ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hr0 _),smul_eq_mul]

theorem fors_integrable_withDensity_ofReal_iff (R : Measure Ω) {r : Ω → ℝ} (hr : Measurable r)
    (hr0 : ∀ x,0 ≤ r x) (g : Ω → ℝ) :
    Integrable g (R.withDensity (fun x => ENNReal.ofReal (r x))) ↔
      Integrable (fun x => r x*g x) R := by
  rw [integrable_withDensity_iff_integrable_smul' hr.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hr0 _),smul_eq_mul]

set_option maxHeartbeats 2000000 in
/-- Appendix B.10 via an explicit density and bounded tests. Instead of
using a potentially nonintegrable log-likelihood difference, apply the
test `f/2-L/2` and use `2ab≤a²+b²` pointwise. -/
theorem fors_kl_reference_transfer (P Q R : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (r : Ω → ℝ) (hr : Measurable r) (hr0 : ∀ x,0≤r x)
    (hQ : Q = R.withDensity (fun x => ENNReal.ofReal (r x)))
    (hr2 : Integrable (fun x => (r x)^2) R)
    {L : ℝ} (hL0 : 0 ≤ L) (hL : (∫ x,(r x)^2 ∂R) ≤ Real.exp L)
    (hfin : klDiv P Q ≠ ∞) :
    klDiv P R ≠ ∞ ∧
      (klDiv P R).toReal ≤ 2*(klDiv P Q).toReal+L := by
  let C := 2*(klDiv P Q).toReal+L
  have hC : 0 ≤ C := add_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hL0
  have hbnd : klDiv P R ≤ ENNReal.ofReal C := by
    apply Probability.klDiv_le_of_bounded_exp_tests
    intro f hf b hb
    let t := fun x => (f x-L)/2
    let c := Real.exp (-L/2)
    have ht : Measurable t := (hf.sub measurable_const).div_const _
    have htB (x : Ω) : ‖t x‖ ≤ (b+|L|)/2 := by
      rw [Real.norm_eq_abs]
      change |(f x-L)/2| ≤ _
      rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      have hfb : |f x| ≤ b := hb x
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hfb le_rfl)) (by norm_num)
    have htt := Probability.bounded_exp_test_le_klDiv P Q t ht ((b+|L|)/2) htB
    have hTV := (ENNReal.ofReal_le_iff_le_toReal hfin).mp htt
    have hfI := fors_integrable_of_bound P hf (b:=b) hb
    have heI := fors_integrable_exp_of_bound R hf (fun x => (le_abs_self _).trans (hb x))
    have htI := fors_integrable_exp_of_bound Q ht (fun x => (le_abs_self _).trans (htB x))
    have hIntLeft : Integrable (fun x => r x*Real.exp (t x)) R := by
      rw [hQ] at htI
      exact (fors_integrable_withDensity_ofReal_iff R hr hr0 _).mp htI
    have hEq : (∫ x,Real.exp (t x) ∂Q) = ∫ x,r x*Real.exp (t x) ∂R := by
      rw [hQ, fors_integral_withDensity_ofReal R hr hr0]
    have pt (x : Ω) : (2:ℝ)*(r x*Real.exp (t x)) ≤ c^2*(r x)^2+Real.exp (f x) := by
      have ht' : Real.exp (t x) = c*Real.exp (f x/2) := by
        dsimp only [t,c]
        rw [show (f x-L)/2 = -L/2+f x/2 by ring,Real.exp_add]
      have hh : (Real.exp (f x/2))^2 = Real.exp (f x) := by
        rw [pow_two,←Real.exp_add]
        congr 1
        ring
      rw [ht',←hh]
      nlinarith only [sq_nonneg (c*r x-Real.exp (f x/2))]
    have hbQ := integral_mono (hIntLeft.const_mul 2) ((hr2.const_mul (c^2)).add heI) pt
    change (∫ x,(2:ℝ)*(r x*Real.exp (t x)) ∂R) ≤ (∫ x,c^2*(r x)^2+Real.exp (f x) ∂R) at hbQ
    rw [integral_const_mul,integral_add (hr2.const_mul (c^2)) heI,integral_const_mul,←hEq] at hbQ
    have hc : c^2*Real.exp L=1 := by
      dsimp only [c]
      rw [pow_two,←Real.exp_add,←Real.exp_add]
      rw [show -L/2+ -L/2+L=0 by ring,Real.exp_zero]
    have hbC : c^2*(∫ x,(r x)^2 ∂R) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hL (sq_nonneg c)).trans_eq hc
    have htP : (∫ x,t x ∂P) = ((∫ x,f x ∂P)-L)/2 := by
      dsimp only [t]
      rw [integral_div, integral_sub hfI (integrable_const L),integral_const,probReal_univ,one_smul]
    rw [htP,integral_sub htI (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul] at hTV
    rw [integral_sub heI (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    linarith only [hbQ,hbC,hTV]
  exact ⟨ne_of_lt (hbnd.trans_lt ENNReal.ofReal_lt_top), ENNReal.toReal_le_of_le_ofReal hC hbnd⟩

/-- A globally bounded tilt has probability normalization and a quadratic
upper bound on the sum of the forward/reverse log partitions. -/
theorem fors_bounded_exp_log_integral
    (Q : Measure Ω) [IsProbabilityMeasure Q] (u : Ω → ℝ) (hu : Measurable u)
    (A : ℝ) (_hA : 0≤A) (hb : ∀ x,|u x|≤A) :
    Real.log (∫ x,Real.exp (u x) ∂Q) ≤
      (∫ x,u x ∂Q)+Real.exp A*(∫ x,(u x)^2 ∂Q) := by
  have hi := fors_integrable_exp_of_bound Q hu (fun x => (abs_le.mp (hb x)).2)
  have hU := fors_integrable_of_bound Q hu hb
  have hU2 : Integrable (fun x => (u x)^2) Q := fors_integrable_of_bound Q (hu.pow_const 2) (b:=A^2)
    (fun x => by
      rw [abs_of_nonneg (sq_nonneg _),←sq_abs (u x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have hpart := (Real.exp_pos (-A)).trans_le (fors_partition_bounds Q hu hb).1
  have h0 := Real.log_le_sub_one_of_pos hpart
  have he (x : Ω) : Real.exp (u x)-1-u x ≤ Real.exp A*(u x)^2 := by
    exact (Posterior.exp_sub_one_sub_le_sq_mul_exp_abs (u x)).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hb x)) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have h₁ := integral_mono ((hi.sub (integrable_const (1:ℝ))).sub hU)
    (hU2.const_mul (Real.exp A)) he
  change (∫ x,Real.exp (u x)-1-u x ∂Q) ≤ (∫ x,Real.exp A*(u x)^2 ∂Q) at h₁
  rw [integral_sub (f:=fun x => Real.exp (u x)-1) (g:=u) (hi.sub (integrable_const (1:ℝ))) hU,
    integral_sub hi (integrable_const (1:ℝ)),
    integral_const,probReal_univ,one_smul,integral_const_mul] at h₁
  linarith only [h0,h₁]

set_option maxHeartbeats 1800000 in
/-- Quadratic charge for replacing a bounded log tilt on a fixed base law.
The finite KL conclusion is part of the theorem. -/
theorem fors_kl_bounded_tilt (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (u : Ω → ℝ) (hu : Measurable u) {A : ℝ} (hA : 0≤A) (hb : ∀ x, |u x|≤A)
    (hfin : klDiv P Q ≠ ∞) :
    klDiv P (Q.tilted u) ≠ ∞ ∧
      (klDiv P (Q.tilted u)).toReal ≤
        2*(klDiv P Q).toReal+2*Real.exp A*(∫ x,(u x)^2 ∂Q) := by
  let Z := ∫ x,Real.exp (u x) ∂Q
  let Zm := ∫ x,Real.exp (-u x) ∂Q
  let R := Q.tilted u
  let r := fun x => Z*Real.exp (-u x)
  have hZ : 0<Z := (Real.exp_pos (-A)).trans_le (fors_partition_bounds Q hu hb).1
  have hZm : 0<Zm := (Real.exp_pos (-A)).trans_le
    (fors_partition_bounds Q hu.neg (fun x => by simpa only [Pi.neg_apply,abs_neg] using hb x)).1
  have huI := fors_integrable_exp_of_bound Q hu (fun x => (abs_le.mp (hb x)).2)
  let : IsProbabilityMeasure R := isProbabilityMeasure_tilted huI
  have hr : Measurable r := measurable_const.mul hu.neg.exp
  have hr0 (x : Ω) : 0≤r x := mul_nonneg hZ.le (Real.exp_nonneg _)
  have hRn : (∫ x, Real.exp (-u x) ∂R) = 1/Z := by
    change (∫ x,Real.exp ((-u) x) ∂Q.tilted u) = _
    rw [integral_exp_tilted,add_neg_cancel]
    simp only [Pi.zero_apply,Real.exp_zero,integral_const,probReal_univ,one_smul,Z]
  have hQ : Q = R.withDensity (fun x => ENNReal.ofReal (r x)) := by
    rw [←tilted_neg_same huI]
    change R.withDensity (fun x => ENNReal.ofReal (Real.exp (-u x)/(∫ y,Real.exp (-u y) ∂R))) = _
    rw [hRn]
    congr 1
    funext x
    unfold r
    rw [div_div_eq_mul_div,div_one,mul_comm]
  have hr2 : Integrable (fun x => (r x)^2) R := by
    apply fors_integrable_of_bound R (hr.pow_const 2) (b:=(Z*Real.exp A)^2)
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hr0 x) (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le.mp (abs_le.mp (hb x)).1)) hZ.le) 2
  have hsq : (∫ x,(r x)^2 ∂R) = Z*Zm := by
    change (∫ x,(r x)^2 ∂Q.tilted u) = _
    rw [integral_tilted]
    have he (x : Ω) : (Real.exp (u x)/Z)*(r x)^2 = Z*Real.exp (-u x) := by
      have hh : Real.exp (u x)*Real.exp (-u x)=1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
      dsimp only [r]
      calc
        _ = Z*Real.exp (-u x)*(Real.exp (u x)*Real.exp (-u x)) := by
          field_simp [hZ.ne']
        _ = _ := by rw [hh,mul_one]
    change (∫ x,(Real.exp (u x)/Z)*(r x)^2 ∂Q) = _
    simp_rw [he]
    rw [integral_const_mul]
  let L := (2*Real.exp A)*(∫ x,(u x)^2 ∂Q)
  have hL : 0≤L := mul_nonneg (by positivity) (integral_nonneg (fun x => sq_nonneg (u x)))
  have hlogZ := fors_bounded_exp_log_integral Q u hu A hA hb
  have hlogZm := fors_bounded_exp_log_integral Q (-u) hu.neg A hA
    (fun x => by simpa only [Pi.neg_apply,abs_neg] using hb x)
  simp only [Pi.neg_apply,neg_sq,integral_neg] at hlogZm
  have hlogs : Real.log (Z*Zm) ≤ L := by
    rw [Real.log_mul hZ.ne' hZm.ne']
    change Real.log Z ≤ _ at hlogZ
    change Real.log Zm ≤ _ at hlogZm
    dsimp only [L]
    linarith only [hlogZ,hlogZm]
  have hLs : (∫ x,(r x)^2 ∂R) ≤ Real.exp L := by
    rw [hsq,←Real.exp_log (mul_pos hZ hZm)]
    exact Real.exp_le_exp.mpr hlogs
  exact fors_kl_reference_transfer P Q R r hr hr0 hQ hr2 hL hLs hfin

end SqrtDiffusion.Simulation.CCDR
