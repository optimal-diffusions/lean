/-
Parts adapted from the Samplinglib contributors’ ClippedMeanExponential.lean.
Apache License, Version 2.0. Licensed source and attribution:
https://github.com/DakeBU/Automization-Sampling-Optimisation-Geometry-Lib/blob/8a63c7ea9f9e3fa90106c8521b8f0e31ede95ffe/AutoSamplingTheory/ExampleCases/SmoothedPicardHMC/ClippedMeanExponential.lean
Exact upstream Git blob: 2a45df45ea671a3a48fcb00744f1bc4c9ea74d24.
Historical port source: c1dfb53b3d403d67a6c5fd9acbf236ddd4603487 (identical upstream blob).
See companions/lower-20261204/third-party/Samplinglib/ for the license and notices.
Port changes: namespace, imports, and visibility; includes a new generic estimator adapter.
-/
import DiffusionLower.Backup.TiltedRNSquare
import DiffusionLower.Backup.ClippingTiltPowers

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace DiffusionLower.Backup.ClippingMean

private theorem exponential_mean_bound {A : Type*} [MeasurableSpace A]
    (nu : Measure A) [IsProbabilityMeasure nu] (f : A → ℝ) (c : ℝ)
    (hi : Integrable f nu) (he : Integrable (fun a => Real.exp (c*f a)-1) nu) :
    Real.exp (c*∫ a, f a ∂nu)-1 ≤ ∫ a, Real.exp (c*f a)-1 ∂nu := by
  have hexp : Integrable (fun a => Real.exp (c*f a)) nu := by
    convert! he.add (integrable_const (1 : ℝ)) using 1
    funext a
    simp only [Pi.add_apply]
    ring
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun a => Set.mem_univ (c*f a)))
    (hi.const_mul c) hexp
  rw [integral_const_mul] at hj
  rw [integral_sub hexp (integrable_const (1 : ℝ)), integral_const]
  simpa using sub_le_sub_right hj 1

theorem integrated_exponential_mean {X A : Type*}
    [MeasurableSpace X] [MeasurableSpace A]
    (q : Measure X) (nu : Measure A) [IsProbabilityMeasure q] [IsProbabilityMeasure nu]
    (D : X × A → ℝ) (hD : Measurable D) (hpos : ∀ p, 0 ≤ D p)
    (hi : ∀ x, Integrable (fun a => D (x,a)) nu) (c : ℝ) (hc : 0 ≤ c)
    (he : Integrable (fun p => Real.exp (c*D p)-1) (q.prod nu)) :
    let V := fun x => ∫ a, D (x,a) ∂nu
    Measurable V ∧ Integrable (fun x => Real.exp (c*V x)-1) q ∧
      (∫ x, Real.exp (c*V x)-1 ∂q) ≤ ∫ p, Real.exp (c*D p)-1 ∂q.prod nu := by
  let V := fun x => ∫ a, D (x,a) ∂nu
  have hV : Measurable V := hD.stronglyMeasurable.integral_prod_right'.measurable
  have hVp (x) : 0 ≤ V x := integral_nonneg (fun a => hpos (x,a))
  have hJp (x) : 0 ≤ Real.exp (c*V x)-1 :=
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hc (hVp x)))
  have hJ : (fun x => Real.exp (c*V x)-1) ≤ᵐ[q]
      (fun x => ∫ a, Real.exp (c*D (x,a))-1 ∂nu) := by
    filter_upwards [he.prod_right_ae] with x hx
    exact exponential_mean_bound nu (fun a => D (x,a)) c (hi x) hx
  have hJi : Integrable (fun x => Real.exp (c*V x)-1) q := by
    apply he.integral_prod_left.mono' (by fun_prop)
    filter_upwards [hJ] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hJp x)] using hx
  refine ⟨hV, hJi, ?_⟩
  rw [integral_prod _ he]
  exact integral_mono_ae hJi he.integral_prod_left hJ

theorem clipped_density_transfer {X : Type*} [MeasurableSpace X]
    (q : Measure X) (m J : X → ℝ) (hm : Measurable m) (hJ : Measurable J)
    (hJpos : ∀ x, 0 ≤ J x) (hJi : Integrable J q) (B : ℝ)
    (hmB : ∀ x, m x ≤ B) (hZ : Real.exp (-B) ≤ ∫ x, Real.exp (m x) ∂q) :
    Integrable J (q.tilted m) ∧
      (∫ x, J x ∂q.tilted m) ≤ Real.exp (2*B) * ∫ x, J x ∂q := by
  let Z := ∫ x, Real.exp (m x) ∂q
  let w := fun x => Real.exp (m x)/Z
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos (-B)) hZ
  have hw : Measurable w := hm.exp.div_const Z
  have hwpos (x) : 0 ≤ w x := (div_pos (Real.exp_pos _) hZpos).le
  have hwb (x) : w x ≤ Real.exp (2*B) := by
    apply (div_le_iff₀ hZpos).mpr
    calc
      Real.exp (m x) ≤ Real.exp B := Real.exp_le_exp.mpr (hmB x)
      _ = Real.exp (2*B) * Real.exp (-B) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp (2*B)*Z := mul_le_mul_of_nonneg_left hZ (Real.exp_nonneg _)
  have hi : Integrable (fun x => w x * J x) q := by
    apply (hJi.const_mul (Real.exp (2*B))).mono' (hw.mul hJ).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro x
    simp only [Pi.mul_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwpos x) (hJpos x))]
    exact mul_le_mul_of_nonneg_right (hwb x) (hJpos x)
  have he : (fun x => (ENNReal.ofReal (w x)).toReal • J x) = fun x => w x * J x := by
    funext x
    rw [ENNReal.toReal_ofReal (hwpos x), smul_eq_mul]
  constructor
  · change Integrable J (q.withDensity (fun x => ENNReal.ofReal (w x)))
    rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), he]
    exact hi
  · change (∫ x, J x ∂q.withDensity (fun x => ENNReal.ofReal (w x))) ≤ _
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)), he,
      ← integral_const_mul]
    exact integral_mono hi (hJi.const_mul _) (fun x =>
      mul_le_mul_of_nonneg_right (hwb x) (hJpos x))


variable {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]

def clip (B w : ℝ) : ℝ := max (-B) (min B w)
def tail (B w : ℝ) : ℝ := max 0 (|w|-B)

theorem abs_clip_le {B w : ℝ} (hB : 0 ≤ B) : |clip B w| ≤ B := by
  apply abs_le.mpr
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

theorem abs_sub_clip {B w : ℝ} (hB : 0 ≤ B) : |w-clip B w|=tail B w := by
  by_cases hl : -B ≤ w
  · by_cases hu : w ≤ B
    · have hc : clip B w=w := by simp [clip,min_eq_right hu,max_eq_right hl]
      have ha : |w| ≤ B := abs_le.mpr ⟨hl,hu⟩
      simp [hc,tail,max_eq_left (sub_nonpos.mpr ha)]
    · have hu' : B ≤ w := (not_le.mp hu).le
      have hw : 0 ≤ w := hB.trans hu'
      simp [clip,min_eq_left hu',max_eq_right (by linarith : -B ≤ B),tail,
        abs_of_nonneg hw,abs_of_nonneg (sub_nonneg.mpr hu'),max_eq_right (sub_nonneg.mpr hu')]
  · have hl' : w ≤ -B := (not_le.mp hl).le
    have hw : w ≤ 0 := hl'.trans (by linarith)
    have hu : w ≤ B := hw.trans hB
    have hsub : w+B ≤ 0 := by linarith
    simp [clip,min_eq_right hu,max_eq_left hl',tail,abs_of_nonpos hw,
      abs_of_nonpos hsub,max_eq_right (by linarith : 0 ≤ -w-B)]
    ring

theorem tail_nonneg (B w : ℝ) : 0 ≤ tail B w := le_max_left _ _
theorem tail_le_abs {B w : ℝ} (hB : 0 ≤ B) : tail B w ≤ |w| :=
  max_le (abs_nonneg _) (by linarith)

@[fun_prop] theorem measurable_clip (B : ℝ) : Measurable (clip B) := by unfold clip; fun_prop
@[fun_prop] theorem measurable_tail (B : ℝ) : Measurable (tail B) := by unfold tail; fun_prop

def rawMean (a : Measure A) (W : X × A → ℝ) (x : X) : ℝ := ∫ z, W (x,z) ∂a
def clippedMean (a : Measure A) (W : X × A → ℝ) (B : ℝ) (x : X) : ℝ :=
  ∫ z, clip B (W (x,z)) ∂a

def tailMean (a : Measure A) (W : X × A → ℝ) (B : ℝ) (x : X) : ℝ :=
  ∫ z, tail B (W (x,z)) ∂a

theorem clipping_mean_basic (a : Measure A) [IsProbabilityMeasure a]
    {W : X × A → ℝ} (hW : Measurable W) {B : ℝ} (hB : 0 ≤ B)
    (hi : ∀ x, Integrable (fun z => W (x,z)) a) :
    Measurable (rawMean a W) ∧ Measurable (clippedMean a W B) ∧
    Measurable (tailMean a W B) ∧
    (∀ x, |clippedMean a W B x| ≤ B) ∧
    (∀ x, Integrable (fun z => tail B (W (x,z))) a) ∧
    (∀ x, |rawMean a W x-clippedMean a W B x| ≤ tailMean a W B x) := by
  have hmC := (measurable_clip B).comp hW
  have hmT := (measurable_tail B).comp hW
  have hiC (x : X) : Integrable (fun z => clip B (W (x,z))) a :=
    integrable_of_abs_bounded a (hmC.comp (measurable_const.prodMk measurable_id))
      (fun _ => abs_clip_le hB)
  have hiT (x : X) : Integrable (fun z => tail B (W (x,z))) a := by
    apply (hi x).abs.mono' (hmT.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    filter_upwards with z
    change |tail B (W (x,z))| ≤ |W (x,z)|
    rw [abs_of_nonneg (tail_nonneg _ _)]
    exact tail_le_abs hB
  refine ⟨hW.stronglyMeasurable.integral_prod_right'.measurable,
    hmC.stronglyMeasurable.integral_prod_right'.measurable,
    hmT.stronglyMeasurable.integral_prod_right'.measurable,?_,hiT,?_⟩
  · intro x
    change |∫ z, clip B (W (x,z)) ∂a| ≤ B
    calc
      _ ≤ ∫ z, |clip B (W (x,z))| ∂a := abs_integral_le_integral_abs
      _ ≤ ∫ _ : A, B ∂a := integral_mono (hiC x).abs (integrable_const B) (fun _ => abs_clip_le hB)
      _ = B := by simp
  · intro x
    change |(∫ z, W (x,z) ∂a)-(∫ z, clip B (W (x,z)) ∂a)| ≤ _
    rw [← integral_sub (hi x) (hiC x)]
    calc
      _ ≤ ∫ z, |W (x,z)-clip B (W (x,z))| ∂a := abs_integral_le_integral_abs
      _ = _ := by simp_rw [abs_sub_clip hB]; rfl

/-- Actual averaged tail control, retaining the subtraction of one. -/
theorem clipping_mean_exponential (q : Measure X) (a : Measure A)
    [IsProbabilityMeasure q] [IsProbabilityMeasure a]
    {W : X × A → ℝ} (hW : Measurable W) {B ell : ℝ} (hB : 0 ≤ B) (hell : 2 ≤ ell)
    (hi : ∀ x, Integrable (fun z => W (x,z)) a)
    (he : Integrable (fun p => Real.exp (2*ell*tail B (W p))-1) (q.prod a)) :
    Measurable (rawMean a W) ∧ Measurable (clippedMean a W B) ∧
    (∀ x, |clippedMean a W B x| ≤ B) ∧
    Integrable (fun x => Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1) q ∧
    (∫ x, Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1 ∂q) ≤
      ∫ p, Real.exp (2*ell*tail B (W p))-1 ∂q.prod a ∧
    Integrable (fun x => Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1)
      (q.tilted (clippedMean a W B)) ∧
    (∫ x, Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1
      ∂q.tilted (clippedMean a W B)) ≤
      Real.exp (2*B)*(∫ p, Real.exp (2*ell*tail B (W p))-1 ∂q.prod a) := by
  obtain ⟨hgm,hhm,hVm,hb,hTi,herr⟩ := clipping_mean_basic a hW hB hi
  have hc : 0 ≤ 2*ell := by linarith
  have hD : Measurable (fun p => tail B (W p)) := (measurable_tail B).comp hW
  have hj := integrated_exponential_mean q a _ hD (fun p => tail_nonneg _ _) hTi (2*ell) hc he
  have hpoint (x : X) : Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1 ≤
      Real.exp (2*ell*tailMean a W B x)-1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (herr x) hc)) 1
  have hpos (x : X) : 0 ≤ Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1 := by
    apply sub_nonneg.mpr
    exact Real.one_le_exp_iff.mpr (mul_nonneg hc (abs_nonneg _))
  have hJi : Integrable (fun x => Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1) q := by
    apply hj.2.1.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (hpos x)]
    exact hpoint x
  have hJb := (integral_mono hJi hj.2.1 hpoint).trans hj.2.2
  have ht := clipped_density_transfer q (clippedMean a W B)
    (fun x => Real.exp (2*ell*|rawMean a W x-clippedMean a W B x|)-1)
    hhm (by fun_prop) hpos hJi B (fun x => (abs_le.mp (hb x)).2)
    (bounded_exp_normalizer q hhm hb).1
  exact ⟨hgm,hhm,hb,hJi,hJb,ht.1,ht.2.trans (mul_le_mul_of_nonneg_left hJb (Real.exp_pos _).le)⟩

/-- Generic clipped-estimator comparison under the actual proposal law.
The finite joint exponential-tail premise is a downstream analytic obligation. -/
theorem clipped_estimator_rnSquare (q : Measure X) (a : Measure A)
    [IsProbabilityMeasure q] [IsProbabilityMeasure a]
    {W : X × A → ℝ} (hW : Measurable W) {B ell : ℝ} (hB : 0 ≤ B) (hell : 2 ≤ ell)
    (hi : ∀ x, Integrable (fun z => W (x,z)) a)
    (he : Integrable (fun p => Real.exp (2*ell*tail B (W p))-1) (q.prod a)) :
    let g := rawMean a W
    let h := clippedMean a W B
    let E := ∫ p, Real.exp (2*ell*tail B (W p))-1 ∂q.prod a
    Measurable g ∧ Measurable h ∧ (∀ x, |h x| ≤ B) ∧ 0 ≤ E ∧
    Integrable (fun x => Real.exp (g x)) q ∧ Integrable (fun x => Real.exp (h x)) q ∧
    IsProbabilityMeasure (q.tilted g) ∧ IsProbabilityMeasure (q.tilted h) ∧
    q.tilted g ≪ q.tilted h ∧ q.tilted h ≪ q.tilted g ∧
    Integrable (fun x => ((q.tilted g).rnDeriv (q.tilted h) x).toReal^2) (q.tilted h) ∧
    Integrable (fun x => ((q.tilted h).rnDeriv (q.tilted g) x).toReal^2) (q.tilted g) ∧
    rnSquare (q.tilted g) (q.tilted h) ≤ ENNReal.ofReal (1+Real.exp (2*B)*E) ∧
    rnSquare (q.tilted h) (q.tilted g) ≤ ENNReal.ofReal (1+Real.exp (2*B)*E) := by
  let g := rawMean a W
  let h := clippedMean a W B
  let D := g-h
  let μ := q.tilted h
  let E := ∫ p, Real.exp (2*ell*tail B (W p))-1 ∂q.prod a
  obtain ⟨hgm,hhm,hb,hJq,_hJqb,hJμ,hJμb⟩ := clipping_mean_exponential q a hW hB hell hi he
  have hD : Measurable D := hgm.sub hhm
  have hh := integrable_exp_of_abs_bounded q hhm hb
  let := isProbabilityMeasure_tilted hh
  have hc : 4 ≤ 2*ell := by linarith
  have hE : 0 ≤ E := integral_nonneg fun p => sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (mul_nonneg (by linarith) (tail_nonneg _ _)))
  have hH : Integrable (fun x => Real.exp (2*ell*|D x|)) q := by
    convert hJq.add (integrable_const 1) using 1
    funext x
    simp only [Pi.add_apply]
    dsimp [D,g,h]
    ring
  have hg : Integrable (fun x => Real.exp (g x)) q := by
    apply (hH.const_mul (Real.exp B)).mono' hgm.exp.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hb' : h x ≤ B := (abs_le.mp (hb x)).2
    have hd' : g x ≤ h x+|D x| := by
      change g x ≤ h x+|g x-h x|
      linarith [le_abs_self (g x-h x)]
    nlinarith [abs_nonneg (D x)]
  let := isProbabilityMeasure_tilted hg
  have h4point (x : X) : Real.exp (4*|D x|)-1 ≤ Real.exp (2*ell*|D x|)-1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (abs_nonneg _))) 1
  have h4pos (x : X) : 0 ≤ Real.exp (4*|D x|)-1 := by
    apply sub_nonneg.mpr
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hJ4 : Integrable (fun x => Real.exp (4*|D x|)-1) μ := by
    apply hJμ.mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (h4pos x)]
    exact h4point x
  have hJ4b : (∫ x, Real.exp (4*|D x|)-1 ∂μ) ≤ Real.exp (2*B)*E :=
    (integral_mono hJ4 hJμ h4point).trans hJμb
  have ht := ClippingPower.tilt_power_bounds μ D hD 2 (by norm_num)
    (by simpa only [show (2:ℝ)*2=4 by norm_num] using hJ4)
  simp only [Real.rpow_two,ENNReal.rpow_two] at ht
  obtain ⟨_hprob,hacF,hacR,hif,hir,_hbf,_hbr,hEf,hEr⟩ := ht
  have hident : μ.tilted D=q.tilted g := by
    change (q.tilted h).tilted (g-h)=q.tilted g
    rw [tilted_tilted hh]
    congr 1
    funext x
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  rw [hident] at hacF hacR hif hir hEf hEr
  have hEf' : rnSquare (q.tilted g) μ ≤ ENNReal.ofReal (1+Real.exp (2*B)*E) :=
    hEf.trans (ENNReal.ofReal_le_ofReal (by norm_num at hJ4b ⊢; linarith))
  have hEr' : rnSquare μ (q.tilted g) ≤ ENNReal.ofReal (1+Real.exp (2*B)*E) :=
    hEr.trans (ENNReal.ofReal_le_ofReal (by norm_num at hJ4b ⊢; linarith))
  exact ⟨hgm,hhm,hb,hE,hg,hh,inferInstance,inferInstance,hacF,hacR,hif,hir,hEf',hEr'⟩

end DiffusionLower.Backup.ClippingMean
