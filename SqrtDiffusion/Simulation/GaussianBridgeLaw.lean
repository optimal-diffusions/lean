import SqrtDiffusion.Simulation.GaussianBridgeGeometry
import SqrtDiffusion.Posterior.GaussianHypercontractivity
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Actual finite Gaussian bridge laws

All Gaussian and independence properties are derived from the specified raw
product seed. No Brownian process, SDE, density-identification assumption, or
supplied Gaussian-law record is used.
-/

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Simulation

abbrev BridgeVectorSeed (d n : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

def bridgeVectorLaw (d n : ℕ) : Measure (BridgeVectorSeed d n) :=
  Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))

instance (d n : ℕ) : IsProbabilityMeasure (bridgeVectorLaw d n) := by
  unfold bridgeVectorLaw; infer_instance

lemma bridgeVectorLaw_gaussian (d n : ℕ) :
    HasGaussianLaw (id : BridgeVectorSeed d n → BridgeVectorSeed d n) (bridgeVectorLaw d n) := by
  have hi : iIndepFun (fun j (g : BridgeVectorSeed d n) => g j) (bridgeVectorLaw d n) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have he (j : Fin n) : HasGaussianLaw (fun g : BridgeVectorSeed d n => g j) (bridgeVectorLaw d n) :=
    (measurePreserving_eval (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))) j).hasLaw.hasGaussianLaw
  exact iIndepFun.hasGaussianLaw he hi

instance (d n : ℕ) : IsGaussian (bridgeVectorLaw d n) := by
  have h := (bridgeVectorLaw_gaussian d n).isGaussian_map
  simpa only [Measure.map_id] using h

lemma bridgeRec_hasGaussianLaw (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    HasGaussianLaw (bridgeRec n h x y t) (bridgeVectorLaw d n) := by
  let L := bridgeNoiseCLM (E := EuclideanSpace ℝ (Fin d)) n h t
  let m : BridgeVectorSeed d n := fun j => bridgeMean h x y (t j)
  have hf : bridgeRec n h x y t = (fun z => m + z) ∘ L := by
    funext g j
    exact bridgeRec_eq_mean_add_noise n hh x y ht g j
  refine ⟨(measurable_bridgeRec n measurable_const measurable_const measurable_const
    measurable_const measurable_id).aemeasurable, ?_⟩
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop)]
  infer_instance

/-- The complete array is jointly Gaussian under the original scalar-normal product seed. -/
theorem gaussianBridge_hasGaussianLaw (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    HasGaussianLaw (gaussianBridge d n h x y fallback t) (bridgeNormalLaw d n) := by
  have he : gaussianBridge d n h x y fallback t = bridgeRec n h x y t ∘ bridgeVectorNormals := by
    funext g
    exact gaussianBridge_of_valid x y fallback g ⟨hh,ht⟩
  refine ⟨(measurable_gaussianBridge d n measurable_const measurable_const measurable_const
    measurable_const measurable_const measurable_id).aemeasurable, ?_⟩
  have hm : Measurable (bridgeRec n h x y t) :=
    measurable_bridgeRec n measurable_const measurable_const measurable_const measurable_const measurable_id
  rw [he, ← Measure.map_map hm (measurable_bridgeVectorNormals d n),
    (bridgeVectorNormals_preserving d n).map_eq]
  exact (bridgeRec_hasGaussianLaw d n hh x y ht).isGaussian_map

lemma integral_bridgeVectorLaw (d n : ℕ) :
    (∫ g, g ∂bridgeVectorLaw d n) = 0 := by
  apply funext
  intro j
  have he := (ContinuousLinearMap.proj j : BridgeVectorSeed d n →L[ℝ] EuclideanSpace ℝ (Fin d)).integral_comp_comm
    (show Integrable (id : BridgeVectorSeed d n → BridgeVectorSeed d n) (bridgeVectorLaw d n) from IsGaussian.integrable_id)
  change (∫ g, g j ∂bridgeVectorLaw d n) = (∫ g, g ∂bridgeVectorLaw d n) j at he
  rw [← he]
  simp only [bridgeVectorLaw, integral_eval, integral_id_stdGaussian, Pi.zero_apply]

lemma integral_bridgeRec_noise (d n : ℕ) (h : ℝ) (t : Fin n → ℝ) :
    (∫ g, bridgeRec n h (0 : EuclideanSpace ℝ (Fin d)) 0 t g ∂bridgeVectorLaw d n) = 0 := by
  have he := (bridgeNoiseCLM (E := EuclideanSpace ℝ (Fin d)) n h t).integral_comp_comm
    (show Integrable (id : BridgeVectorSeed d n → BridgeVectorSeed d n) (bridgeVectorLaw d n) from IsGaussian.integrable_id)
  simpa only [id_eq, bridgeNoiseCLM_apply, integral_bridgeVectorLaw, bridgeRec_zero_noise] using he

lemma integral_bridgeRec (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    (∫ g, bridgeRec n h x y t g ∂bridgeVectorLaw d n) =
      fun j => bridgeMean h x y (t j) := by
  have he : bridgeRec n h x y t = fun g =>
      (fun j => bridgeMean h x y (t j)) + bridgeNoiseCLM n h t g := by
    funext g j
    exact bridgeRec_eq_mean_add_noise n hh x y ht g j
  rw [he]
  change (∫ g, (fun j => bridgeMean h x y (t j)) + bridgeNoiseCLM n h t g ∂bridgeVectorLaw d n) = _
  have hint : Integrable (fun g : BridgeVectorSeed d n => bridgeNoiseCLM n h t g) (bridgeVectorLaw d n) := by
    simpa only [id_eq] using ((bridgeVectorLaw_gaussian d n).map_fun (bridgeNoiseCLM n h t)).integrable
  rw [integral_add (integrable_const _) hint, integral_const]
  change _ + (∫ g, bridgeRec n h (0 : EuclideanSpace ℝ (Fin d)) 0 t g ∂bridgeVectorLaw d n) = _
  rw [integral_bridgeRec_noise, add_zero]
  simp

/-- The exact conditional bridge mean, derived from actual scalar normal coordinates. -/
theorem integral_gaussianBridge (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) (j : Fin n) :
    (∫ g, gaussianBridge d n h x y fallback t g j ∂bridgeNormalLaw d n) =
      x + (t j/h) • (y-x) := by
  have he : (fun g => gaussianBridge d n h x y fallback t g j) =
      (fun g => bridgeRec n h x y t g j) ∘ bridgeVectorNormals := by
    funext g
    rw [gaussianBridge_of_valid x y fallback g ⟨hh,ht⟩]
    rfl
  have hm : Measurable (fun g => bridgeRec n h x y t g j) :=
    (measurable_pi_apply j).comp (measurable_bridgeRec n measurable_const measurable_const
      measurable_const measurable_const measurable_id)
  rw [he]
  change (∫ g, bridgeRec n h x y t (bridgeVectorNormals g) j ∂bridgeNormalLaw d n) = _
  rw [← integral_map (measurable_bridgeVectorNormals d n).aemeasurable hm.aestronglyMeasurable,
    (bridgeVectorNormals_preserving d n).map_eq]
  have hp := (ContinuousLinearMap.proj j : BridgeVectorSeed d n →L[ℝ] EuclideanSpace ℝ (Fin d)).integral_comp_comm
    (bridgeRec_hasGaussianLaw d n hh x y ht).integrable
  change (∫ g, bridgeRec n h x y t g j ∂bridgeVectorLaw d n) =
    (∫ g, bridgeRec n h x y t g ∂bridgeVectorLaw d n) j at hp
  change (∫ g, bridgeRec n h x y t g j ∂bridgeVectorLaw d n) = _
  rw [hp, integral_bridgeRec d n hh x y ht]
  rfl

lemma bridgeVector_inner_memLp (d n : ℕ) (j : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun g : BridgeVectorSeed d n => ⟪v, g j⟫) 2 (bridgeVectorLaw d n) :=
  ((bridgeVectorLaw_gaussian d n).eval j |>.map_fun (innerSL ℝ v)).memLp_two

lemma covariance_bridgeVector_inner (d n : ℕ) (i j : Fin n) (v w : EuclideanSpace ℝ (Fin d)) :
    cov[fun g : BridgeVectorSeed d n => ⟪v, g i⟫,
        fun g => ⟪w, g j⟫; bridgeVectorLaw d n] =
      if i=j then ⟪v,w⟫ else 0 := by
  by_cases hij : i=j
  · subst j
    rw [ite_eq_left rfl]
    have hm := measurePreserving_eval (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))) i
    have he := covariance_map_fun (μ := bridgeVectorLaw d n)
      (Z := fun g : BridgeVectorSeed d n => g i)
      (X := fun z => ⟪v,z⟫) (Y := fun z => ⟪w,z⟫) (by fun_prop) (by fun_prop) (measurable_pi_apply i).aemeasurable
    have hmap : (bridgeVectorLaw d n).map (fun g : BridgeVectorSeed d n => g i) =
        stdGaussian (EuclideanSpace ℝ (Fin d)) := hm.map_eq
    rw [hmap] at he
    rw [← he, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_stdGaussian]
    rfl
  · rw [ite_eq_right hij]
    have hi : iIndepFun (fun j (g : BridgeVectorSeed d n) => g j) (bridgeVectorLaw d n) :=
      iIndepFun_pi (fun _ => measurable_id.aemeasurable)
    have hind : IndepFun (fun g : BridgeVectorSeed d n => ⟪v,g i⟫)
        (fun g => ⟪w,g j⟫) (bridgeVectorLaw d n) :=
      (hi.indepFun hij).comp (by fun_prop) (by fun_prop)
    exact hind.covariance_eq_zero (bridgeVector_inner_memLp d n i v) (bridgeVector_inner_memLp d n j w)

lemma covariance_bridgeVector_sum (d n : ℕ) (c e : Fin n → ℝ) (v w : EuclideanSpace ℝ (Fin d)) :
    cov[fun g : BridgeVectorSeed d n => ∑ k, c k * ⟪v,g k⟫,
        fun g => ∑ k, e k * ⟪w,g k⟫; bridgeVectorLaw d n] =
      (∑ k, c k * e k) * ⟪v,w⟫ := by
  rw [covariance_fun_sum_fun_sum
    (fun k => (bridgeVector_inner_memLp d n k v).const_mul (c k))
    (fun k => (bridgeVector_inner_memLp d n k w).const_mul (e k))]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right,
    covariance_bridgeVector_inner]
  simp only [mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma bridgeRec_inner_memLp (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h)
    (j : Fin n) (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun g => ⟪v,bridgeRec n h x y t g j⟫) 2 (bridgeVectorLaw d n) :=
  ((bridgeRec_hasGaussianLaw d n hh x y ht).eval j |>.map_fun (innerSL ℝ v)).memLp_two

lemma covariance_bridgeRec_inner (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h)
    (i j : Fin n) (v w : EuclideanSpace ℝ (Fin d)) :
    cov[fun g => ⟪v,bridgeRec n h x y t g i⟫,
        fun g => ⟪w,bridgeRec n h x y t g j⟫; bridgeVectorLaw d n] =
      (2 * (min (t i) (t j) - t i*t j/h)) * ⟪v,w⟫ := by
  have he (k : Fin n) (a : EuclideanSpace ℝ (Fin d)) (g : BridgeVectorSeed d n) :
      ⟪a,bridgeRec n h x y t g k⟫ =
        ⟪a,bridgeMean h x y (t k)⟫ + ⟪a,bridgeRec n h 0 0 t g k⟫ := by
    rw [bridgeRec_eq_mean_add_noise n hh x y ht, inner_add_right]
  simp_rw [he]
  rw [covariance_const_add_left ((bridgeRec_inner_memLp d n hh 0 0 ht i v).integrable (by norm_num)),
    covariance_const_add_right ((bridgeRec_inner_memLp d n hh 0 0 ht j w).integrable (by norm_num))]
  simp_rw [bridgeRec_noise_eq_sum n hh ht, inner_sum, inner_smul_right]
  rw [covariance_bridgeVector_sum, bridgeCoeff_gram n hh ht]

/-- Exact covariance of the jointly Gaussian array, on the actual raw normal seed. -/
theorem covariance_gaussianBridge_inner (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h)
    (i j : Fin n) (v w : EuclideanSpace ℝ (Fin d)) :
    cov[fun g => ⟪v,gaussianBridge d n h x y fallback t g i⟫,
        fun g => ⟪w,gaussianBridge d n h x y fallback t g j⟫; bridgeNormalLaw d n] =
      (2 * (min (t i) (t j) - t i*t j/h)) * ⟪v,w⟫ := by
  simp_rw [gaussianBridge_of_valid x y fallback _ ⟨hh,ht⟩]
  have hm : Measurable (bridgeRec n h x y t) :=
    measurable_bridgeRec n measurable_const measurable_const measurable_const measurable_const measurable_id
  have he := covariance_map_fun (μ := bridgeNormalLaw d n) (Z := @bridgeVectorNormals d n)
    (X := fun g => ⟪v,bridgeRec n h x y t g i⟫)
    (Y := fun g => ⟪w,bridgeRec n h x y t g j⟫)
    (by fun_prop) (by fun_prop) (measurable_bridgeVectorNormals d n).aemeasurable
  rw [(bridgeVectorNormals_preserving d n).map_eq] at he
  rw [← he]
  exact covariance_bridgeRec_inner d n hh x y ht i j v w

lemma bridgeVector_head_tail_preserving (d n : ℕ) :
    MeasurePreserving (fun g : BridgeVectorSeed d (n+1) => (g 0, Fin.tail g))
      (bridgeVectorLaw d (n+1))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (bridgeVectorLaw d n)) := by
  simpa only [bridgeVectorLaw, MeasurableEquiv.piFinSuccAbove_apply, Fin.succAbove_zero,
    Fin.insertNthEquiv_zero, Fin.consEquiv, Equiv.symm_mk, Equiv.coe_fn_mk] using
    measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) 0

lemma bridgeVector_cons_preserving (d n : ℕ) :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin d) × BridgeVectorSeed d n => Fin.cons p.1 p.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (bridgeVectorLaw d n))
      (bridgeVectorLaw d (n+1)) := by
  simpa only [bridgeVectorLaw, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero,
    Fin.consEquiv, Equiv.coe_fn_mk] using
    (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) 0).symm

/-- Full joint Gaussian rotation; both the increment and future residual are retained. -/
lemma gaussianBridge_rotation_preserving (d : ℕ) (a b : ℝ) (hab : a^2+b^2=1) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (a • p.1+b • p.2, b • p.1-a • p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d))))
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm
  have he : MeasurePreserving e (GaussianFin.γFin d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hei : MeasurePreserving e.symm (stdGaussian (EuclideanSpace ℝ (Fin d))) (GaussianFin.γFin d) :=
    (show MeasurePreserving e.toHomeomorph.toMeasurableEquiv
      (GaussianFin.γFin d) (stdGaussian (EuclideanSpace ℝ (Fin d))) from he).symm
  have hr : MeasurePreserving (GaussianFin.rotCLM (n := d) a b)
      ((GaussianFin.γFin d).prod (GaussianFin.γFin d))
      ((GaussianFin.γFin d).prod (GaussianFin.γFin d)) :=
    ⟨by fun_prop, GaussianFin.rotCLM_map_coeff a b hab⟩
  have hc := (he.prod he).comp (hr.comp (hei.prod hei))
  convert hc using 1
  funext p
  change (a • p.1+b • p.2, b • p.1-a • p.2) =
    (e (a • e.symm p.1+b • e.symm p.2), e (b • e.symm p.1+(-a) • e.symm p.2))
  simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply, neg_smul, map_neg, sub_eq_add_neg]

section Innovations
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Recursive orthogonal innovations from one endpoint normal and n bridge normals. -/
def bridgeInnovations : (n : ℕ) → ℝ → (Fin n → ℝ) → E → (Fin n → E) → Fin (n+1) → E
  | 0, _, _, e, _ => fun _ => e
  | n+1, h, t, e, g =>
      let a := Real.sqrt (t 0/h)
      let b := Real.sqrt ((h-t 0)/h)
      Fin.cons (a • e+b • g 0)
        (bridgeInnovations n (h-t 0) (fun i => t i.succ-t 0)
          (b • e-a • g 0) (Fin.tail g))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_bridgeInnovations (n : ℕ) {h : Ω → ℝ} {t : Ω → Fin n → ℝ}
    {e : Ω → E} {g : Ω → Fin n → E}
    (hh : Measurable h) (ht : Measurable t) (he : Measurable e) (hg : Measurable g) :
    Measurable (fun ω => bridgeInnovations n (h ω) (t ω) (e ω) (g ω)) := by
  induction n generalizing h e with
  | zero => exact Measurable.of_eval fun _ => he
  | succ n ih =>
    have ht0 := (measurable_pi_apply 0).comp ht
    have hg0 := (measurable_pi_apply 0).comp hg
    have hm := ih (hh.sub ht0)
      (Measurable.of_eval fun i => ((measurable_pi_apply i.succ).comp ht).sub ht0)
      (((hh.sub ht0).div hh).sqrt.smul he |>.sub ((ht0.div hh).sqrt.smul hg0))
      (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hg)
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ((ht0.div hh).sqrt.smul he).add (((hh.sub ht0).div hh).sqrt.smul hg0)
    · exact (measurable_pi_apply j).comp hm

end Innovations

lemma bridgeInnovations_preserving (d n : ℕ) {h : ℝ} (hh : 0 < h)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    MeasurePreserving
      (fun p : EuclideanSpace ℝ (Fin d) × BridgeVectorSeed d n => bridgeInnovations n h t p.1 p.2)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).prod (bridgeVectorLaw d n))
      (bridgeVectorLaw d (n+1)) := by
  induction n generalizing h with
  | zero =>
    convert bridgeVector_cons_preserving d 0 using 1
    funext p j
    refine Fin.cases rfl (fun i => Fin.elim0 i) j
  | succ n ih =>
    let γ := stdGaussian (EuclideanSpace ℝ (Fin d))
    let a := Real.sqrt (t 0/h)
    let b := Real.sqrt ((h-t 0)/h)
    have hab : a^2+b^2=1 := by
      dsimp [a,b]
      rw [Real.sq_sqrt (div_nonneg (ht.2 0).1.le hh.le),
        Real.sq_sqrt (div_nonneg (sub_pos.mpr (ht.2 0).2).le hh.le)]
      field_simp
      ring
    have h1 := (MeasurePreserving.id γ).prod (bridgeVector_head_tail_preserving d n)
    have h2 := ((measurePreserving_prodAssoc γ γ (bridgeVectorLaw d n)).symm).comp h1
    have h3 := ((gaussianBridge_rotation_preserving d a b hab).prod
      (MeasurePreserving.id (bridgeVectorLaw d n))).comp h2
    have h4 := (measurePreserving_prodAssoc γ γ (bridgeVectorLaw d n)).comp h3
    have h5 := ((MeasurePreserving.id γ).prod
      (ih (sub_pos.mpr (ht.2 0).2) (orderedTimes_shift_tail ht))).comp h4
    have h6 := (bridgeVector_cons_preserving d (n+1)).comp h5
    convert h6 using 1
    funext p
    rfl

lemma bridge_rotation_scales {h u : ℝ} (hu : 0 < u) (huh : u < h) :
    Real.sqrt (2*u) * Real.sqrt (u/h) = (u/h)*Real.sqrt (2*h) ∧
    Real.sqrt (2*u*(h-u)/h) = Real.sqrt (2*u)*Real.sqrt ((h-u)/h) ∧
    Real.sqrt (2*u*(h-u)/h) = Real.sqrt (2*(h-u))*Real.sqrt (u/h) ∧
    Real.sqrt (2*h) = Real.sqrt (2*u)*Real.sqrt (u/h) +
      Real.sqrt (2*(h-u))*Real.sqrt ((h-u)/h) := by
  have hh := lt_trans hu huh
  have hr : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hhne := ne_of_gt hh
  have hu2 := Real.sq_sqrt hu.le
  have hh2 := Real.sq_sqrt hh.le
  have hv2 := Real.sq_sqrt (sub_pos.mpr huh).le
  constructor
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_div hu.le,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
    linear_combination h * hu2 - u * hh2
  constructor
  · rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hu.le)]
    congr 1
    ring
  constructor
  · rw [← Real.sqrt_mul (mul_nonneg (by norm_num) (sub_pos.mpr huh).le)]
    congr 1
    ring
  · rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
      Real.sqrt_div hu.le, Real.sqrt_div (sub_pos.mpr huh).le]
    field_simp
    linear_combination hh2 - hu2 - hv2

section ActualIncrements
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Actual standardized differences, including the first and final intervals. -/
def bridgeStandardizedRec : (n : ℕ) → ℝ → E → E → (Fin n → ℝ) → (Fin n → E) → Fin (n+1) → E
  | 0, h, x, y, _, _ => fun _ => (Real.sqrt (2*h))⁻¹ • (y-x)
  | n+1, h, x, y, t, g =>
      let z := bridgeStep h (t 0) x y (g 0)
      Fin.cons ((Real.sqrt (2*t 0))⁻¹ • (z-x))
        (bridgeStandardizedRec n (h-t 0) z y (fun i => t i.succ-t 0) (Fin.tail g))

lemma bridgeStep_endpoint_rotation {h u : ℝ} (hu : 0 < u) (huh : u < h) (x e g : E) :
    bridgeStep h u x (x+Real.sqrt (2*h) • e) g =
      x + Real.sqrt (2*u) • (Real.sqrt (u/h) • e + Real.sqrt ((h-u)/h) • g) := by
  have hs := bridge_rotation_scales hu huh
  unfold bridgeStep
  simp only [add_sub_cancel_left, smul_add, smul_smul]
  rw [hs.1, hs.2.1]
  module

lemma bridgeStep_remaining_endpoint {h u : ℝ} (hu : 0 < u) (huh : u < h) (x e g : E) :
    x+Real.sqrt (2*h) • e = bridgeStep h u x (x+Real.sqrt (2*h) • e) g +
      Real.sqrt (2*(h-u)) • (Real.sqrt ((h-u)/h) • e - Real.sqrt (u/h) • g) := by
  have hs := bridge_rotation_scales hu huh
  rw [bridgeStep_endpoint_rotation hu huh]
  have hnoise : Real.sqrt (2*u)*Real.sqrt ((h-u)/h) =
      Real.sqrt (2*(h-u))*Real.sqrt (u/h) := hs.2.1.symm.trans hs.2.2.1
  calc
    x+Real.sqrt (2*h) • e =
      x+(Real.sqrt (2*u)*Real.sqrt (u/h) + Real.sqrt (2*(h-u))*Real.sqrt ((h-u)/h)) • e := by rw [← hs.2.2.2]
    _ = _ := by
      simp only [smul_add, smul_sub, smul_smul, add_smul]
      rw [hnoise]
      module

lemma bridgeStandardizedRec_eq_innovations (n : ℕ) {h : ℝ} (hh : 0 < h)
    (x e : E) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) (g : Fin n → E) :
    bridgeStandardizedRec n h x (x+Real.sqrt (2*h) • e) t g = bridgeInnovations n h t e g := by
  induction n generalizing h x e with
  | zero =>
    have hs : Real.sqrt (2*h) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) hh)).ne'
    funext j
    simp only [bridgeStandardizedRec, bridgeInnovations, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hs, one_smul]
  | succ n ih =>
    have hu := (ht.2 0).1
    have huh := (ht.2 0).2
    have htail := orderedTimes_shift_tail ht
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · change (Real.sqrt (2*t 0))⁻¹ • (bridgeStep h (t 0) x (x+Real.sqrt (2*h) • e) (g 0)-x) = _
      rw [bridgeStep_endpoint_rotation hu huh]
      have hs : Real.sqrt (2*t 0) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) hu)).ne'
      simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
      rfl
    · change bridgeStandardizedRec n (h-t 0)
        (bridgeStep h (t 0) x (x+Real.sqrt (2*h) • e) (g 0))
        (x+Real.sqrt (2*h) • e) (fun k => t k.succ-t 0) (Fin.tail g) i = _
      have hrec := congrFun (ih (sub_pos.mpr huh)
        (bridgeStep h (t 0) x (x+Real.sqrt (2*h) • e) (g 0))
        (Real.sqrt ((h-t 0)/h) • e - Real.sqrt (t 0/h) • g 0) htail (Fin.tail g)) i
      rw [← bridgeStep_remaining_endpoint hu huh x e (g 0)] at hrec
      exact hrec

/-- Complete time grid, including zero and the horizon. -/
def bridgeGrid (n : ℕ) (h : ℝ) (t : Fin n → ℝ) : Fin (n+2) → ℝ :=
  Fin.cons 0 (Fin.snoc t h)

/-- Complete spatial array, including the unchanged start and common endpoint. -/
def bridgePath (n : ℕ) (h : ℝ) (x y : E) (t : Fin n → ℝ) (g : Fin n → E) : Fin (n+2) → E :=
  Fin.cons x (Fin.snoc (bridgeRec n h x y t g) y)

lemma bridgeGrid_tail (n : ℕ) (h : ℝ) (t : Fin (n+1) → ℝ) (k : Fin (n+2)) :
    bridgeGrid (n+1) h t k.succ = t 0 + bridgeGrid n (h-t 0) (fun i => t i.succ-t 0) k := by
  induction k using Fin.lastCases with
  | last => simp [bridgeGrid]
  | cast k =>
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [bridgeGrid]
    · simp [bridgeGrid]
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]

lemma bridgePath_tail (n : ℕ) (h : ℝ) (x y : E)
    (t : Fin (n+1) → ℝ) (g : Fin (n+1) → E) (k : Fin (n+2)) :
    bridgePath (n+1) h x y t g k.succ =
      bridgePath n (h-t 0) (bridgeStep h (t 0) x y (g 0)) y
        (fun i => t i.succ-t 0) (Fin.tail g) k := by
  simp only [bridgePath, Fin.cons_succ, bridgeRec, ← Fin.cons_snoc_eq_snoc_cons]

/-- The recursive standardized coordinates are the actual differences of the bridge array. -/
lemma bridgeStandardizedRec_eq_differences (n : ℕ) (h : ℝ) (x y : E)
    (t : Fin n → ℝ) (g : Fin n → E) (k : Fin (n+1)) :
    bridgeStandardizedRec n h x y t g k =
      (Real.sqrt (2*(bridgeGrid n h t k.succ-bridgeGrid n h t k.castSucc)))⁻¹ •
        (bridgePath n h x y t g k.succ-bridgePath n h x y t g k.castSucc) := by
  induction n generalizing h x y with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simp [bridgeStandardizedRec, bridgeGrid, bridgePath, Fin.snoc]
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [bridgeStandardizedRec, bridgeGrid, bridgePath]
    · change bridgeStandardizedRec n (h-t 0) (bridgeStep h (t 0) x y (g 0)) y
        (fun j => t j.succ-t 0) (Fin.tail g) i = _
      rw [ih]
      simp only [← Fin.succ_castSucc, bridgeGrid_tail, bridgePath_tail, add_sub_add_left_eq_sub]

@[simp] lemma bridgePath_start (n : ℕ) (h : ℝ) (x y : E)
    (t : Fin n → ℝ) (g : Fin n → E) : bridgePath n h x y t g 0 = x := by
  simp [bridgePath]

@[simp] lemma bridgePath_endpoint (n : ℕ) (h : ℝ) (x y : E)
    (t : Fin n → ℝ) (g : Fin n → E) : bridgePath n h x y t g (Fin.last (n+1)) = y := by
  simp [bridgePath]

/-- Source factor j uses forward increment j+1, omitting only the initial interval. -/
lemma bridgeStandardizedRec_forward (n : ℕ) (h : ℝ) (x y : E)
    (t : Fin n → ℝ) (g : Fin n → E) (j : Fin n) :
    bridgeStandardizedRec n h x y t g j.succ =
      (Real.sqrt (2*forwardGap n h t j))⁻¹ •
        ((Fin.snoc (bridgeRec n h x y t g) y : Fin (n+1) → E) j.succ - bridgeRec n h x y t g j) := by
  rw [bridgeStandardizedRec_eq_differences]
  simp only [bridgeGrid, bridgePath, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc]
  rfl

end ActualIncrements

/-- The proposed endpoint from exactly d scalar standard normals. -/
def gaussianBridgeEndpoint (d : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (e : ScalarNormalBlock d) : EuclideanSpace ℝ (Fin d) :=
  x + Real.sqrt (2*h) • WithLp.toLp 2 e

/-- Actual standardized differences of the total primitive's points and shared endpoint. -/
def bridgeStandardizedIncrements (d n : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (t : Fin n → ℝ) (p : ScalarNormalBlock d × BridgeNormalSeed d n) : BridgeVectorSeed d (n+1) :=
  let y := gaussianBridgeEndpoint d h x p.1
  let z := gaussianBridge d n h x y (fun _ => x) t p.2
  let v : Fin (n+2) → EuclideanSpace ℝ (Fin d) := Fin.cons x (Fin.snoc z y)
  fun k => (Real.sqrt (2*(bridgeGrid n h t k.succ-bridgeGrid n h t k.castSucc)))⁻¹ •
    (v k.succ-v k.castSucc)

lemma bridgeStandardizedIncrements_eq_rec (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h)
    (p : ScalarNormalBlock d × BridgeNormalSeed d n) :
    bridgeStandardizedIncrements d n h x t p =
      bridgeStandardizedRec n h x (gaussianBridgeEndpoint d h x p.1) t (bridgeVectorNormals p.2) := by
  funext k
  rw [bridgeStandardizedRec_eq_differences]
  unfold bridgeStandardizedIncrements
  rw [gaussianBridge_of_valid x _ _ p.2 ⟨hh,ht⟩]
  rfl

/-- After endpoint averaging, all n+1 actual standardized increments have the full
independent standard-Gaussian product law, directly from the original scalar draws. -/
theorem bridgeStandardizedIncrements_preserving (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    MeasurePreserving (bridgeStandardizedIncrements d n h x t)
      ((scalarNormalLaw d).prod (bridgeNormalLaw d n))
      (Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have he : MeasurePreserving (WithLp.toLp 2 : ScalarNormalBlock d → EuclideanSpace ℝ (Fin d))
      (scalarNormalLaw d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hg : MeasurePreserving (@bridgeVectorNormals d n) (bridgeNormalLaw d n) (bridgeVectorLaw d n) :=
    bridgeVectorNormals_preserving d n
  have hp := (bridgeInnovations_preserving d n hh ht).comp (he.prod hg)
  change MeasurePreserving _ _ (bridgeVectorLaw d (n+1))
  convert hp using 1
  funext p
  rw [bridgeStandardizedIncrements_eq_rec d n hh x ht]
  exact bridgeStandardizedRec_eq_innovations n hh x _ ht _

/-- Exact joint-law statement, with no independence or Gaussian-law input premise. -/
theorem bridgeStandardizedIncrements_law (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    ((Measure.pi fun _ : Fin d => gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1)).map
      (bridgeStandardizedIncrements d n h x t) =
        Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d)) :=
  (bridgeStandardizedIncrements_preserving d n hh x ht).map_eq

/-- Appending this fixed-time construction preserves an arbitrary earlier seed and
all of its internal dependence. -/
theorem bridgeStandardizedIncrements_earlier_seed_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin d)) {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) :
    (μ.prod ((scalarNormalLaw d).prod (bridgeNormalLaw d n))).map
      (fun p => (p.1, bridgeStandardizedIncrements d n h x t p.2)) =
        μ.prod (Measure.pi fun _ : Fin (n+1) => stdGaussian (EuclideanSpace ℝ (Fin d))) :=
  ((MeasurePreserving.id μ).prod (bridgeStandardizedIncrements_preserving d n hh x ht)).map_eq

@[simp] lemma gaussianBridgeEndpoint_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (e : ScalarNormalBlock d) : gaussianBridgeEndpoint d 0 x e = x := by
  simp [gaussianBridgeEndpoint]

end SqrtDiffusion.Simulation

