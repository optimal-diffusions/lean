import SqrtDiffusion.Simulation.GaussianTimeLaw
import SqrtDiffusion.Channel.GaussianDensity

/-!
# A finite conditional-normal bridge map

The source-facing domain is a positive horizon and strictly ordered interior
query times. The map uses exactly one fresh vector per interior point, and
never draws or changes the supplied common endpoint. Invalid input returns
one fixed whole array. No drift is evaluated in this module.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SqrtDiffusion.Simulation

abbrev ScalarNormalBlock (d : ℕ) := Fin d → ℝ
abbrev BridgeNormalSeed (d n : ℕ) := Fin n → ScalarNormalBlock d
abbrev BridgePoints (d n : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

def scalarNormalLaw (d : ℕ) : Measure (ScalarNormalBlock d) :=
  Measure.pi fun _ : Fin d => gaussianReal 0 1

def bridgeNormalLaw (d n : ℕ) : Measure (BridgeNormalSeed d n) :=
  Measure.pi fun _ : Fin n => scalarNormalLaw d

instance (d : ℕ) : IsProbabilityMeasure (scalarNormalLaw d) := by
  unfold scalarNormalLaw; infer_instance

instance (d n : ℕ) : IsProbabilityMeasure (bridgeNormalLaw d n) := by
  unfold bridgeNormalLaw; infer_instance

def bridgeVectorNormals {d n : ℕ} (g : BridgeNormalSeed d n) : BridgePoints d n :=
  fun j => WithLp.toLp 2 (g j)

lemma measurable_bridgeVectorNormals (d n : ℕ) :
    Measurable (@bridgeVectorNormals d n) := by
  unfold bridgeVectorNormals
  fun_prop

lemma bridgeVectorNormals_preserving (d n : ℕ) :
    MeasurePreserving (@bridgeVectorNormals d n) (bridgeNormalLaw d n)
      (Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  exact measurePreserving_pi _ _ fun _ =>
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One conditional-normal step, with a fixed remaining endpoint. -/
def bridgeStep (h u : ℝ) (x y g : E) : E :=
  x + (u / h) • (y - x) + Real.sqrt (2 * u * (h-u) / h) • g

/-- Finite forward generation, retaining the supplied endpoint at every stage. -/
def bridgeRec : (n : ℕ) → ℝ → E → E → (Fin n → ℝ) → (Fin n → E) → Fin n → E
  | 0, _, _, _, _, _ => Fin.elim0
  | n+1, h, x, y, t, g =>
      let z := bridgeStep h (t 0) x y (g 0)
      Fin.cons z (bridgeRec n (h-t 0) z y
        (fun i => t i.succ-t 0) (Fin.tail g))

@[simp] lemma bridgeRec_zero (h : ℝ) (x y : E) (t : Fin 0 → ℝ) (g : Fin 0 → E) :
    bridgeRec 0 h x y t g = Fin.elim0 := rfl

@[simp] lemma bridgeRec_succ_zero (n : ℕ) (h : ℝ) (x y : E)
    (t : Fin (n+1) → ℝ) (g : Fin (n+1) → E) :
    bridgeRec (n+1) h x y t g 0 = bridgeStep h (t 0) x y (g 0) := rfl

@[simp] lemma bridgeRec_succ_succ (n : ℕ) (h : ℝ) (x y : E)
    (t : Fin (n+1) → ℝ) (g : Fin (n+1) → E) (j : Fin n) :
    bridgeRec (n+1) h x y t g j.succ =
      bridgeRec n (h-t 0) (bridgeStep h (t 0) x y (g 0)) y
        (fun i => t i.succ-t 0) (Fin.tail g) j := rfl

lemma bridgeStep_add (h u : ℝ) (x₁ x₂ y₁ y₂ g₁ g₂ : E) :
    bridgeStep h u (x₁+x₂) (y₁+y₂) (g₁+g₂) =
      bridgeStep h u x₁ y₁ g₁ + bridgeStep h u x₂ y₂ g₂ := by
  unfold bridgeStep
  module

lemma bridgeStep_smul (h u c : ℝ) (x y g : E) :
    bridgeStep h u (c • x) (c • y) (c • g) = c • bridgeStep h u x y g := by
  unfold bridgeStep
  module

lemma bridgeRec_add (n : ℕ) (h : ℝ) (x₁ x₂ y₁ y₂ : E)
    (t : Fin n → ℝ) (g₁ g₂ : Fin n → E) :
    bridgeRec n h (x₁+x₂) (y₁+y₂) t (g₁+g₂) =
      bridgeRec n h x₁ y₁ t g₁ + bridgeRec n h x₂ y₂ t g₂ := by
  induction n generalizing h x₁ x₂ y₁ y₂ with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact bridgeStep_add _ _ _ _ _ _ _ _
    · simp only [bridgeRec_succ_succ, Pi.add_apply, bridgeStep_add]
      exact congrFun (ih _ _ _ _ _ _ _ _) i

lemma bridgeRec_smul (n : ℕ) (h c : ℝ) (x y : E)
    (t : Fin n → ℝ) (g : Fin n → E) :
    bridgeRec n h (c • x) (c • y) t (c • g) = c • bridgeRec n h x y t g := by
  induction n generalizing h x y with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact bridgeStep_smul _ _ _ _ _ _
    · simp only [bridgeRec_succ_succ, Pi.smul_apply, bridgeStep_smul]
      exact congrFun (ih _ _ _ _ _) i

lemma bridgeRec_zero_noise (n : ℕ) (h : ℝ) (t : Fin n → ℝ) :
    bridgeRec n h (0 : E) 0 t 0 = 0 := by
  have hi := bridgeRec_smul n h 0 (0 : E) 0 t (0 : Fin n → E)
  simpa only [zero_smul] using hi

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_bridgeStep {h u : Ω → ℝ} {x y g : Ω → E}
    (hh : Measurable h) (hu : Measurable u) (hx : Measurable x)
    (hy : Measurable y) (hg : Measurable g) :
    Measurable (fun ω => bridgeStep (h ω) (u ω) (x ω) (y ω) (g ω)) := by
  unfold bridgeStep
  fun_prop

/-- Joint measurability includes the random horizon, endpoint, and time array. -/
lemma measurable_bridgeRec (n : ℕ) {h : Ω → ℝ} {x y : Ω → E}
    {t : Ω → Fin n → ℝ} {g : Ω → Fin n → E}
    (hh : Measurable h) (hx : Measurable x) (hy : Measurable y)
    (ht : Measurable t) (hg : Measurable g) :
    Measurable (fun ω => bridgeRec n (h ω) (x ω) (y ω) (t ω) (g ω)) := by
  induction n generalizing h x y with
  | zero => exact Measurable.of_eval fun i => Fin.elim0 i
  | succ n ih =>
      have hz := measurable_bridgeStep hh ((measurable_pi_apply 0).comp ht) hx hy ((measurable_pi_apply 0).comp hg)
      have htailt : Measurable (fun ω (i : Fin n) => t ω i.succ - t ω 0) :=
        Measurable.of_eval fun i => ((measurable_pi_apply i.succ).comp ht).sub ((measurable_pi_apply 0).comp ht)
      have htailg : Measurable (fun ω => Fin.tail (g ω)) :=
        Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hg
      have hi := ih (hh.sub ((measurable_pi_apply 0).comp ht)) hz hy htailt htailg
      apply Measurable.of_eval
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hz
      · exact (measurable_pi_apply j).comp hi

end Geometry

/-- Strict source domain; the positive-horizon test is needed even at order zero. -/
def bridgeValid (n : ℕ) (h : ℝ) (t : Fin n → ℝ) : Prop :=
  0 < h ∧ t ∈ orderedTimes n h

lemma measurableSet_bridgeValid (n : ℕ) :
    MeasurableSet {p : ℝ × (Fin n → ℝ) | bridgeValid n p.1 p.2} := by
  change MeasurableSet {p : ℝ × (Fin n → ℝ) |
    0 < p.1 ∧ StrictMono p.2 ∧ ∀ j, 0 < p.2 j ∧ p.2 j < p.1}
  simp only [StrictMono, ofPred_and, ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_fst).inter ?_
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt
        ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd)
  · exact MeasurableSet.iInter fun j =>
      (measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_lt ((measurable_pi_apply j).comp measurable_snd) measurable_fst)

lemma orderedTimes_shift_tail {n : ℕ} {h : ℝ} {t : Fin (n+1) → ℝ}
    (ht : t ∈ orderedTimes (n+1) h) :
    (fun i : Fin n => t i.succ-t 0) ∈ orderedTimes n (h-t 0) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    exact sub_lt_sub_right (ht.1 (Fin.succ_lt_succ_iff.mpr hij)) _
  · intro i
    exact ⟨sub_pos.mpr (ht.1 (Fin.succ_pos i)), sub_lt_sub_right (ht.2 i.succ).2 _⟩

lemma bridgeStep_variance_pos {h u : ℝ} (hu : 0 < u) (huh : u < h) :
    0 < 2 * u * (h-u) / h := by
  exact div_pos (mul_pos (mul_pos (by norm_num) hu) (sub_pos.mpr huh)) (lt_trans hu huh)

section Mean
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bridgeMean (h : ℝ) (x y : E) (u : ℝ) : E := x + (u/h) • (y-x)

lemma bridgeMean_comp {h u : ℝ} (hh : h ≠ 0) (hhu : h-u ≠ 0)
    (x y : E) (v : ℝ) :
    bridgeMean (h-u) (bridgeMean h x y u) y (v-u) = bridgeMean h x y v := by
  have hc : u/h + ((v-u)/(h-u)) * (1-u/h) = v/h := by
    field_simp
    ring
  have he : y - (x + (u/h) • (y-x)) = (1-u/h) • (y-x) := by module
  unfold bridgeMean
  rw [he]
  calc
    _ = x + (u/h + ((v-u)/(h-u)) * (1-u/h)) • (y-x) := by module
    _ = _ := by rw [hc]

lemma bridgeRec_mean (n : ℕ) {h : ℝ} (hh : 0 < h) (x y : E)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) (j : Fin n) :
    bridgeRec n h x y t 0 j = bridgeMean h x y (t j) := by
  induction n generalizing h x y with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [bridgeStep, bridgeMean]
    · rw [bridgeRec_succ_succ]
      have htail : Fin.tail (0 : Fin (n+1) → E) = 0 := rfl
      rw [htail, ih (sub_pos.mpr (ht.2 0).2) _ _ (orderedTimes_shift_tail ht)]
      simp only [Pi.zero_apply, bridgeStep, smul_zero, add_zero]
      exact bridgeMean_comp (ne_of_gt hh) (ne_of_gt (sub_pos.mpr (ht.2 0).2)) x y _

lemma bridgeRec_eq_mean_add_noise (n : ℕ) {h : ℝ} (hh : 0 < h) (x y : E)
    {t : Fin n → ℝ} (ht : t ∈ orderedTimes n h) (g : Fin n → E) (j : Fin n) :
    bridgeRec n h x y t g j =
      bridgeMean h x y (t j) + bridgeRec n h 0 0 t g j := by
  have he := congrFun (bridgeRec_add n h x 0 y 0 t 0 g) j
  simpa only [add_zero, zero_add, Pi.add_apply, bridgeRec_mean n hh x y ht j] using he

variable [FiniteDimensional ℝ E]

/-- The actual zero-endpoint recurrence is a finite continuous linear map. -/
def bridgeNoiseCLM (n : ℕ) (h : ℝ) (t : Fin n → ℝ) :
    (Fin n → E) →L[ℝ] (Fin n → E) :=
  LinearMap.toContinuousLinearMap {
    toFun := bridgeRec n h 0 0 t
    map_add' := by
      intro g₁ g₂
      simpa only [add_zero] using bridgeRec_add n h (0 : E) 0 0 0 t g₁ g₂
    map_smul' := by
      intro c g
      simpa only [smul_zero, RingHom.id_apply] using bridgeRec_smul n h c (0 : E) 0 t g }

@[simp] lemma bridgeNoiseCLM_apply (n : ℕ) (h : ℝ) (t : Fin n → ℝ) (g : Fin n → E) :
    bridgeNoiseCLM (E := E) n h t g = bridgeRec n h 0 0 t g := rfl

end Mean

/-- Coefficients of the fresh normals in the explicit conditional-normal recurrence. -/
def bridgeCoeff : (n : ℕ) → ℝ → (Fin n → ℝ) → Fin n → Fin n → ℝ
  | 0, _, _ => Fin.elim0
  | n+1, h, t =>
    let u := t 0
    let σ := Real.sqrt (2*u*(h-u)/h)
    Fin.cons (Fin.cons σ 0) (fun i =>
      Fin.cons ((1-(t i.succ-u)/(h-u))*σ)
        (bridgeCoeff n (h-u) (fun k => t k.succ-u) i))

lemma bridgeRec_noise_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {h : ℝ} (hh : 0 < h) {t : Fin n → ℝ}
    (ht : t ∈ orderedTimes n h) (g : Fin n → E) (j : Fin n) :
    bridgeRec n h 0 0 t g j = ∑ k, bridgeCoeff n h t j k • g k := by
  induction n generalizing h with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [bridgeCoeff, Fin.sum_univ_succ, bridgeStep]
    · rw [bridgeRec_succ_succ,
        bridgeRec_eq_mean_add_noise n (sub_pos.mpr (ht.2 0).2) _ _ (orderedTimes_shift_tail ht),
        ih (sub_pos.mpr (ht.2 0).2) (orderedTimes_shift_tail ht)]
      simp only [bridgeCoeff, Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.tail, bridgeMean, bridgeStep, sub_self, smul_zero, zero_add]
      module

lemma bridgeCovariance_shift {h u : ℝ} (hh : h ≠ 0) (hhu : h-u ≠ 0) (v w : ℝ) :
    ((1-(v-u)/(h-u)) * (1-(w-u)/(h-u))) * (2*u*(h-u)/h) +
      2*(min (v-u) (w-u) - (v-u)*(w-u)/(h-u)) =
        2*(min v w - v*w/h) := by
  rw [min_sub_sub_right]
  field_simp
  ring

/-- The coefficient Gram matrix is precisely twice the finite bridge covariance. -/
lemma bridgeCoeff_gram (n : ℕ) {h : ℝ} (hh : 0 < h) {t : Fin n → ℝ}
    (ht : t ∈ orderedTimes n h) (i j : Fin n) :
    (∑ k, bridgeCoeff n h t i k * bridgeCoeff n h t j k) =
      2 * (min (t i) (t j) - t i * t j / h) := by
  induction n generalizing h with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hv : 0 ≤ 2*t 0*(h-t 0)/h := (bridgeStep_variance_pos (ht.2 0).1 (ht.2 0).2).le
    have hs : Real.sqrt (2*t 0*(h-t 0)/h)^2 = 2*t 0*(h-t 0)/h := Real.sq_sqrt hv
    have hhne := ne_of_gt hh
    have hune := ne_of_gt (sub_pos.mpr (ht.2 0).2)
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp only [bridgeCoeff, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, min_self]
        rw [← sq, hs]
        field_simp
      · simp only [bridgeCoeff, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
          Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
        rw [min_eq_left (ht.1 (Fin.succ_pos b)).le]
        have he : Real.sqrt (2*t 0*(h-t 0)/h) *
            ((1-(t b.succ-t 0)/(h-t 0))*Real.sqrt (2*t 0*(h-t 0)/h)) =
            (1-(t b.succ-t 0)/(h-t 0)) * (2*t 0*(h-t 0)/h) := by
          linear_combination (1-(t b.succ-t 0)/(h-t 0)) * hs
        rw [he]
        field_simp
        ring
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp only [bridgeCoeff, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ,
          Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        rw [min_eq_right (ht.1 (Fin.succ_pos a)).le]
        have he : ((1-(t a.succ-t 0)/(h-t 0))*Real.sqrt (2*t 0*(h-t 0)/h)) *
            Real.sqrt (2*t 0*(h-t 0)/h) =
            (1-(t a.succ-t 0)/(h-t 0)) * (2*t 0*(h-t 0)/h) := by
          linear_combination (1-(t a.succ-t 0)/(h-t 0)) * hs
        rw [he]
        field_simp
        ring
      · simp only [bridgeCoeff, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ]
        rw [ih (sub_pos.mpr (ht.2 0).2) (orderedTimes_shift_tail ht)]
        have he : ((1-(t a.succ-t 0)/(h-t 0))*Real.sqrt (2*t 0*(h-t 0)/h)) *
            ((1-(t b.succ-t 0)/(h-t 0))*Real.sqrt (2*t 0*(h-t 0)/h)) =
            ((1-(t a.succ-t 0)/(h-t 0)) * (1-(t b.succ-t 0)/(h-t 0))) *
              (2*t 0*(h-t 0)/h) := by
          linear_combination ((1-(t a.succ-t 0)/(h-t 0)) * (1-(t b.succ-t 0)/(h-t 0))) * hs
        rw [he]
        exact bridgeCovariance_shift hhne hune _ _

/-- One fixed whole-array fallback, not a collection of repaired coordinates. -/
def gaussianBridge (d n : ℕ) (h : ℝ) (x y : EuclideanSpace ℝ (Fin d))
    (fallback : BridgePoints d n) (t : Fin n → ℝ)
    (g : BridgeNormalSeed d n) : BridgePoints d n := by
  classical
  exact if bridgeValid n h t then bridgeRec n h x y t (bridgeVectorNormals g) else fallback

lemma gaussianBridge_of_valid {d n : ℕ} {h : ℝ} (x y : EuclideanSpace ℝ (Fin d))
    (fallback : BridgePoints d n) {t : Fin n → ℝ} (g : BridgeNormalSeed d n)
    (ht : bridgeValid n h t) :
    gaussianBridge d n h x y fallback t g = bridgeRec n h x y t (bridgeVectorNormals g) := by
  simp [gaussianBridge, ht]

lemma gaussianBridge_of_invalid {d n : ℕ} {h : ℝ} (x y : EuclideanSpace ℝ (Fin d))
    (fallback : BridgePoints d n) {t : Fin n → ℝ} (g : BridgeNormalSeed d n)
    (ht : ¬bridgeValid n h t) : gaussianBridge d n h x y fallback t g = fallback := by
  simp [gaussianBridge, ht]

lemma gaussianBridge_of_nonpos {d n : ℕ} {h : ℝ} (hh : h ≤ 0)
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    (t : Fin n → ℝ) (g : BridgeNormalSeed d n) :
    gaussianBridge d n h x y fallback t g = fallback :=
  gaussianBridge_of_invalid x y fallback g (fun ht => (not_lt_of_ge hh) ht.1)

lemma gaussianBridge_of_duplicate {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (g : BridgeNormalSeed d n) {i j : Fin n}
    (hij : i ≠ j) (ht : t i = t j) :
    gaussianBridge d n h x y fallback t g = fallback := by
  apply gaussianBridge_of_invalid
  intro hv
  exact hij (hv.2.1.injective ht)

lemma gaussianBridge_of_time_ge_h {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (g : BridgeNormalSeed d n) (j : Fin n) (hj : h ≤ t j) :
    gaussianBridge d n h x y fallback t g = fallback := by
  apply gaussianBridge_of_invalid
  intro hv
  exact not_lt_of_ge hj (hv.2.2 j).2

lemma gaussianBridge_of_time_nonpos {d n : ℕ} {h : ℝ}
    (x y : EuclideanSpace ℝ (Fin d)) (fallback : BridgePoints d n)
    {t : Fin n → ℝ} (g : BridgeNormalSeed d n) (j : Fin n) (hj : t j ≤ 0) :
    gaussianBridge d n h x y fallback t g = fallback := by
  apply gaussianBridge_of_invalid
  intro hv
  exact not_lt_of_ge hj (hv.2.2 j).1

lemma measurable_gaussianBridge {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    {h : Ω → ℝ} {x y : Ω → EuclideanSpace ℝ (Fin d)}
    {fallback : Ω → BridgePoints d n} {t : Ω → Fin n → ℝ} {g : Ω → BridgeNormalSeed d n}
    (hh : Measurable h) (hx : Measurable x) (hy : Measurable y)
    (hf : Measurable fallback) (ht : Measurable t) (hg : Measurable g) :
    Measurable (fun ω => gaussianBridge d n (h ω) (x ω) (y ω) (fallback ω) (t ω) (g ω)) := by
  unfold gaussianBridge
  exact Measurable.ite ((measurableSet_bridgeValid n).preimage (hh.prodMk ht))
    (measurable_bridgeRec n hh hx hy ht ((measurable_bridgeVectorNormals d n).comp hg)) hf

end SqrtDiffusion.Simulation
