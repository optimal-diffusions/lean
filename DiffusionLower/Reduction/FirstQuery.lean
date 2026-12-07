import DiffusionLower.Model.PointMass
import DiffusionLower.Reduction.ReferenceKL
import SqrtDiffusion.Channel.GaussianLinearMGF
import SqrtDiffusion.Probability.EntropyDistance
import Mathlib.Probability.Moments.Basic

/-!
# A first query is necessary

Source: `main_lower.tex`, Lemma `lem:first-query`, Section 2.3.

A uniform sign hides which of two point priors on one line is the target.  The
reference field is the one for the positive sign, so a query reveals the sign
with probability at most one half, an output chosen independently lands in the
private half space with probability at most one half, and the target puts almost
all of its mass there.  The reference-coupling bound then forces a positive
expected number of score evaluations.

Two deviations from the source, both in absolute constants.  The source
separates the atoms by `√δ` and reads the target mass off `Φ_G(1) ≈ 0.841`;
the sub-Gaussian tail available here gives only `1 - e^{-K²/2}`, so the
separation is `√(2δ)` and the mass bound is `1 - e⁻¹ ≈ 0.632`.  Consequently the
original hypothesis is `ε_TV ≤ 1/16`, and the original conclusion is
`q(𝒜) ≥ 1/8` rather than `≥ 1/4`. The additional eighth-TV theorem preserves
the source range `ε_TV ≤ 1/8` with the smaller absolute count bound `1/128`.  The second moment stays inside the class
because `2δ ≤ 2 ≤ d` under `ass:data`.  Every use of this lemma downstream
treats its constant as an unspecified absolute constant.
-/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace DiffusionLower

variable {d : ℕ}

/-! ### A Gaussian tail bound -/

/-- Chernoff's inequality for a unit linear functional of a standard Gaussian. -/
theorem stdGaussian_inner_tail {v : Euc d} (hv : ‖v‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    (stdGaussian (Euc d)).real {g | a ≤ inner ℝ v g} ≤ Real.exp (-(a ^ 2 / 2)) := by
  have hint := SqrtDiffusion.Channel.integrable_stdGaussian_exp_inner v a
  have h := ProbabilityTheory.measure_ge_le_exp_mul_mgf
    (μ := stdGaussian (Euc d)) (X := fun g => inner ℝ v g) (t := a) a ha hint
  have hmgf : mgf (fun g : Euc d => inner ℝ v g) (stdGaussian (Euc d)) a
      = Real.exp (a ^ 2 / 2) := by
    rw [mgf, SqrtDiffusion.Channel.integral_stdGaussian_exp_inner v a, hv]
    norm_num
  rw [hmgf] at h
  refine h.trans (le_of_eq ?_)
  rw [← Real.exp_add]
  ring_nf

/-! ### The two point priors -/

/-- The sign attached to a Boolean label. -/
def sgn (s : Bool) : ℝ := if s then 1 else -1

theorem sgn_sq (s : Bool) : sgn s * sgn s = 1 := by cases s <;> norm_num [sgn]

theorem abs_sgn (s : Bool) : |sgn s| = 1 := by cases s <;> norm_num [sgn]

/-- The hidden point prior's atom. -/
noncomputable def signPoint (e : Euc d) (δ : ℝ) (s : Bool) : Euc d :=
  (sgn s * Real.sqrt (2 * δ)) • e

/-- The private event: the half space on the hidden side. -/
def signEvent (e : Euc d) (s : Bool) : Set (Euc d) :=
  {x | 0 < sgn s * inner ℝ e x}

theorem measurableSet_signEvent (e : Euc d) (s : Bool) :
    MeasurableSet (signEvent e s) := by
  have : Measurable fun x : Euc d => sgn s * inner ℝ e x := by fun_prop
  exact measurableSet_lt measurable_const this

theorem signEvent_disjoint (e : Euc d) (x : Euc d) :
    ¬ (x ∈ signEvent e true ∧ x ∈ signEvent e false) := by
  rintro ⟨h1, h2⟩
  simp only [signEvent, Set.mem_ofPred_eq, sgn] at h1 h2
  norm_num at h1 h2
  linarith

/-- The exact score of a point mass, as an everywhere-defined field. -/
noncomputable def pointField (x₀ : Euc d) : Field d := fun t x => t⁻¹ • (x₀ - x)

theorem measurable_pointField (x₀ : Euc d) :
    Measurable fun q : Query d => pointField x₀ q.1 q.2 := by
  unfold pointField
  fun_prop

theorem isAdmissibleField_pointField {δ esc : ℝ} (hδ : 0 < δ) (x₀ : Euc d) :
    IsAdmissibleField d δ esc (Measure.dirac x₀) (pointField x₀) where
  measurable := measurable_pointField x₀
  score_error := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hδ ht
    have hzero : ∀ x : Euc d,
        pointField x₀ t x - exactScore (Measure.dirac x₀) t x = 0 := by
      intro x
      rw [exactScore_dirac htpos]
      simp [pointField]
    simp only [hzero, norm_zero]
    simp

theorem norm_signPoint_sq {e : Euc d} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 ≤ δ) (s : Bool) :
    ‖signPoint e δ s‖ ^ 2 = 2 * δ := by
  rw [signPoint, norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul, abs_sgn, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]

/-- The admissible input hiding the sign `s`. -/
noncomputable def signInput {e : Euc d} (he : ‖e‖ = 1) {dstar δ esc : ℝ}
    (hd : 2 ≤ d) (hdstar : 1 ≤ dstar) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (s : Bool) :
    Input d dstar δ esc where
  prior := Measure.dirac (signPoint e δ s)
  field := pointField (signPoint e δ s)
  prior_ok := by
    refine isAdmissiblePrior_dirac hδ hdstar _ ?_
    rw [norm_signPoint_sq he (le_of_lt hδ) s]
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  field_ok := isAdmissibleField_pointField hδ _

/-! ### The target keeps almost all of its mass on the private half space -/

theorem target_signEvent_ge {e : Euc d} (he : ‖e‖ = 1) {δ : ℝ} (hδ : 0 < δ) (s : Bool) :
    1 - Real.exp (-1) ≤
      (smoothed (Measure.dirac (signPoint e δ s)) δ).real (signEvent e s) := by
  set x₀ := signPoint e δ s with hx₀
  set v : Euc d := -(sgn s • e) with hv₀
  have hv : ‖v‖ = 1 := by
    rw [hv₀, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs, abs_sgn]
  have hsd : (0 : ℝ) < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsplit : Real.sqrt (2 * δ) = Real.sqrt 2 * Real.sqrt δ :=
    Real.sqrt_mul (by norm_num) δ
  -- the preimage of the private event
  have hpre : (fun g : Euc d => x₀ + Real.sqrt δ • g) ⁻¹' (signEvent e s)
      = {g : Euc d | inner ℝ v g < Real.sqrt 2} := by
    ext g
    have hinner : inner ℝ e (x₀ + Real.sqrt δ • g)
        = sgn s * Real.sqrt (2 * δ) + Real.sqrt δ * inner ℝ e g := by
      rw [inner_add_right, hx₀, signPoint, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he]
      ring
    have hvg : inner ℝ v g = -(sgn s * inner ℝ e g) := by
      rw [hv₀, inner_neg_left, real_inner_smul_left]
    simp only [Set.mem_preimage, signEvent, Set.mem_ofPred_eq, hinner, hvg]
    rw [show sgn s * (sgn s * Real.sqrt (2 * δ) + Real.sqrt δ * inner ℝ e g)
        = Real.sqrt (2 * δ) + Real.sqrt δ * (sgn s * inner ℝ e g) by
      rw [mul_add, ← mul_assoc, sgn_sq]; ring]
    rw [hsplit]
    constructor
    · intro h
      nlinarith [h]
    · intro h
      nlinarith [h]
  have hmeasP : MeasurableSet {g : Euc d | inner ℝ v g < Real.sqrt 2} := by
    have : Measurable fun g : Euc d => inner ℝ v g := by fun_prop
    exact measurableSet_lt this measurable_const
  have hcompl : {g : Euc d | inner ℝ v g < Real.sqrt 2}ᶜ
      = {g : Euc d | Real.sqrt 2 ≤ inner ℝ v g} := by
    ext g; simp [not_lt]
  have htail : (stdGaussian (Euc d)).real {g : Euc d | Real.sqrt 2 ≤ inner ℝ v g}
      ≤ Real.exp (-1) := by
    have h := stdGaussian_inner_tail hv (a := Real.sqrt 2) (Real.sqrt_nonneg 2)
    rwa [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), show (2:ℝ)/2 = 1 by norm_num] at h
  have hsum := measureReal_add_measureReal_compl (μ := stdGaussian (Euc d)) hmeasP
  rw [hcompl] at hsum
  rw [smoothed_dirac, Measure.real,
    Measure.map_apply (by fun_prop) (measurableSet_signEvent e s), hpre]
  have : (stdGaussian (Euc d)).real {g : Euc d | inner ℝ v g < Real.sqrt 2}
      = ((stdGaussian (Euc d)) {g : Euc d | inner ℝ v g < Real.sqrt 2}).toReal := rfl
  rw [← this]
  have huniv : (stdGaussian (Euc d)).real Set.univ = 1 := by
    simp [Measure.real]
  rw [huniv] at hsum
  linarith

/-! ### The uniform hidden sign -/

/-- The uniform law on the hidden sign. -/
noncomputable def uniformBool : Measure Bool :=
  ENNReal.ofReal (1 / 2) • (Measure.dirac true + Measure.dirac false)

theorem uniformBool_singleton (b : Bool) : uniformBool {b} = ENNReal.ofReal (1 / 2) := by
  cases b <;> simp [uniformBool]

instance : IsProbabilityMeasure uniformBool := by
  constructor
  have h : (Set.univ : Set Bool) = {true} ∪ {false} := by
    ext b; cases b <;> simp
  rw [h, measure_union (by simp) (measurableSet_singleton false),
    uniformBool_singleton, uniformBool_singleton, ← ENNReal.ofReal_add (by norm_num)
      (by norm_num)]
  norm_num

theorem uniformBool_le_half {S : Set Bool} {b : Bool} (h : S ⊆ {b}) :
    uniformBool S ≤ ENNReal.ofReal (1 / 2) :=
  le_trans (measure_mono h) (le_of_eq (uniformBool_singleton b))

theorem measurable_boolFamily {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : Bool → X → Y) (hf : ∀ b, Measurable (f b)) :
    Measurable fun p : Bool × X => f p.1 p.2 := by
  intro S hS
  have hset : (fun p : Bool × X => f p.1 p.2) ⁻¹' S
      = (({true} : Set Bool) ×ˢ (f true ⁻¹' S))
        ∪ (({false} : Set Bool) ×ˢ (f false ⁻¹' S)) := by
    ext ⟨b, x⟩; cases b <;> simp
  rw [hset]
  exact ((measurableSet_singleton true).prod (hf true hS)).union
    ((measurableSet_singleton false).prod (hf false hS))

theorem measurableSet_boolGraph {X : Type*} [MeasurableSpace X] (S : Bool → Set X)
    (hS : ∀ b, MeasurableSet (S b)) : MeasurableSet {p : Bool × X | p.2 ∈ S p.1} := by
  have hset : {p : Bool × X | p.2 ∈ S p.1}
      = (({true} : Set Bool) ×ˢ S true) ∪ (({false} : Set Bool) ×ˢ S false) := by
    ext ⟨b, x⟩; cases b <;> simp
  rw [hset]
  exact ((measurableSet_singleton true).prod (hS true)).union
    ((measurableSet_singleton false).prod (hS false))

private theorem exp_neg_one_lt : Real.exp (-1) < 3 / 8 := by
  have h : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg, inv_lt_comm₀ hpos (by norm_num)]
  linarith

/-! ### The lemma -/

/-- The actual sign-input reference experiment forces any count below the
strict numerical gap between target and independent-output private mass. -/
theorem first_query_of_gap {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc εTV : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : TerminatesAS A μ dstar δ esc)
    (hTV : uniformTV A μ dstar δ esc ≤ εTV) {q0 : ℝ} (hq0 : 0 ≤ q0)
    (hgap : q0 / 2 + εTV < 1 / 2 - Real.exp (-1)) :
    ENNReal.ofReal q0 ≤ uniformCount A μ dstar δ esc := by
  classical
  obtain ⟨e, he⟩ : ∃ e : Euc d, ‖e‖ = 1 := by
    refine ⟨EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ), ?_⟩
    simp [PiLp.norm_single]
  set I : Bool → Input d dstar δ esc := signInput he hd hdstar hδ hδ1 with hI
  set ref : Query d → Euc d := (I true).oracle with hrefdef
  set hid : Bool → Query d → Euc d := fun s => (I s).oracle with hiddef
  set W : Bool → Set (Query d) := fun s => {q | hid s q ≠ ref q} with hWdef
  by_contra hcon
  rw [not_le] at hcon
  have hne : uniformCount A μ dstar δ esc ≠ ⊤ := hcon.ne_top
  set qq : ℝ := (uniformCount A μ dstar δ esc).toReal with hqqdef
  have hqq0 : 0 ≤ qq := ENNReal.toReal_nonneg
  have hqq : qq < q0 := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hcon
    rwa [ENNReal.toReal_ofReal hq0] at h
  have hucount : uniformCount A μ dstar δ esc = ENNReal.ofReal qq :=
    (ENNReal.ofReal_toReal hne).symm
  -- hypotheses of the reference-coupling bound
  have hmeasW : ∀ s, MeasurableSet (W s) := by
    intro s
    exact (measurableSet_eq_fun (I s).measurable_oracle (I true).measurable_oracle).compl
  have hagree : ∀ s, ∀ q ∉ W s, hid s q = ref q := by
    intro s q hq
    simpa [hWdef] using hq
  have hρ : ∀ q : Query d, uniformBool {s | q ∈ W s} ≤ ENNReal.ofReal (1 / 2) := by
    intro q
    refine uniformBool_le_half (b := false) ?_
    intro s hs
    cases s with
    | false => rfl
    | true => exact ((hs : hid true q ≠ ref q) rfl).elim
  have hu : ∀ y : Euc d, uniformBool {s | y ∈ signEvent e s} ≤ ENNReal.ofReal (1 / 2) := by
    intro y
    by_cases hy : y ∈ signEvent e true
    · refine uniformBool_le_half (b := true) ?_
      intro s hs
      cases s with
      | true => rfl
      | false => exact absurd ⟨hy, hs⟩ (signEvent_disjoint e y)
    · refine uniformBool_le_half (b := false) ?_
      intro s hs
      cases s with
      | false => rfl
      | true => exact absurd hs hy
  have hbound : ENNReal.ofReal (1 / 2) * A.expectedCount ref μ + ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal (qq / 2 + 1 / 2) := by
    have hcnt : A.expectedCount ref μ ≤ ENNReal.ofReal qq := by
      rw [← hucount]
      exact expectedCount_le_uniformCount A μ dstar δ esc (I true)
    calc ENNReal.ofReal (1 / 2) * A.expectedCount ref μ + ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal qq + ENNReal.ofReal (1 / 2) := by gcongr
      _ = ENNReal.ofReal (qq / 2 + 1 / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by linarith)
            (by norm_num)]
          ring_nf
  obtain ⟨c, hc⟩ := A.reference_tv (ν := uniformBool)
    (I true).measurable_oracle
    (measurable_boolFamily _ fun s => (I s).measurable_oracle)
    (measurableSet_boolGraph W hmeasW)
    (measurableSet_boolGraph (signEvent e) (measurableSet_signEvent e))
    hagree hρ hu (hterm (I true))
    (fun s => (I s).target) (b := qq / 2 + 1 / 2) (by linarith)
    (fun s => target_signEvent_ge he hδ s) hbound
  have htvle : SqrtDiffusion.totalVariationDistance ((I c).target) (outputLaw A μ (I c))
      ≤ εTV := le_trans (tv_le_uniformTV A μ dstar δ esc (I c)) hTV
  have : (1 - Real.exp (-1)) - (qq / 2 + 1 / 2) ≤ εTV := le_trans hc htvle
  linarith

/-- **Lemma `lem:first-query`.** Uniform terminal total-variation error at most
`1/16` forces a uniform expected query count at least `1/8`. -/
theorem first_query {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc εTV : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : TerminatesAS A μ dstar δ esc)
    (hTV : uniformTV A μ dstar δ esc ≤ εTV) (hεTV : εTV ≤ 1 / 16) :
    ENNReal.ofReal (1 / 8) ≤ uniformCount A μ dstar δ esc := by
  apply first_query_of_gap A μ hd hdstar hδ hδ1 hterm hTV (by norm_num)
  linarith [exp_neg_one_lt]

/-- The source TV range at most `1/8` still forces a positive absolute count. -/
theorem first_query_tv_eighth {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc εTV : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : TerminatesAS A μ dstar δ esc)
    (hTV : uniformTV A μ dstar δ esc ≤ εTV) (hεTV : εTV ≤ 1 / 8) :
    ENNReal.ofReal (1 / 128) ≤ uniformCount A μ dstar δ esc := by
  apply first_query_of_gap A μ hd hdstar hδ hδ1 hterm hTV (by norm_num)
  have hexp : Real.exp (-1) < 95 / 256 := by
    have h : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [Real.exp_neg, inv_lt_comm₀ hpos (by norm_num)]
    linarith
  linarith

/-- **Lemma `lem:first-query`, forward KL form.**  Pinsker's inequality turns the
KL guarantee into the total-variation hypothesis. -/
theorem first_query_forwardKL {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc ε : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : TerminatesAS A μ dstar δ esc)
    (hKL : uniformForwardKL A μ dstar δ esc ≤ ENNReal.ofReal (ε ^ 2))
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16) :
    ENNReal.ofReal (1 / 8) ≤ uniformCount A μ dstar δ esc := by
  refine first_query A μ hd hdstar hδ hδ1 hterm (εTV := ε) ?_ hε
  refine Real.iSup_le (fun I => ?_) hε0
  have h := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
    I.target (outputLaw A μ I) (ε ^ 2) (by positivity)
    (le_trans (forwardKL_le_uniform A μ dstar δ esc I) hKL)
  rwa [Real.sqrt_sq hε0] at h

/-- **Lemma `lem:first-query`, reverse KL form.** -/
theorem first_query_reverseKL {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (Query d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {dstar δ esc ε : ℝ} (hd : 2 ≤ d) (hdstar : 1 ≤ dstar)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hterm : TerminatesAS A μ dstar δ esc)
    (hKL : uniformReverseKL A μ dstar δ esc ≤ ENNReal.ofReal (ε ^ 2))
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16) :
    ENNReal.ofReal (1 / 8) ≤ uniformCount A μ dstar δ esc := by
  refine first_query A μ hd hdstar hδ hδ1 hterm (εTV := ε) ?_ hε
  refine Real.iSup_le (fun I => ?_) hε0
  have h := SqrtDiffusion.totalVariationDistance_le_sqrt_of_klDiv_le
    (outputLaw A μ I) I.target (ε ^ 2) (by positivity)
    (le_trans (reverseKL_le_uniform A μ dstar δ esc I) hKL)
  rw [Real.sqrt_sq hε0] at h
  rwa [SqrtDiffusion.totalVariationDistance_comm]

end DiffusionLower
