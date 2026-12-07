import SqrtDiffusion.Algorithm.NovemberFORSSourcePoissonCut
import SqrtDiffusion.Simulation.ClippedAcceptance
import Mathlib.Probability.ProductMeasure

/-! Actual candidate, Poisson count, iid estimator tape and independent
acceptance coin for one source row. The cutoff rejects J>n before any
estimator query. All measure comparisons are about this very attempt seed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
namespace SqrtDiffusion.Simulation.CCDR
variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]

abbrev CountSeed (A : Type*) := ℕ × ((ℕ → A) × ℝ)
def countSeedLaw (μ : Measure A) [IsProbabilityMeasure μ] : Measure (CountSeed A) :=
  (poissonMeasure 2).prod ((Measure.infinitePi fun _ : ℕ => μ).prod uniformCoin)
instance (μ : Measure A) [IsProbabilityMeasure μ] : IsProbabilityMeasure (countSeedLaw μ) := by
  unfold countSeedLaw; infer_instance

def markProduct (weight : E → A → ℝ) (x : E) (j : ℕ) (tape : ℕ → A) : ℝ :=
  ∏ k : ↑(Finset.range j), weight x (tape k)

omit [MeasurableSpace E] [MeasurableSpace A] in
theorem markProduct_mem (w : E → A → ℝ) (hw : ∀ x z, w x z ∈ Icc 0 1)
    (x : E) (j : ℕ) (tape : ℕ → A) : markProduct w x j tape ∈ Icc 0 1 := by
  constructor
  · exact Finset.prod_nonneg fun k _ => (hw x (tape k)).1
  · exact Finset.prod_le_one₀ (fun k _ => (hw x (tape k)).1) (fun k _ => (hw x (tape k)).2)

theorem markProduct_measurable_fixed (w : E → A → ℝ) (hw : Measurable (Function.uncurry w))
    (j : ℕ) : Measurable (fun z : E × (ℕ → A) => markProduct w z.1 j z.2) := by
  unfold markProduct
  exact Finset.measurable_prod _ (fun k _ => hw.comp (measurable_fst.prodMk
    ((measurable_pi_apply _).comp measurable_snd)))

theorem markProduct_measurable (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) :
    Measurable (fun z : E × CountSeed A => markProduct w z.1 z.2.1 z.2.2.1) := by
  have hm : Measurable (fun p : (E × (ℕ → A)) × ℕ => markProduct w p.1.1 p.2 p.1.2) :=
    measurable_from_prod_countable_left fun i => markProduct_measurable_fixed w hw i
  exact hm.comp ((measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
    (measurable_fst.comp measurable_snd))

theorem product_gate_section (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1)
    (x : E) (j : ℕ) :
    ((Measure.infinitePi fun _ : ℕ => μ).prod uniformCoin)
      {p : (ℕ → A) × ℝ | p.2 ≤ markProduct w x j p.1} =
      ENNReal.ofReal ((∫ z, w x z ∂μ)^j) := by
  let law := Measure.infinitePi fun _ : ℕ => μ
  have hf : Measurable (markProduct w x j) := (markProduct_measurable_fixed w hw j).comp
    (measurable_const.prodMk measurable_id)
  have hi : Integrable (markProduct w x j) law := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
    (.of_forall (fun tape => by
      rw [Real.norm_eq_abs,abs_of_nonneg (markProduct_mem w h01 x j tape).1]
      exact (markProduct_mem w h01 x j tape).2))
  have ha : MeasurableSet {p : (ℕ → A) × ℝ | p.2 ≤ markProduct w x j p.1} :=
    measurableSet_le measurable_snd (hf.comp measurable_fst)
  rw [Measure.prod_apply ha]
  have hsec : (fun tape : ℕ → A => uniformCoin (Prod.mk tape ⁻¹' {p : (ℕ → A) × ℝ |
      p.2 ≤ markProduct w x j p.1})) = fun tape => ENNReal.ofReal (markProduct w x j tape) :=
    funext fun tape => uniformCoin_Iic _ (markProduct_mem w h01 x j tape).1 (markProduct_mem w h01 x j tape).2
  rw [hsec,←ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun a => (markProduct_mem w h01 x j a).1)]
  congr 1
  let I := Finset.range j
  let F := fun t : I → A => ∏ k, w x (t k)
  have hF : Measurable F := Finset.measurable_prod _ (fun k _ => hw.of_uncurry_left.comp (measurable_pi_apply k))
  have hrest := integral_restrict_infinitePi (μ := fun _ : ℕ => μ) (s := I) (f := F) hF.aestronglyMeasurable
  change (∫ tape, F (I.restrict tape) ∂law) = _
  rw [hrest]
  simpa only [F,I,Fintype.card_coe,Finset.card_range] using
    (integral_fintype_prod_eq_pow (ι := I) (w x) (μ := μ))

/-- The guard is external to the product gate: if it fails no mark is read. -/
def guardedAccept (keep : ℕ → Bool) (w : E → A → ℝ) (seed : E × CountSeed A) : Bool :=
  if keep seed.2.1 then (if seed.2.2.2 ≤ markProduct w seed.1 seed.2.1 seed.2.2.1 then true else false) else false

theorem measurable_guardedAccept (keep : ℕ → Bool) (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) :
    Measurable (guardedAccept keep w) := by
  have hk : Measurable (fun z : E × CountSeed A => keep z.2.1) :=
    (Measurable.of_discrete : Measurable keep).comp (measurable_fst.comp measurable_snd)
  have hP := measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
    (markProduct_measurable w hw)
  unfold guardedAccept
  exact Measurable.ite (hk (measurableSet_singleton true))
    (Measurable.ite hP measurable_const measurable_const)
    measurable_const

def expectedMark (μ : Measure A) (w : E → A → ℝ) (x : E) : ℝ≥0 := (∫ z, w x z ∂μ).toNNReal

omit [MeasurableSpace E] in
theorem expectedMark_spec (μ : Measure A) [IsProbabilityMeasure μ] (w : E → A → ℝ)
    (h01 : ∀ x z, w x z ∈ Icc 0 1) (x : E) :
    (expectedMark μ w x : ℝ) = ∫ z, w x z ∂μ := Real.coe_toNNReal _ (integral_nonneg fun z => (h01 x z).1)

omit [MeasurableSpace E] in
theorem expectedMark_le_one (μ : Measure A) [IsProbabilityMeasure μ] (w : E → A → ℝ)
    (h01 : ∀ x z, w x z ∈ Icc 0 1) (x : E) : expectedMark μ w x ≤ 1 := by
  change (expectedMark μ w x : ℝ) ≤ 1
  rw [expectedMark_spec μ w h01]
  simpa using integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (h01 x z).1)
    (integrable_const (μ := μ) (1:ℝ)) (Filter.Eventually.of_forall fun z => (h01 x z).2)

theorem count_seed_section (μ : Measure A) [IsProbabilityMeasure μ] (w : E → A → ℝ)
    (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1)
    (keep : ℕ → Bool) (x : E) :
    countSeedLaw μ {v | guardedAccept keep w (x,v) = true} =
      ENNReal.ofReal (∑' j : ℕ, if keep j then countMass 2 j*(expectedMark μ w x:ℝ)^j else 0) := by
  let m : ℝ := expectedMark μ w x
  have hm : 0 ≤ m := (expectedMark μ w x).property
  have hm1 : m ≤ 1 := by exact_mod_cast expectedMark_le_one μ w h01 x
  have hset : MeasurableSet {v : CountSeed A | guardedAccept keep w (x,v) = true} :=
    ((measurable_guardedAccept keep w hw).comp (measurable_const.prodMk measurable_id))
      (measurableSet_singleton true)
  rw [countSeedLaw,Measure.prod_apply hset]
  let g := fun j : ℕ => if keep j then m^j else 0
  have hg01 (j : ℕ) : g j ∈ Icc 0 1 := by
    dsimp only [g]; split <;> simp [pow_nonneg hm,pow_le_one₀ hm hm1]
  have hsec (j : ℕ) :
      ((Measure.infinitePi fun _ : ℕ => μ).prod uniformCoin)
        (Prod.mk j ⁻¹' {v | guardedAccept keep w (x,v) = true}) = ENNReal.ofReal (g j) := by
    cases hr : keep j
    · have hE : Prod.mk j ⁻¹' {v | guardedAccept keep w (x,v) = true} = ∅ := by
        ext z; simp [guardedAccept,hr]
      rw [hE,measure_empty]; simp [g,hr]
    · have hE : Prod.mk j ⁻¹' {v | guardedAccept keep w (x,v) = true} =
          {p : (ℕ → A) × ℝ | p.2 ≤ markProduct w x j p.1} := by
        ext z; simp [guardedAccept,hr]
      rw [hE,product_gate_section μ w hw h01]
      simp [g,m,hr,expectedMark_spec μ w h01]
  rw [show (fun j : ℕ => ((Measure.infinitePi fun _ : ℕ => μ).prod uniformCoin)
      (Prod.mk j ⁻¹' {v | guardedAccept keep w (x,v) = true})) =
        fun j => ENNReal.ofReal (g j) from funext hsec]
  have hi : Integrable g (poissonMeasure 2) := (integrable_const (1:ℝ)).mono' Measurable.of_discrete.aestronglyMeasurable
    (.of_forall fun j => by rw [Real.norm_eq_abs,abs_of_nonneg (hg01 j).1]; exact (hg01 j).2)
  rw [←ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun j => (hg01 j).1), integral_poissonMeasure]
  congr 1
  congr 1
  funext j
  rw [countMass,poissonMeasure_real_singleton]
  cases hj : keep j <;> simp [g,m,hj]

/-- Disintegrate the singleAttempt submeasure against its sampled candidate,
using the original product seed and actual gate, including both cutoffs. -/
theorem guardedSingleAccepted (q : Measure E) (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1)
    (keep : ℕ → Bool) :
    singleAccepted (q.prod (countSeedLaw μ)) (guardedAccept keep w) Prod.fst =
      q.withDensity (fun x => ENNReal.ofReal (∑' j : ℕ,
        if keep j then countMass 2 j*(expectedMark μ w x:ℝ)^j else 0)) := by
  ext s hs
  have ha := measurableSet_acceptanceEvent _ (measurable_guardedAccept keep w hw)
  rw [singleAccepted,Measure.map_apply measurable_fst hs,Measure.restrict_apply (measurable_fst hs),
    Measure.prod_apply ((measurable_fst hs).inter ha),withDensity_apply _ hs,←lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ acceptanceEvent (guardedAccept keep w)) =
        {v | guardedAccept keep w (x,v) = true} := by
      ext z; simp [hx,acceptanceEvent]
    rw [he,count_seed_section μ w hw h01,indicator_of_mem hx]
  · have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' s ∩ acceptanceEvent (guardedAccept keep w)) = ∅ := by
      ext z; simp [hx]
    rw [he,measure_empty,indicator_of_notMem hx]


def uncutAccept (w : E → A → ℝ) := guardedAccept (fun _ => true) w
def cutAccept (w : E → A → ℝ) (n : ℕ) := guardedAccept (fun j => decide (j ≤ n)) w

theorem raw_attempt_exact (q : Measure E) (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1) :
    singleAccepted (q.prod (countSeedLaw μ)) (uncutAccept w) Prod.fst =
        poissonAccepted q (expectedMark μ w) := by
  rw [uncutAccept,guardedSingleAccepted q μ w hw h01,poissonAccepted]
  simp only [ite_true, (uncut_sum _).tsum_eq]

theorem cut_attempt_exact (q : Measure E) (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1) (n : ℕ) :
    singleAccepted (q.prod (countSeedLaw μ)) (cutAccept w n) Prod.fst =
        poissonCutAccepted q (expectedMark μ w) n := by
  rw [cutAccept,guardedSingleAccepted q μ w hw h01,poissonCutAccepted]
  congr 1
  funext x
  congr 1
  simp only [decide_eq_true_eq]
  rw [tsum_eq_sum (s := Finset.range (n+1)) (fun j hj => ite_eq_right (by
    simp only [Finset.mem_range,not_lt] at hj; omega))]
  apply Finset.sum_congr rfl
  intro j hj
  exact ite_eq_left (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj)

theorem actual_poisson_attempt_sandwich (q : Measure E) (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1) (n : ℕ) :
    let seed := q.prod (countSeedLaw μ)
    let S := singleAccepted seed (uncutAccept w) Prod.fst
    let cutS := singleAccepted seed (cutAccept w n) Prod.fst
    ENNReal.ofReal (1-poissonLoss n) • S ≤ cutS ∧ cutS ≤ S := by
  dsimp only
  rw [raw_attempt_exact q μ w hw h01,cut_attempt_exact q μ w hw h01]
  exact poissonCutAccepted_sandwich q _ (measurable_real_toNNReal.comp
    hw.stronglyMeasurable.integral_prod_right'.measurable) (expectedMark_le_one μ w h01) n

/-- Even after imposing *any* mark cutoff, empty Poisson proposals require
no score and succeed surely. This fixes the outer rejection rate uniformly. -/
theorem actual_cut_mass_lower (q : Measure E) [IsProbabilityMeasure q]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (w : E → A → ℝ) (hw : Measurable (Function.uncurry w)) (h01 : ∀ x z, w x z ∈ Icc 0 1) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-2)) ≤
      (q.prod (countSeedLaw μ)) (acceptanceEvent (cutAccept w n)) := by
  rw [←singleAccepted_univ (q.prod (countSeedLaw μ)) _ (Prod.fst : E × CountSeed A → E) measurable_fst,
    cut_attempt_exact q μ w hw h01,poissonCutAccepted,withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  calc
    _ = ∫⁻ _ : E, ENNReal.ofReal (Real.exp (-2)) ∂q := by simp
    _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (cutWeight_positive n (expectedMark μ w x))

end SqrtDiffusion.Simulation.CCDR
