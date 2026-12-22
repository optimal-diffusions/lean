import DiffusionLower.CurrentManuscript.SharpRecognition
import DiffusionLower.SquareRoot.RevisedHidden

/-! Recognition with arbitrary random admissible codebook sizes and an
arbitrary independent point law. Conditional on the selected size the words
have their actual iid conditioned-Gaussian law; the size law is not assumed
uniform. Any distribution on positive natural sizes below a fixed finite cap
is represented by taking the index type to be that finite set of sizes.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace DiffusionLower.CurrentManuscript
open SquareRoot.Revised Cloud.Revised

abbrev SizedCloud (d : ℕ) {ι : Type*} (n : ι → ℕ) := Σ i : ι, Cloud d (n i)

def sizedCloudLaw {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    (σ : Measure ι) (d : ℕ) (n : ι → ℕ) : Measure (SizedCloud d n) :=
  ∑ i, σ {i} • (cloudLaw d (n i)).map (fun S => (⟨i, S⟩ : SizedCloud d n))

def sizedRecognition {ι : Type*} {d : ℕ} {n : ι → ℕ} (δ : ℝ) (h : SizedCloud d n) : Set (Euc d) :=
  recognition δ (fun j => (h.2 j : Euc d))

private def selectSizedCloud {ι : Type*} {d : ℕ} {n : ι → ℕ} (i : ι) (h : SizedCloud d n) : Cloud d (n i) := by
  classical
  exact if he : h.1 = i then he ▸ h.2 else zeroCloud d (n i)

private theorem measurable_selectSizedCloud {ι : Type*} {d : ℕ} {n : ι → ℕ} (i : ι) :
    Measurable (selectSizedCloud (d := d) (n := n) i) := by
  apply SquareRoot.measurable_sigma_elim
  intro j
  by_cases hj : j = i
  · subst j
    convert (measurable_id : Measurable (fun S : Cloud d (n i) => S)) using 1
    funext S
    simp [selectSizedCloud]
  · simpa only [selectSizedCloud, hj, dite_false] using
      (measurable_const : Measurable (fun _ : Cloud d (n j) => zeroCloud d (n i)))

theorem measurableSet_joint_sizedRecognition {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (d : ℕ) (n : ι → ℕ) (δ : ℝ) :
    MeasurableSet {p : SizedCloud d n × Euc d | p.2 ∈ sizedRecognition δ p.1} := by
  classical
  let E := fun i : ι => {p : SizedCloud d n × Euc d | p.1.1 = i ∧
    p.2 ∈ recognition δ (fun j => (selectSizedCloud (d := d) (n := n) i p.1 j : Euc d))}
  have hidx : Measurable (fun h : SizedCloud d n => h.1) :=
    SquareRoot.measurable_sigma_elim (fun _ => measurable_const)
  have hEi (i : ι) : MeasurableSet (E i) := by
    have hm : Measurable (fun p : SizedCloud d n × Euc d =>
        (selectSizedCloud (d := d) (n := n) i p.1, p.2)) :=
      ((measurable_selectSizedCloud (d := d) (n := n) i).comp measurable_fst).prodMk measurable_snd
    exact (measurableSet_eq_fun (hidx.comp measurable_fst) measurable_const).inter
      (hm (measurableSet_joint_word_recognition δ))
  have heq : {p : SizedCloud d n × Euc d | p.2 ∈ sizedRecognition δ p.1} = ⋃ i, E i := by
    ext p
    constructor
    · intro hp
      apply Set.mem_iUnion.mpr
      refine ⟨p.1.1, ?_⟩
      change p.1.1 = p.1.1 ∧ _
      refine ⟨rfl, ?_⟩
      simpa [selectSizedCloud, sizedRecognition] using hp
    · intro hp
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
      rcases p with ⟨⟨j, S⟩, x⟩
      change j = i ∧ _ at hi
      rcases hi with ⟨hi, hrec⟩
      subst i
      change x ∈ recognition δ (fun k => (S k : Euc d))
      simpa [selectSizedCloud] using hrec
  rw [heq]
  exact MeasurableSet.iUnion hEi

theorem isProbabilityMeasure_sizedCloudLaw {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (σ : Measure ι) [IsProbabilityMeasure σ]
    {d : ℕ} (hd : 1 ≤ d) (n : ι → ℕ) : IsProbabilityMeasure (sizedCloudLaw σ d n) := by
  have hp (i : ι) : IsProbabilityMeasure
      ((cloudLaw d (n i)).map (fun S => (⟨i, S⟩ : SizedCloud d n))) := by
    let := isProbabilityMeasure_cloudLaw (N := n i) hd
    have hm : Measurable (fun S : Cloud d (n i) => (⟨i, S⟩ : SizedCloud d n)) :=
      SquareRoot.measurable_sigma_mk i
    exact (Measure.isProbabilityMeasure_map_iff (μ := cloudLaw d (n i)) hm.aemeasurable).mpr inferInstance
  constructor
  simp only [sizedCloudLaw, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  simp

theorem random_size_fixed_point_recognition {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (σ : Measure ι) [IsProbabilityMeasure σ]
    {d : ℕ} (hd : 1 ≤ d) (n : ι → ℕ) (δ κ : ℝ)
    (hκ : κ < falseHitRate) (hn : ∀ i, (n i : ℝ) ≤ Real.exp (κ * d))
    (hdim : 2 * Real.log 2 / (falseHitRate - κ) ≤ (d : ℝ)) (x : Euc d) :
    sizedCloudLaw σ d n {h | x ∈ sizedRecognition δ h} ≤
      ENNReal.ofReal (Real.exp (-((falseHitRate - κ) / 2) * d)) := by
  have hE : MeasurableSet {h : SizedCloud d n | x ∈ sizedRecognition δ h} :=
    (measurable_id.prodMk (measurable_const : Measurable (fun _ : SizedCloud d n => x)))
      (measurableSet_joint_sizedRecognition d n δ)
  simp only [sizedCloudLaw, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (SquareRoot.measurable_sigma_mk _) hE]
  calc
    _ ≤ ∑ i, σ {i} * ENNReal.ofReal (Real.exp (-((falseHitRate - κ) / 2) * d)) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul' le_rfl
      let := isProbabilityMeasure_cloudLaw (N := n i) hd
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hh := fixed_output_recognition_sharp (show 0 < d by omega) (ι := Fin (n i))
        δ κ hκ (by simpa only [Fintype.card_fin] using hn i) hdim x
      exact ENNReal.ofReal_le_ofReal hh
    _ = _ := by rw [← Finset.sum_mul]; simp

/-- An arbitrary point law is independent of the randomly chosen size and
conditionally iid codebook. Its product probability obeys the same bound. -/
theorem independent_point_random_size_recognition {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (σ : Measure ι) [IsProbabilityMeasure σ]
    {d : ℕ} (hd : 1 ≤ d) (n : ι → ℕ) (δ κ : ℝ)
    (hκ : κ < falseHitRate) (hn : ∀ i, (n i : ℝ) ≤ Real.exp (κ * d))
    (hdim : 2 * Real.log 2 / (falseHitRate - κ) ≤ (d : ℝ))
    (P : Measure (Euc d)) [IsProbabilityMeasure P] :
    ((sizedCloudLaw σ d n).prod P) {p | p.2 ∈ sizedRecognition δ p.1} ≤
      ENNReal.ofReal (Real.exp (-((falseHitRate - κ) / 2) * d)) := by
  let := isProbabilityMeasure_sizedCloudLaw σ hd n
  rw [Measure.prod_apply_symm (measurableSet_joint_sizedRecognition d n δ)]
  calc
    _ ≤ ∫⁻ _x : Euc d, ENNReal.ofReal (Real.exp (-((falseHitRate - κ) / 2) * d)) ∂P :=
      lintegral_mono (fun x => random_size_fixed_point_recognition σ hd n δ κ hκ hn hdim x)
    _ = _ := by simp

/-- The finite type of all positive natural sizes obeying the source cap. -/
abbrev AdmissibleSize (d : ℕ) (κ : ℝ) :=
  {n : Fin (⌊Real.exp (κ * d)⌋₊ + 1) // 0 < (n : ℕ)}

noncomputable def admissibleSizeValue {d : ℕ} {κ : ℝ} (n : AdmissibleSize d κ) : ℕ := n.val.val

theorem admissibleSizeValue_cap {d : ℕ} {κ : ℝ} (n : AdmissibleSize d κ) :
    (admissibleSizeValue n : ℝ) ≤ Real.exp (κ * d) := by
  have hn : admissibleSizeValue n ≤ ⌊Real.exp (κ * d)⌋₊ := by
    have hh := n.val.isLt
    dsimp only [admissibleSizeValue]
    omega
  exact (Nat.cast_le.mpr hn).trans (Nat.floor_le (Real.exp_pos _).le)

noncomputable def admissibleSizeOfNat {d : ℕ} {κ : ℝ} (n : ℕ) (hn : 0 < n)
    (hcap : (n : ℝ) ≤ Real.exp (κ * d)) : AdmissibleSize d κ :=
  ⟨⟨n, by have hh := Nat.le_floor hcap; omega⟩, hn⟩

/-- Literal arbitrary law on every admissible positive size, with any
independent point distribution. No distribution or uniformity promise is
required of the size law beyond being a probability measure. -/
theorem independent_point_admissible_sizes {d : ℕ} (hd : 1 ≤ d) (δ κ : ℝ)
    (hκ : κ < falseHitRate) (hdim : 2 * Real.log 2 / (falseHitRate - κ) ≤ (d : ℝ))
    (σ : Measure (AdmissibleSize d κ)) [IsProbabilityMeasure σ]
    (P : Measure (Euc d)) [IsProbabilityMeasure P] :
    ((sizedCloudLaw σ d admissibleSizeValue).prod P)
      {p | p.2 ∈ sizedRecognition δ p.1} ≤
      ENNReal.ofReal (Real.exp (-((falseHitRate - κ) / 2) * d)) :=
  independent_point_random_size_recognition σ hd admissibleSizeValue δ κ hκ
    admissibleSizeValue_cap hdim P

end DiffusionLower.CurrentManuscript
