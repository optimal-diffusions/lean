import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Finite Picard exclusion accounting, always on restrictions of the
original measure. The base iteration is included. -/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {Z D : Type*} [MeasurableSpace Z]

def picardRetained (S : Set Z) (U : Set D) (K : ℕ → Z → D → ℝ) (ℓ : ℝ) : ℕ → Set Z
  | 0 => S
  | n+1 => picardRetained S U K ℓ n ∩ {z | ∀ t ∈ U, K n z t ≤ ℓ-2}

set_option maxHeartbeats 1200000 in
theorem picardRetained_finite_exclusion
    (μ : Measure Z) (S : Set Z) (U : Set D) (K : ℕ → Z → D → ℝ) (ℓ : ℝ)
    (J : Finset D) (C : ℝ≥0∞) (n : ℕ)
    (hNet : ∀ k < n, ∀ z ∈ picardRetained S U K ℓ k, ∀ t ∈ U,
      ∃ u ∈ J, K k z t ≤ K k z u + 1)
    (hK : ∀ k < n, ∀ u ∈ J, Measurable (fun z => K k z u))
    (hTransport : ∀ k < n, ∀ u ∈ J,
      (∫⁻ z in picardRetained S U K ℓ k, ENNReal.ofReal (Real.exp (K k z u)) ∂μ) ≤ C) :
    μ (S \ picardRetained S U K ℓ n) ≤
      (n:ℝ≥0∞)*(J.card:ℝ≥0∞)*(C / ENNReal.ofReal (Real.exp (ℓ-3))) := by
  classical
  let V := picardRetained S U K ℓ
  let δ := ENNReal.ofReal (Real.exp (ℓ-3))
  have hδ : δ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hδtop : δ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hstep (k : ℕ) (hk : k < n) : μ (V k \ V (k+1)) ≤ (J.card:ℝ≥0∞)*(C/δ) := by
    let F := fun u => {z ∈ V k | δ ≤ ENNReal.ofReal (Real.exp (K k z u))}
    have hsubset : V k \ V (k+1) ⊆ ⋃ u ∈ J, F u := by
      intro z hz
      obtain ⟨h1,h2⟩ := hz
      change ¬(z ∈ V k ∩ {z | ∀ t ∈ U, K k z t ≤ ℓ-2}) at h2
      have hbad : ¬ (∀ t ∈ U, K k z t ≤ ℓ-2) := fun h => h2 ⟨h1,h⟩
      push Not at hbad
      obtain ⟨t,ht,hbad⟩ := hbad
      obtain ⟨u,hu,hb⟩ := hNet k hk z h1 t ht
      refine mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,h1,?_⟩⟩
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    have hmass (u : D) (hu : u ∈ J) : μ (F u) ≤ C/δ := by
      let f := fun z => ENNReal.ofReal (Real.exp (K k z u))
      have hf : Measurable f := (Real.continuous_exp.measurable.comp (hK k hk u hu)).ennreal_ofReal
      have hA : MeasurableSet {z | δ ≤ f z} := measurableSet_le measurable_const hf
      have he : (μ.restrict (V k)) {z | δ ≤ f z} = μ (F u) := by
        rw [Measure.restrict_apply hA,inter_comm]
        rfl
      rw [← he]
      exact (meas_ge_le_lintegral_div hf.aemeasurable hδ hδtop).trans
        (ENNReal.div_le_div_right (hTransport k hk u hu) δ)
    calc
      _ ≤ μ (⋃ u ∈ J,F u) := measure_mono hsubset
      _ ≤ ∑ u ∈ J,μ (F u) := measure_biUnion_finset_le J F
      _ ≤ ∑ u ∈ J,C/δ := Finset.sum_le_sum hmass
      _ = _ := by simp
  have hi (k : ℕ) (hk : k ≤ n) : μ (S \ V k) ≤ (k:ℝ≥0∞)*((J.card:ℝ≥0∞)*(C/δ)) := by
    induction k with
    | zero => simp [V,picardRetained]
    | succ k ih =>
      have hmono : S \ V (k+1) ⊆ (S \ V k) ∪ (V k \ V (k+1)) := by
        intro z hz
        by_cases hz' : z ∈ V k
        · exact Or.inr ⟨hz',hz.2⟩
        · exact Or.inl ⟨hz.1,hz'⟩
      calc
        _ ≤ μ ((S \ V k) ∪ (V k \ V (k+1))) := measure_mono hmono
        _ ≤ μ (S \ V k) + μ (V k \ V (k+1)) := measure_union_le _ _
        _ ≤ (k:ℝ≥0∞)*((J.card:ℝ≥0∞)*(C/δ))+(J.card:ℝ≥0∞)*(C/δ) :=
          add_le_add (ih (Nat.le_of_succ_le hk)) (hstep k hk)
        _ = _ := by rw [Nat.cast_succ,add_mul,one_mul]
  simpa only [mul_assoc] using hi n le_rfl

end SqrtDiffusion.Predictor.NovemberCausal
