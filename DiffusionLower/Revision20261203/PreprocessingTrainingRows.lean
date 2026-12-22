import DiffusionLower.Revision20261203.PreprocessingLinearScore
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A literal clean draw (and its Gaussian-smoothed variant) is simulated
by one original linear measurement, using independent uniform label and
threshold seeds. Clipping outside the legal cube never changes the
admissible experiment. -/

open MeasureTheory ProbabilityTheory Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {M d : ℕ}

def signedPairLabelSeed (M : ℕ) : Measure (Fin M) := (M:ℝ≥0∞)⁻¹ • Measure.count
def signedPairThresholdSeed : Measure ℝ := volume.restrict (Ico 0 1)

theorem signedPairLabelSeed_probability (hM : 0 < M) :
    IsProbabilityMeasure (signedPairLabelSeed M) := by
  constructor
  rw [signedPairLabelSeed,Measure.smul_apply,smul_eq_mul,Measure.count_univ]
  simp [ENNReal.inv_mul_cancel,show (M:ℝ≥0∞) ≠ 0 by exact_mod_cast hM.ne']

instance : IsProbabilityMeasure signedPairThresholdSeed := by
  constructor
  rw [signedPairThresholdSeed,Measure.restrict_apply_univ,Real.volume_Ico]
  simp

def signedTrainingRow (i : Fin M) : Euc M := EuclideanSpace.basisFun (Fin M) ℝ i

theorem signedTrainingRow_exact (u : Euc M) (i : Fin M) : ⟪signedTrainingRow i,u⟫=u i := by
  simp [signedTrainingRow,PiLp.inner_apply]

def signedTrainingProbability (B u : ℝ) : ℝ := max 0 (min 1 ((1+u/B)/2))

def signedTrainingLabel (B : ℝ) (u : Euc M) (p : Fin M × ℝ) : Fin M × Bool :=
  (p.1,decide (p.2 < signedTrainingProbability B (u p.1)))

theorem signedTrainingLabel_measurable (B : ℝ) (u : Euc M) :
    Measurable (signedTrainingLabel B u) := by
  have h : Measurable (fun i : Fin M => signedTrainingProbability B (u i)) :=
    measurable_of_countable _
  apply measurable_fst.prodMk
  have ht := measurableSet_lt measurable_snd (h.comp measurable_fst)
  have hM : Measurable (fun p : Fin M × ℝ =>
      if p.2 < signedTrainingProbability B (u p.1) then true else false) :=
    Measurable.ite ht measurable_const measurable_const
  convert hM using 1
  funext p
  by_cases hh : p.2 < signedTrainingProbability B (u p.1) <;> simp [hh]

def signedTrainingLaw (B : ℝ) (u : Euc M) : Measure (Fin M × Bool) :=
  ((signedPairLabelSeed M).prod signedPairThresholdSeed).map (signedTrainingLabel B u)

theorem signedTrainingLaw_probability (hM : 0 < M) (B : ℝ) (u : Euc M) :
    IsProbabilityMeasure (signedTrainingLaw B u) := by
  let _ := signedPairLabelSeed_probability hM
  exact (Measure.isProbabilityMeasure_map_iff (signedTrainingLabel_measurable B u).aemeasurable).2 inferInstance

private theorem unit_threshold_measure {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (s : Bool) :
    signedPairThresholdSeed {r | decide (r < q)=s} =
      ENNReal.ofReal (if s then q else 1-q) := by
  cases s
  · have h : {r : ℝ | decide (r < q)=false}=Ici q := by ext; simp [not_lt]
    rw [h,signedPairThresholdSeed,Measure.restrict_apply measurableSet_Ici]
    have he : Ici q ∩ Ico (0:ℝ) 1=Ico q 1 := by
      ext r
      simp only [mem_inter_iff,mem_Ici,mem_Ico]
      exact ⟨fun H => ⟨H.1,H.2.2⟩,fun H => ⟨H.1,h0.trans H.1,H.2⟩⟩
    rw [he,Real.volume_Ico]
    rfl
  · have h : {r : ℝ | decide (r < q)=true}=Iio q := by ext; simp
    rw [h,signedPairThresholdSeed,Measure.restrict_apply measurableSet_Iio]
    have he : Iio q ∩ Ico (0:ℝ) 1=Ico 0 q := by
      ext r
      simp only [mem_inter_iff,mem_Iio,mem_Ico]
      exact ⟨fun H => ⟨H.2.1,H.1⟩,fun H => ⟨H.2,H.1,H.2.trans_le h1⟩⟩
    rw [he,Real.volume_Ico,sub_zero]
    rfl

/-- The one-read training simulation has exactly the original signed
weights on the legal cube, not merely matching some moments. -/
theorem signedTrainingLaw_singleton (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (i : Fin M) (s : Bool) :
    (signedTrainingLaw B u).real {(i,s)} = signWeight M B (u i) s := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  let q := (1+u i/B)/2
  have hL : -1 ≤ u i/B := (le_div_iff₀ hB).2 (by linarith [(abs_le.1 (hu i)).1])
  have hR : u i/B ≤ 1 := (div_le_iff₀ hB).2 (by linarith [(abs_le.1 (hu i)).2])
  have h0 : 0 ≤ q := by unfold q; linarith
  have h1 : q ≤ 1 := by unfold q; linarith
  have hp : signedTrainingProbability B (u i)=q := by
    unfold signedTrainingProbability
    rw [min_eq_right h1,max_eq_right h0]
  have hPre : signedTrainingLabel B u ⁻¹' {(i,s)} =
      ({i}:Set (Fin M)) ×ˢ {r : ℝ | decide (r < q)=s} := by
    ext p
    simp only [signedTrainingLabel,mem_preimage,mem_singleton_iff,Prod.mk.injEq,
      mem_prod,mem_ofPred_eq]
    constructor <;> rintro ⟨h,h'⟩ <;> subst i <;> simp_all
  rw [measureReal_def,signedTrainingLaw,
    Measure.map_apply (signedTrainingLabel_measurable _ _) (measurableSet_singleton _),
    hPre,Measure.prod_prod,unit_threshold_measure h0 h1,signedPairLabelSeed,
    Measure.smul_apply,smul_eq_mul,Measure.count_singleton,mul_one,
    ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,ENNReal.toReal_ofReal]
  · cases s
    · unfold q signWeight
      simp
      field_simp
      ring
    · unfold q signWeight
      simp
      field_simp
  · cases s
    · exact sub_nonneg.2 h1
    · exact h0

def signedLabeledCenter (zPlus zMinus : Fin M → Euc d) (p : Fin M × Bool) : Euc d :=
  if p.2 then zPlus p.1 else zMinus p.1

theorem signedLabeledCenter_measurable (zPlus zMinus : Fin M → Euc d) :
    Measurable (signedLabeledCenter zPlus zMinus) := measurable_of_countable _

/-- Mapping the simulated sign to the physical center gives the literal
signed-pair prior. Thus both clean and Gaussian-smoothed input laws can
be generated one coordinate read per observation. -/
theorem signedTrainingLaw_physical (hM : 0 < M) {B : ℝ} (hB : 0 < B)
    (u : Euc M) (hu : ∀ i, |u i| ≤ B) (zPlus zMinus : Fin M → Euc d) :
    (signedTrainingLaw B u).map (signedLabeledCenter zPlus zMinus) =
      signedPairPrior zPlus zMinus B u.ofLp := by
  let μ := signedTrainingLaw B u
  let _ := signedTrainingLaw_probability hM B u
  let z := signedLabeledCenter zPlus zMinus
  have hz := signedLabeledCenter_measurable zPlus zMinus
  change μ.map z=_
  have hMass (p : Fin M × Bool) : μ {p} = ENNReal.ofReal (signWeight M B (u p.1) p.2) := by
    rw [← signedTrainingLaw_singleton hM hB u hu]
    exact (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  have hAtoms : ∑ p : Fin M × Bool, μ {p} • Measure.dirac p = μ := by
    simpa only [Measure.sum_fintype] using Measure.sum_smul_dirac μ
  ext E hE
  rw [Measure.map_apply hz hE,← hAtoms,Measure.finsetSum_apply,Fintype.sum_prod_type]
  unfold signedPairPrior
  rw [Measure.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Fintype.sum_bool,Measure.add_apply]
  simp only [Measure.smul_apply,smul_eq_mul,hMass]
  rw [Measure.dirac_apply' _ (hz hE),Measure.dirac_apply' _ (hz hE),
    Measure.dirac_apply' _ hE,Measure.dirac_apply' _ hE]
  rfl

end
end DiffusionLower.Revision20261203
