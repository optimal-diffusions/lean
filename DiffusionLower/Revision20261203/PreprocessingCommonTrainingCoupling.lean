import DiffusionLower.Revision20261203.PreprocessingCommonData
import Mathlib.MeasureTheory.Constructions.Pi

/-! A common-component observation coupling. In the exponentially tiny
tolerance regime even the direct union bound is sufficient, avoiding a
second Pinsker argument and permitting sample-dependent noise levels. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 1700000

variable {X : Type*} [MeasurableSpace X]

def commonTrainingMixture (μ₀ μ₁ : Measure X) (p : ℝ) : Measure X :=
  ENNReal.ofReal (1-p) • μ₀+ENNReal.ofReal p • μ₁

def commonTrainingRowCoupling (μ₀ μ₁ : Measure X) (p q : ℝ) : Measure (X × X) :=
  (ENNReal.ofReal (1-q) • μ₀.map (fun x => (x,x))+
    ENNReal.ofReal p • μ₁.map (fun x => (x,x)))+ENNReal.ofReal (q-p) • μ₀.prod μ₁

theorem commonTrainingRowCoupling_fst (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {p q : ℝ}
    (hpq : p≤q) (hq : q≤1) :
    (commonTrainingRowCoupling μ₀ μ₁ p q).map Prod.fst=commonTrainingMixture μ₀ μ₁ p := by
  let diag : X → X × X := fun x => (x,x)
  have hd : Measurable diag := measurable_id.prodMk measurable_id
  have hDiag (μ : Measure X) : (μ.map diag).map Prod.fst=μ := by
    rw [Measure.map_map measurable_fst hd]
    change μ.map id=μ
    exact Measure.map_id
  unfold commonTrainingRowCoupling commonTrainingMixture
  change (((_ • μ₀.map diag + _ • μ₁.map diag) + _ • μ₀.prod μ₁).map Prod.fst)=_
  simp only [Measure.map_add _ _ measurable_fst,Measure.map_smul _ measurable_fst.aemeasurable,
    hDiag,Measure.map_fst_prod,measure_univ,one_smul]
  rw [add_right_comm,← add_smul,← ENNReal.ofReal_add (sub_nonneg.2 hq) (sub_nonneg.2 hpq)]
  congr 3
  ring

theorem commonTrainingRowCoupling_snd (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {p q : ℝ}
    (hp : 0≤p) (hpq : p≤q) :
    (commonTrainingRowCoupling μ₀ μ₁ p q).map Prod.snd=commonTrainingMixture μ₀ μ₁ q := by
  let diag : X → X × X := fun x => (x,x)
  have hd : Measurable diag := measurable_id.prodMk measurable_id
  have hDiag (μ : Measure X) : (μ.map diag).map Prod.snd=μ := by
    rw [Measure.map_map measurable_snd hd]
    change μ.map id=μ
    exact Measure.map_id
  unfold commonTrainingRowCoupling commonTrainingMixture
  change (((_ • μ₀.map diag + _ • μ₁.map diag) + _ • μ₀.prod μ₁).map Prod.snd)=_
  simp only [Measure.map_add _ _ measurable_snd,Measure.map_smul _ measurable_snd.aemeasurable,
    hDiag,Measure.map_snd_prod,measure_univ,one_smul]
  rw [add_assoc,← add_smul,← ENNReal.ofReal_add hp (sub_nonneg.2 hpq)]
  congr 3
  ring

theorem commonTrainingMixture_probability (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {p : ℝ}
    (hp : 0≤p) (hp' : p≤1) : IsProbabilityMeasure (commonTrainingMixture μ₀ μ₁ p) := by
  constructor
  rw [commonTrainingMixture,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,
    measure_univ,smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.2 hp') hp,sub_add_cancel,ENNReal.ofReal_one]

theorem commonTrainingRowCoupling_probability (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {p q : ℝ}
    (hp : 0≤p) (hpq : p≤q) (hq : q≤1) : IsProbabilityMeasure (commonTrainingRowCoupling μ₀ μ₁ p q) := by
  rw [← Measure.isProbabilityMeasure_map_iff (f:=Prod.fst) measurable_fst.aemeasurable,
    commonTrainingRowCoupling_fst μ₀ μ₁ hpq hq]
  exact commonTrainingMixture_probability μ₀ μ₁ hp (hpq.trans hq)

theorem commonTrainingRowCoupling_mismatch [MeasurableEq X] (μ₀ μ₁ : Measure X)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] (p q : ℝ) :
    commonTrainingRowCoupling μ₀ μ₁ p q {z | z.1≠z.2} ≤ ENNReal.ofReal (q-p) := by
  let E : Set (X × X) := {z | z.1≠z.2}
  have hE : MeasurableSet E := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hD (μ : Measure X) : (μ.map (fun x => (x,x))) E=0 := by
    have hg : Measurable (fun x : X => (x,x)) := measurable_id.prodMk measurable_id
    rw [Measure.map_apply hg hE]
    have hEq : (fun x : X => (x,x)) ⁻¹' E=∅ := by ext x; simp [E]
    rw [hEq,measure_empty]
  change commonTrainingRowCoupling μ₀ μ₁ p q E ≤ _
  rw [commonTrainingRowCoupling,Measure.add_apply,Measure.add_apply,
    Measure.smul_apply,Measure.smul_apply,Measure.smul_apply,hD,hD,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,mul_zero,add_zero,zero_add]
  exact (mul_le_mul' le_rfl (prob_le_one (μ:=μ₀.prod μ₁))).trans_eq (mul_one _)

end
end DiffusionLower.Revision20261203
