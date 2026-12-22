import DiffusionLower.Revision20261203.PreprocessingCommonTrainingCoupling

/-! Exact product coupling of all actual clean or individually noised
training samples. This feeds expected conditional risk only when the
complete datasets agree. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

def commonDatasetCoupling (μ₀ μ₁ : Fin N → Measure X) (p q : ℝ) :
    Measure ((Fin N → X) × (Fin N → X)) :=
  (Measure.pi (fun i => commonTrainingRowCoupling (μ₀ i) (μ₁ i) p q)).map
    (fun x => ((fun i => (x i).1), fun i => (x i).2))

theorem measurable_commonDatasetCouplingSplit :
    Measurable (fun x : Fin N → X × X => ((fun i => (x i).1),fun i => (x i).2)) := by
  apply Measurable.prodMk <;> apply Measurable.of_eval <;> intro i
  · exact measurable_fst.comp (measurable_pi_apply i)
  · exact measurable_snd.comp (measurable_pi_apply i)

theorem commonDatasetCoupling_probability (μ₀ μ₁ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (μ₁ i)] {p q : ℝ}
    (hp : 0≤p) (hpq : p≤q) (hq : q≤1) :
    IsProbabilityMeasure (commonDatasetCoupling μ₀ μ₁ p q) := by
  let _ (i : Fin N) := commonTrainingRowCoupling_probability (μ₀ i) (μ₁ i) hp hpq hq
  exact (Measure.isProbabilityMeasure_map_iff measurable_commonDatasetCouplingSplit.aemeasurable).2 inferInstance

theorem commonDatasetCoupling_fst (μ₀ μ₁ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (μ₁ i)] {p q : ℝ}
    (hp : 0≤p) (hpq : p≤q) (hq : q≤1) :
    (commonDatasetCoupling μ₀ μ₁ p q).map Prod.fst =
      Measure.pi (fun i => commonTrainingMixture (μ₀ i) (μ₁ i) p) := by
  let ν := fun i => commonTrainingRowCoupling (μ₀ i) (μ₁ i) p q
  let _ (i : Fin N) : IsProbabilityMeasure (ν i) :=
    commonTrainingRowCoupling_probability (μ₀ i) (μ₁ i) hp hpq hq
  let _ (i : Fin N) : IsProbabilityMeasure ((ν i).map Prod.fst) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  unfold commonDatasetCoupling
  rw [Measure.map_map measurable_fst measurable_commonDatasetCouplingSplit]
  change (Measure.pi ν).map (fun x i => (x i).1)=_
  rw [Measure.pi_map_pi (μ:=ν) (f:=fun _ => Prod.fst) (fun _ => measurable_fst.aemeasurable)]
  congr 1
  funext i
  exact commonTrainingRowCoupling_fst (μ₀ i) (μ₁ i) hpq hq

theorem commonDatasetCoupling_snd (μ₀ μ₁ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (μ₁ i)] {p q : ℝ}
    (hp : 0≤p) (hpq : p≤q) (hq : q≤1) :
    (commonDatasetCoupling μ₀ μ₁ p q).map Prod.snd =
      Measure.pi (fun i => commonTrainingMixture (μ₀ i) (μ₁ i) q) := by
  let ν := fun i => commonTrainingRowCoupling (μ₀ i) (μ₁ i) p q
  let _ (i : Fin N) : IsProbabilityMeasure (ν i) :=
    commonTrainingRowCoupling_probability (μ₀ i) (μ₁ i) hp hpq hq
  let _ (i : Fin N) : IsProbabilityMeasure ((ν i).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  unfold commonDatasetCoupling
  rw [Measure.map_map measurable_snd measurable_commonDatasetCouplingSplit]
  change (Measure.pi ν).map (fun x i => (x i).2)=_
  rw [Measure.pi_map_pi (μ:=ν) (f:=fun _ => Prod.snd) (fun _ => measurable_snd.aemeasurable)]
  congr 1
  funext i
  exact commonTrainingRowCoupling_snd (μ₀ i) (μ₁ i) hp hpq

theorem commonDatasetCoupling_mismatch [MeasurableEq X] (μ₀ μ₁ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (μ₁ i)] {p q : ℝ}
    (hp : 0≤p) (hpq : p≤q) (hq : q≤1) :
    commonDatasetCoupling μ₀ μ₁ p q {z | z.1≠z.2} ≤ (N:ℝ≥0∞)*ENNReal.ofReal (q-p) := by
  classical
  let ν := fun i => commonTrainingRowCoupling (μ₀ i) (μ₁ i) p q
  let _ (i : Fin N) : IsProbabilityMeasure (ν i) :=
    commonTrainingRowCoupling_probability (μ₀ i) (μ₁ i) hp hpq hq
  let F := fun x : Fin N → X × X => ((fun i => (x i).1),fun i => (x i).2)
  let E : Set ((Fin N → X) × (Fin N → X)) := {z | z.1≠z.2}
  let H (i : Fin N) : Set (X × X) := {z | z.1≠z.2}
  have hE : MeasurableSet E := by
    have e : E=⋃ i : Fin N, {z : (Fin N → X) × (Fin N → X) | z.1 i≠z.2 i} := by
      ext z
      simp [E,funext_iff]
    rw [e]
    exact MeasurableSet.iUnion (fun i => (measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)).compl)
  have he : F ⁻¹' E=⋃ i : Fin N, (Function.eval i) ⁻¹' H i := by
    ext z
    simp [F,E,H,funext_iff]
  change ((Measure.pi ν).map F) E≤_
  rw [Measure.map_apply measurable_commonDatasetCouplingSplit hE,he]
  refine (measure_iUnion_le _).trans ?_
  have hM (i : Fin N) : (Measure.pi ν) ((Function.eval i) ⁻¹' H i)≤ENNReal.ofReal (q-p) := by
    have hh := measurePreserving_eval ν i
    have hJ : MeasurableSet (H i) := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    rw [← Measure.map_apply hh.measurable hJ,hh.map_eq]
    exact commonTrainingRowCoupling_mismatch (μ₀ i) (μ₁ i) p q
  refine (ENNReal.tsum_le_tsum hM).trans_eq ?_
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem commonDatasetCoupling_matching [MeasurableEq X] (μ₀ μ₁ : Fin N → Measure X)
    [∀ i, IsProbabilityMeasure (μ₀ i)] [∀ i, IsProbabilityMeasure (μ₁ i)] {p q : ℝ}
    (hp : 0≤p) (hpq : p≤q) (hq : q≤1) (hSmall : (N:ℝ)*(q-p)≤1/2) :
    1/2≤(commonDatasetCoupling μ₀ μ₁ p q).real {z | z.1=z.2} := by
  let κ := commonDatasetCoupling μ₀ μ₁ p q
  let _ : IsProbabilityMeasure κ := commonDatasetCoupling_probability μ₀ μ₁ hp hpq hq
  let E : Set ((Fin N → X) × (Fin N → X)) := {z | z.1=z.2}
  have hE : MeasurableSet E := by
    have hEq : E=⋂ i : Fin N, {z : (Fin N → X) × (Fin N → X) | z.1 i=z.2 i} := by
      ext z
      simp [E,funext_iff]
    rw [hEq]
    exact MeasurableSet.iInter (fun i => measurableSet_eq_fun
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd))
  have hD := commonDatasetCoupling_mismatch μ₀ μ₁ hp hpq hq
  change κ Eᶜ≤(N:ℝ≥0∞)*ENNReal.ofReal (q-p) at hD
  have hR := ENNReal.toReal_mono (by finiteness : (N:ℝ≥0∞)*ENNReal.ofReal (q-p)≠∞) hD
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (sub_nonneg.2 hpq)] at hR
  change κ.real Eᶜ≤(N:ℝ)*(q-p) at hR
  rw [measureReal_compl hE,probReal_univ] at hR
  change _≤κ.real E
  linarith only [hR,hSmall]

end
end DiffusionLower.Revision20261203
