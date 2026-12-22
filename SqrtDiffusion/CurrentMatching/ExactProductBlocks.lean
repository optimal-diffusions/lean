import SqrtDiffusion.CurrentMatching.ExactProductLaw

/-! The physical repeated prior and its Gaussian-smoothed terminal law
split into independent blocks, with the same parameter in every block. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203

theorem measurable_cons {X : Type*} [MeasurableSpace X] (J : ℕ) :
    Measurable (fun p : X × (Fin J → X) => (Fin.cons p.1 p.2 : Fin (J+1) → X)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply j).comp measurable_snd

theorem cons_pi_law {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P] (J : ℕ) :
    (P.prod (Measure.pi (fun _ : Fin J => P))).map (fun p => Fin.cons p.1 p.2) =
      Measure.pi (fun _ : Fin (J+1) => P) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (J+1) => P) 0).symm.map_eq
  convert h using 1
  congr 1
  funext p
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem blocks_prior {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P] (J : ℕ) :
    (prior P J).map (blocks n J) = Measure.pi (fun _ : Fin J => P) := by
  induction J with
  | zero =>
    rw [Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → Euc n)]
    simp [prior,blocks]
  | succ J ih =>
    let e := physicalBlockSplit n (dim n J)
    let f : Euc n × Euc (dim n J) → (Fin (J+1) → Euc n) := fun p => Fin.cons p.1 (blocks n J p.2)
    have he : blocks n (J+1) ∘ e.symm = f := by
      funext p
      change Fin.cons (e (e.symm p)).1 (blocks n J (e (e.symm p)).2) = f p
      rw [e.apply_symm_apply]
    change ((P.prod (prior P J)).map e.symm).map (blocks n (J+1)) = _
    erw [Measure.map_map (measurable_blocks n (J+1)) e.symm.continuous.measurable,he]
    have hmap := Measure.map_prod_map P (prior P J) measurable_id (measurable_blocks n J)
    rw [Measure.map_id,ih] at hmap
    rw [show f = (fun p : Euc n × (Fin J → Euc n) => (Fin.cons p.1 p.2 : Fin (J+1) → Euc n)) ∘
      Prod.map id (blocks n J) from rfl,← Measure.map_map (measurable_cons J)
        (measurable_id.prodMap (measurable_blocks n J)),← hmap]
    exact cons_pi_law P J

theorem blocks_smoothed {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P]
    (J : ℕ) {t : ℝ} (ht : 0<t) :
    (smoothed (prior P J) t).map (blocks n J) = Measure.pi (fun _ : Fin J => smoothed P t) := by
  let := isProbabilityMeasure_smoothed P t
  induction J with
  | zero =>
    let := isProbabilityMeasure_smoothed (prior P 0) t
    rw [Measure.pi_of_empty _ (Fin.elim0 : Fin 0 → Euc n)]
    have hc : blocks n 0 = fun _ => (Fin.elim0 : Fin 0 → Euc n) := rfl
    rw [hc,Measure.map_const]
    rw [measure_univ,one_smul]
  | succ J ih =>
    let e := physicalBlockSplit n (dim n J)
    let f : Euc n × Euc (dim n J) → (Fin (J+1) → Euc n) := fun p => Fin.cons p.1 (blocks n J p.2)
    have hf : Measurable f := (measurable_cons J).comp
      (measurable_fst.prodMk ((measurable_blocks n J).comp measurable_snd))
    have he : blocks n (J+1) = f ∘ e := rfl
    erw [he,← Measure.map_map hf e.continuous.measurable]
    change ((smoothed ((P.prod (prior P J)).map e.symm) t).map e).map f = _
    rw [smoothed_join_split P (prior P J) ht]
    let := isProbabilityMeasure_smoothed (prior P J) t
    have hmap := Measure.map_prod_map (smoothed P t) (smoothed (prior P J) t) measurable_id (measurable_blocks n J)
    rw [Measure.map_id,ih] at hmap
    rw [show f = (fun p : Euc n × (Fin J → Euc n) => (Fin.cons p.1 p.2 : Fin (J+1) → Euc n)) ∘
      Prod.map id (blocks n J) from rfl,← Measure.map_map (measurable_cons J)
        (measurable_id.prodMap (measurable_blocks n J)),← hmap]
    exact cons_pi_law (smoothed P t) J

end SqrtDiffusion.CurrentMatching.ExactProduct
