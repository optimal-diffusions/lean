import SqrtDiffusion.Algorithm.Execution.CorrectorStored

/-! # Joint time and full stored-data measurability

The variable-time polynomial weights, clamps, finite panel selector and genuine
finite coproducts are used explicitly. Fixed-time measurability is not promoted
to a joint assertion.
-/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open Predictor MeasureTheory
universe u v w w'
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

omit [Fintype ι] in
theorem measurable_sumElim_parameter {A : Type v} {B : Type w} {C : Type w'}
    {D : Type*} {Y : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace D] [MeasurableSpace Y] {f : B × D → Y} {g : C × D → Y}
    (hf : Measurable f) (hg : Measurable g)
    {tag : A → B ⊕ C} {param : A → D} (htag : Measurable tag) (hparam : Measurable param) :
    Measurable (fun a => (tag a).elim (fun b => f (b, param a)) (fun c => g (c, param a))) := by
  have hm := (hf.sumElim hg).comp
    ((MeasurableEquiv.sumProdDistrib B C D).measurable.comp (htag.prodMk hparam))
  convert hm using 1
  funext a
  dsimp only [Function.comp_def]
  cases tag a <;> rfl

def fineStoredMeasurableEquiv (J : ℕ) : FineStored J ι ≃ᵐ ((Fin J → E) ⊕ PUnit) where
  toEquiv := Equiv.optionEquivSumPUnit (Fin J → E)
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.2
    change Measurable (fun p : (Fin J → E) ⊕ PUnit => p)
    exact measurable_id

variable {α : Type v} [MeasurableSpace α]
variable {J : ℕ} (hJ : 2 ≤ J)

theorem measurable_lobattoInterpolate_joint (a b : ℝ) {values : α → Fin J → E} {t : α → ℝ}
    (hv : Measurable values) (ht : Measurable t) :
    Measurable (fun p => lobattoInterpolate hJ a b (values p) (t p)) := by
  unfold lobattoInterpolate vectorInterpolate
  exact Finset.measurable_sum _ fun j _ =>
    (((Lagrange.basis Finset.univ (lobattoNode J hJ a b) j).continuous.measurable).comp ht).smul
      ((measurable_pi_apply j).comp hv)

theorem measurable_integratedLobatto_joint (a b : ℝ) {values : α → Fin J → E} {t : α → ℝ}
    (hv : Measurable values) (ht : Measurable t) :
    Measurable (fun p => integratedLobatto hJ a b (values p) (t p)) := by
  unfold integratedLobatto
  exact Finset.measurable_sum _ fun j _ =>
    (((basedPolynomialPrimitive a (Lagrange.basis Finset.univ (lobattoNode J hJ a b) j)).continuous.measurable).comp ht).smul
      ((measurable_pi_apply j).comp hv)

variable (s h : ℝ)

theorem measurable_coarseIntegral_joint {values : α → CoarseArray J ι} {t : α → ℝ}
    (hv : Measurable values) (ht : Measurable t) :
    Measurable (fun p => directCoarseNodalIntegral hJ s h (values p) (t p)) := by
  unfold directCoarseNodalIntegral piecewisePrimitive directCoarsePanelPrimitive
  apply Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_integratedLobatto_joint hJ _ _ ((measurable_pi_apply i).comp hv)
    (measurable_const.min (measurable_const.max ht))).sub
    (measurable_integratedLobatto_joint hJ _ _ ((measurable_pi_apply i).comp hv) measurable_const)

theorem measurable_fineStoredCorrection_joint {stored : α → FineStored J ι} {t : α → ℝ}
    (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => match stored p with
      | none => (0 : E)
      | some values => directFineNodalIntegral hJ s h values (t p)) := by
  have hm := measurable_sumElim_parameter
    (measurable_integratedLobatto_joint (ι := ι) hJ s (s + h) measurable_fst measurable_snd)
    (measurable_const : Measurable (fun _ : PUnit × ℝ => (0 : E)))
    ((fineStoredMeasurableEquiv J).measurable.comp hp) ht
  convert hm using 1
  funext p
  dsimp only [Function.comp_def]
  cases stored p <;> rfl

theorem measurable_coarseStoredCorrection_joint {stored : α → CoarseStored J ι} {t : α → ℝ}
    (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => match stored p with
      | none => (0 : E)
      | some values => directCoarseNodalIntegral hJ s h values (t p)) := by
  have hm := measurable_sumElim_parameter
    (measurable_coarseIntegral_joint (ι := ι) hJ s h measurable_fst measurable_snd)
    (measurable_const : Measurable (fun _ : PUnit × ℝ => (0 : E)))
    ((coarseStoredMeasurableEquiv J).measurable.comp hp) ht
  convert hm using 1
  funext p
  dsimp only [Function.comp_def]
  cases stored p <;> rfl

theorem measurable_fineStoredEval_joint {z m : α → E} {stored : α → FineStored J ι} {t : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => fineStoredEval hJ s h (z p) (m p) (stored p) (t p)) :=
  (hz.add (((ht.sub_const s).exp.sub_const 1).smul hm)).add
    (measurable_fineStoredCorrection_joint hJ s h hp ht)

theorem measurable_coarseStoredEval_joint {z m : α → E} {stored : α → CoarseStored J ι} {t : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => coarseStoredEval hJ s h (z p) (m p) (stored p) (t p)) :=
  (hz.add (((ht.sub_const s).exp.sub_const 1).smul hm)).add
    (measurable_coarseStoredCorrection_joint hJ s h hp ht)

theorem measurable_correctorStoredEval_joint {z m : α → E} {stored : α → CorrectorStored J ι} {t : α → ℝ}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => correctorStoredEval hJ s h (z p) (m p) (stored p) (t p)) :=
  measurable_sumElim_parameter
    (measurable_fineStoredEval_joint hJ s h (hz.comp measurable_snd) (hm.comp measurable_snd)
      measurable_fst (ht.comp measurable_snd))
    (measurable_coarseStoredEval_joint hJ s h (hz.comp measurable_snd) (hm.comp measurable_snd)
      measurable_fst (ht.comp measurable_snd)) hp measurable_id

theorem measurable_correctorPanelSum_joint {values : α → CoarseArray J ι} {t : α → ℝ}
    (hv : Measurable values) (ht : Measurable t) :
    Measurable (fun p => correctorPanelSum hJ s (h := h) (values p) (t p)) := by
  apply Finset.measurable_sum _ fun i _ => ?_
  exact (measurable_lobattoInterpolate_joint hJ _ _ ((measurable_pi_apply i).comp hv) ht).ite
    ((measurableSet_le measurable_const ht).inter (measurableSet_lt ht measurable_const)) measurable_const

theorem measurable_coarseSelectedCorrection_joint {values : α → CoarseArray J ι} {t : α → ℝ}
    (hv : Measurable values) (ht : Measurable t) :
    Measurable (fun p => coarseSelectedCorrection hJ s h (values p) (t p)) :=
  (measurable_lobattoInterpolate_joint hJ _ _ ((measurable_pi_apply ⟨J - 1, by omega⟩).comp hv) ht).ite
    (measurableSet_eq_fun ht measurable_const) (measurable_correctorPanelSum_joint hJ s h hv ht)

theorem measurable_fineStoredDerivative_joint {m : α → E} {stored : α → FineStored J ι} {t : α → ℝ}
    (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => fineStoredDerivative hJ s h (m p) (stored p) (t p)) := by
  apply (((ht.sub_const s).exp).smul hm).add
  have hc := measurable_sumElim_parameter
    (measurable_lobattoInterpolate_joint (ι := ι) hJ s (s + h) measurable_fst measurable_snd)
    (measurable_const : Measurable (fun _ : PUnit × ℝ => (0 : E)))
    ((fineStoredMeasurableEquiv J).measurable.comp hp) ht
  convert hc using 1
  funext p
  dsimp only [Function.comp_def]
  cases stored p <;> rfl

theorem measurable_coarseStoredDerivative_joint {m : α → E} {stored : α → CoarseStored J ι} {t : α → ℝ}
    (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => coarseStoredDerivative hJ s h (m p) (stored p) (t p)) := by
  apply (((ht.sub_const s).exp).smul hm).add
  have hc := measurable_sumElim_parameter
    (measurable_coarseSelectedCorrection_joint (ι := ι) hJ s h measurable_fst measurable_snd)
    (measurable_const : Measurable (fun _ : PUnit × ℝ => (0 : E)))
    ((coarseStoredMeasurableEquiv J).measurable.comp hp) ht
  convert hc using 1
  funext p
  dsimp only [Function.comp_def]
  cases stored p <;> rfl

theorem measurable_correctorStoredDerivative_joint {m : α → E} {stored : α → CorrectorStored J ι} {t : α → ℝ}
    (hm : Measurable m) (hp : Measurable stored) (ht : Measurable t) :
    Measurable (fun p => correctorStoredDerivative hJ s h (m p) (stored p) (t p)) :=
  measurable_sumElim_parameter
    (measurable_fineStoredDerivative_joint hJ s h (hm.comp measurable_snd)
      measurable_fst (ht.comp measurable_snd))
    (measurable_coarseStoredDerivative_joint hJ s h (hm.comp measurable_snd)
      measurable_fst (ht.comp measurable_snd)) hp measurable_id

end SqrtDiffusion.Algorithm.Execution
