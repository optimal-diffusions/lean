import DiffusionLower.Revision20261203.PreprocessingAdaptiveGaussian

/-! Measurable adaptive finite linear query programs. A query may be chosen
using arbitrary earlier answers and extraneous randomness in its state. -/

open MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 800000

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def probePosteriorMean (P : V →L[ℝ] V) (a μ : V) (y : ℝ) : V :=
  μ+((y-⟪a,μ⟫)/‖P a‖) • probeUnit P a

@[simp] theorem probePosteriorMean_read (P : V →L[ℝ] V) (a μ : V) (u : ℝ) :
    probePosteriorMean P a μ (probeRead P a μ u)=μ+u • probeUnit P a := by
  by_cases h : P a=0
  · simp [probePosteriorMean,probeRead,probeUnit,h]
  · have hN : ‖P a‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hEq : (⟪a,μ⟫+‖P a‖*u-⟪a,μ⟫)/‖P a‖=u := by field_simp; ring
    unfold probePosteriorMean probeRead
    rw [hEq]

theorem probe_new_projection (P : V →L[ℝ] V) (hP : GaussianResidualProjection P) (a : V) :
    GaussianResidualProjection (gaussianRemoveDirection P (probeUnit P a)) ∧
      Module.finrank ℝ (LinearMap.range (gaussianRemoveDirection P (probeUnit P a)).toLinearMap)+1 ≥
        Module.finrank ℝ (LinearMap.range P.toLinearMap) := by
  by_cases h : P a=0
  · have hEq : gaussianRemoveDirection P (probeUnit P a)=P := by
      ext z i
      simp [gaussianRemoveDirection,probeUnit,h]
    rw [hEq]
    exact ⟨hP,Nat.le_succ _⟩
  · have hN : 0 < ‖P a‖ := norm_pos_iff.mpr h
    have hV : ‖probeUnit P a‖=1 := by
      rw [probeUnit,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),
        inv_mul_cancel₀ hN.ne']
    have hPV : P (probeUnit P a)=probeUnit P a := by unfold probeUnit; rw [map_smul,hP.idem]
    exact ⟨gaussian_new_projection P hP _ hV hPV,
      (gaussian_residual_projection_rank_drop P hP _ hV hPV).ge⟩

private theorem measurable_probeUnit {S : Type*} [MeasurableSpace S]
    {P : S → V →L[ℝ] V} {a : S → V} (hP : Measurable P) (ha : Measurable a) :
    Measurable (fun s => probeUnit (P s) (a s)) := by
  have hEval : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
  have hP' := hEval.measurable.comp (hP.prodMk ha)
  exact (hP'.norm.inv).smul hP'

private theorem measurable_removeDirection {S : Type*} [MeasurableSpace S]
    {P : S → V →L[ℝ] V} {v : S → V} (hP : Measurable P) (hv : Measurable v) :
    Measurable (fun s => gaussianRemoveDirection (P s) (v s)) := by
  have hB : Continuous (fun p : (StrongDual ℝ V) × V => p.1.smulRight p.2) := by
    change Continuous (fun p : (StrongDual ℝ V) × V =>
      ContinuousLinearMap.smulRightL ℝ V V p.1 p.2)
    exact ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp continuous_fst).clm_apply continuous_snd
  exact hP.sub (hB.measurable.comp (((innerSL ℝ).continuous.measurable.comp hv).prodMk hv))

variable {S : Type*} [MeasurableSpace S]

structure AdaptiveLinearProgram (S : Type*) [MeasurableSpace S] (d : ℕ) where
  row : ℕ → S → EuclideanSpace ℝ (Fin d)
  update : ℕ → S × ℝ → S
  row_measurable : ∀ i, Measurable (row i)
  update_measurable : ∀ i, Measurable (update i)

local notation "Save" => (S × V × (V →L[ℝ] V))

def AdaptiveLinearProgram.updateStats (A : AdaptiveLinearProgram S d) (i : ℕ)
    (p : Save × ℝ) : Save :=
  let s := p.1.1
  let μ := p.1.2.1
  let P := p.1.2.2
  (A.update i (s,p.2),probePosteriorMean P (A.row i s) μ p.2,
    gaussianRemoveDirection P (probeUnit P (A.row i s)))

private theorem AdaptiveLinearProgram.measurable_updateStats (A : AdaptiveLinearProgram S d) (i : ℕ) :
    Measurable (A.updateStats i) := by
  let P := fun p : Save × ℝ => p.1.2.2
  let μ := fun p : Save × ℝ => p.1.2.1
  let a := fun p : Save × ℝ => A.row i p.1.1
  have hP : Measurable P := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hμ : Measurable μ := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hA : Measurable a := (A.row_measurable i).comp (measurable_fst.comp measurable_fst)
  have hV := measurable_probeUnit hP hA
  have hEval : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
  have hInner : Continuous (fun p : V × V => ⟪p.1,p.2⟫) := by fun_prop
  have hPM : Measurable (fun p : Save × ℝ => probePosteriorMean (P p) (a p) (μ p) p.2) :=
    hμ.add (((measurable_snd.sub (hInner.measurable.comp (hA.prodMk hμ))).div
      ((hEval.measurable.comp (hP.prodMk hA)).norm)).smul hV)
  exact ((A.update_measurable i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (hPM.prodMk (measurable_removeDirection hP hV))

def AdaptiveLinearProgram.stepObserved (A : AdaptiveLinearProgram S d) (i : ℕ)
    (p : Save × V) : Save × V :=
  (A.updateStats i (p.1,⟪A.row i p.1.1,p.2⟫),p.2)

def AdaptiveLinearProgram.stepInnovation (A : AdaptiveLinearProgram S d) (i : ℕ)
    (p : Save × ℝ) : Save :=
  A.updateStats i (p.1,probeRead p.1.2.2 (A.row i p.1.1) p.1.2.1 p.2)

private theorem AdaptiveLinearProgram.measurable_read (A : AdaptiveLinearProgram S d) (i : ℕ) :
    Measurable (fun p : Save × ℝ => probeRead p.1.2.2 (A.row i p.1.1) p.1.2.1 p.2) := by
  let P := fun p : Save × ℝ => p.1.2.2
  let μ := fun p : Save × ℝ => p.1.2.1
  let a := fun p : Save × ℝ => A.row i p.1.1
  have hP : Measurable P := measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hμ : Measurable μ := measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hA : Measurable a := (A.row_measurable i).comp (measurable_fst.comp measurable_fst)
  have hEval : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
  have hInner : Continuous (fun p : V × V => ⟪p.1,p.2⟫) := by fun_prop
  exact (hInner.measurable.comp (hA.prodMk hμ)).add
    ((hEval.measurable.comp (hP.prodMk hA)).norm.mul measurable_snd)

theorem AdaptiveLinearProgram.measurable_stepInnovation (A : AdaptiveLinearProgram S d) (i : ℕ) :
    Measurable (A.stepInnovation i) :=
  (A.measurable_updateStats i).comp (measurable_fst.prodMk (A.measurable_read i))

def residualGaussianLaw (ν : Measure Save) : Measure (Save × V) :=
  (ν.prod (stdGaussian V)).map (fun p => (p.1,p.1.2.1+p.1.2.2 p.2))

theorem AdaptiveLinearProgram.step_preserves_residual_law (A : AdaptiveLinearProgram S d) (i : ℕ)
    (ν : Measure Save) [IsProbabilityMeasure ν]
    (hP : ∀ᵐ s : Save ∂ν, GaussianResidualProjection s.2.2) :
    (residualGaussianLaw ν).map (A.stepObserved i) =
      residualGaussianLaw ((ν.prod (gaussianReal 0 1)).map (A.stepInnovation i)) :=
  adaptive_gaussian_posterior_step ν (fun s => s.2.1) (fun s => A.row i s.1) (fun s => s.2.2)
    (measurable_fst.comp measurable_snd) ((A.row_measurable i).comp measurable_fst)
    (measurable_snd.comp measurable_snd) hP (A.updateStats i) (A.measurable_updateStats i)
    (fun s => s.2.1) (fun s => s.2.2)
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
    (fun _ _ => probePosteriorMean_read _ _ _ _) (fun _ _ => rfl) (A.measurable_read i)

def GaussianStage (S : Type*) (d n : ℕ) :=
  {s : S × (EuclideanSpace ℝ (Fin d)) ×
    (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) //
    GaussianResidualProjection s.2.2 ∧
      d ≤ Module.finrank ℝ (LinearMap.range s.2.2.toLinearMap) + n}

instance stageMeasurable (n : ℕ) : MeasurableSpace (GaussianStage S d n) :=
  inferInstanceAs (MeasurableSpace {s : Save // GaussianResidualProjection s.2.2 ∧
    d ≤ Module.finrank ℝ (LinearMap.range s.2.2.toLinearMap)+n})

def initialGaussianStage (s : S) : GaussianStage S d 0 :=
  ⟨(s,0,ContinuousLinearMap.id ℝ V),⟨⟨by simp,by simp⟩,by
    change d ≤ Module.finrank ℝ (LinearMap.range (LinearMap.id : V →ₗ[ℝ] V)) + 0
    rw [LinearMap.range_id,finrank_top,finrank_euclideanSpace_fin,Nat.add_zero]⟩⟩

def AdaptiveLinearProgram.stageStep (A : AdaptiveLinearProgram S d) (n : ℕ)
    (p : GaussianStage S d n × ℝ) : GaussianStage S d (n+1) :=
  ⟨A.updateStats n (p.1.1,p.2),by
    have h := probe_new_projection p.1.1.2.2 p.1.2.1 (A.row n p.1.1.1)
    refine ⟨h.1,?_⟩
    have hOld := p.1.2.2
    change d ≤ Module.finrank ℝ (LinearMap.range
      (gaussianRemoveDirection p.1.1.2.2 (probeUnit p.1.1.2.2 (A.row n p.1.1.1))).toLinearMap)+(n+1)
    omega⟩

private theorem stage_val_measurable (n : ℕ) :
    Measurable (fun s : GaussianStage S d n => s.val) := measurable_subtype_coe

theorem AdaptiveLinearProgram.measurable_stageStep (A : AdaptiveLinearProgram S d) (n : ℕ) :
    Measurable (A.stageStep n) :=
  ((A.measurable_updateStats n).comp
    (((stage_val_measurable n).comp measurable_fst).prodMk measurable_snd)).subtype_mk

def AdaptiveLinearProgram.stageInnovation (A : AdaptiveLinearProgram S d) (n : ℕ)
    (p : GaussianStage S d n × ℝ) : GaussianStage S d (n+1) :=
  A.stageStep n (p.1,probeRead p.1.val.2.2 (A.row n p.1.val.1) p.1.val.2.1 p.2)

def AdaptiveLinearProgram.stageObserved (A : AdaptiveLinearProgram S d) (n : ℕ)
    (p : GaussianStage S d n × V) : GaussianStage S d (n+1) × V :=
  (A.stageStep n (p.1,⟪A.row n p.1.val.1,p.2⟫),p.2)

private theorem AdaptiveLinearProgram.measurable_stageRead (A : AdaptiveLinearProgram S d) (n : ℕ) :
    Measurable (fun p : GaussianStage S d n × ℝ =>
      probeRead p.1.val.2.2 (A.row n p.1.val.1) p.1.val.2.1 p.2) :=
  (A.measurable_read n).comp (((stage_val_measurable n).comp measurable_fst).prodMk measurable_snd)

private theorem AdaptiveLinearProgram.measurable_stageInnovation (A : AdaptiveLinearProgram S d) (n : ℕ) :
    Measurable (A.stageInnovation n) :=
  (A.measurable_stageStep n).comp (measurable_fst.prodMk (A.measurable_stageRead n))

def stageResidualLaw {n : ℕ} (ν : Measure (GaussianStage S d n)) :
    Measure (GaussianStage S d n × V) :=
  (ν.prod (stdGaussian V)).map (fun p => (p.1,p.1.val.2.1+p.1.val.2.2 p.2))

private theorem AdaptiveLinearProgram.stage_residual_step (A : AdaptiveLinearProgram S d) (n : ℕ)
    (ν : Measure (GaussianStage S d n)) [IsProbabilityMeasure ν] :
    (stageResidualLaw ν).map (A.stageObserved n) =
      stageResidualLaw ((ν.prod (gaussianReal 0 1)).map (A.stageInnovation n)) := by
  let hM (i : ℕ) := (measurable_fst.comp measurable_snd).comp (stage_val_measurable (S:=S) (d:=d) i)
  let hP (i : ℕ) := (measurable_snd.comp measurable_snd).comp (stage_val_measurable (S:=S) (d:=d) i)
  exact adaptive_gaussian_posterior_step ν (fun s => s.val.2.1) (fun s => A.row n s.val.1)
    (fun s => s.val.2.2) (hM n)
    ((A.row_measurable n).comp (measurable_fst.comp (stage_val_measurable n)))
    (hP n) (Filter.Eventually.of_forall (fun s => s.2.1)) (A.stageStep n)
    (A.measurable_stageStep n) (fun s => s.val.2.1) (fun s => s.val.2.2) (hM (n+1)) (hP (n+1))
    (fun _ _ => probePosteriorMean_read _ _ _ _) (fun _ _ => rfl) (A.measurable_stageRead n)

theorem initialGaussianStage_measurable :
    Measurable (initialGaussianStage (S:=S) (d:=d)) :=
  (measurable_id.prodMk (measurable_const.prodMk measurable_const)).subtype_mk

private theorem stageResidualMap_measurable {n : ℕ} :
    Measurable (fun p : GaussianStage S d n × V => (p.1,p.1.val.2.1+p.1.val.2.2 p.2)) := by
  have hp := (stage_val_measurable (S:=S) (d:=d) n).comp (measurable_fst :
    Measurable (Prod.fst : GaussianStage S d n × V → GaussianStage S d n))
  have hM : Measurable (fun p : GaussianStage S d n × V => p.1.val.2.1) :=
    measurable_fst.comp (measurable_snd.comp hp)
  have hP : Measurable (fun p : GaussianStage S d n × V => p.1.val.2.2) :=
    measurable_snd.comp (measurable_snd.comp hp)
  have hEval : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
  exact measurable_fst.prodMk (hM.add (hEval.measurable.comp (hP.prodMk measurable_snd)))

def AdaptiveLinearProgram.stageInnovationLaw (A : AdaptiveLinearProgram S d) (ν : Measure S) :
    (n : ℕ) → Measure (GaussianStage S d n)
  | 0 => ν.map initialGaussianStage
  | n+1 => ((A.stageInnovationLaw ν n).prod (gaussianReal 0 1)).map (A.stageInnovation n)

instance (A : AdaptiveLinearProgram S d) (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    IsProbabilityMeasure (A.stageInnovationLaw ν n) := by
  induction n with
  | zero => exact (Measure.isProbabilityMeasure_map_iff initialGaussianStage_measurable.aemeasurable).2 inferInstance
  | succ n ih =>
    let _ := ih
    exact (Measure.isProbabilityMeasure_map_iff (A.measurable_stageInnovation n).aemeasurable).2 inferInstance

def AdaptiveLinearProgram.stageObservedLaw (A : AdaptiveLinearProgram S d) (ν : Measure S) :
    (n : ℕ) → Measure (GaussianStage S d n × V)
  | 0 => (ν.prod (stdGaussian V)).map (fun p => (initialGaussianStage p.1,p.2))
  | n+1 => (A.stageObservedLaw ν n).map (A.stageObserved n)

/-- Exact posterior after every finite adaptive linear program. The real
execution keeps the same latent Gaussian at every step. The separate
innovation proof samples fresh one-dimensional normals; its residual
rank is deterministically at least `d-n` on the whole stage type. -/
theorem AdaptiveLinearProgram.finite_adaptive_residual_law (A : AdaptiveLinearProgram S d)
    (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    A.stageObservedLaw ν n=stageResidualLaw (A.stageInnovationLaw ν n) := by
  induction n with
  | zero =>
    change (ν.prod (stdGaussian V)).map (fun p => (initialGaussianStage p.1,p.2)) =
      stageResidualLaw (ν.map initialGaussianStage)
    let G : S × V → GaussianStage S d 0 × V := fun p => (initialGaussianStage p.1,p.2)
    have hG : Measurable G :=
      (initialGaussianStage_measurable.comp measurable_fst).prodMk measurable_snd
    have hProd : (ν.map initialGaussianStage).prod (stdGaussian V) =
        (ν.prod (stdGaussian V)).map G := by
      have H := Measure.map_prod_map ν (stdGaussian V)
        (initialGaussianStage_measurable (S:=S) (d:=d))
        (measurable_id : Measurable (id : V → V))
      rw [Measure.map_id] at H
      exact H
    unfold stageResidualLaw
    rw [hProd,Measure.map_map stageResidualMap_measurable hG]
    congr 1
    funext p
    simp [G,initialGaussianStage]
  | succ n ih =>
    change (A.stageObservedLaw ν n).map (A.stageObserved n)=_
    rw [ih]
    exact A.stage_residual_step n (A.stageInnovationLaw ν n)

end
end DiffusionLower.Revision20261203
