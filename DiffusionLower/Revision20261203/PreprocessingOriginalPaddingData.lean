import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingInput
import DiffusionLower.Revision20261203.PreprocessingSineGaussianBridge

/-! True padded iid datasets. Clean observations get deterministic
zero extra coordinates. Noised observations get independent standard
Gaussian extras, not reused simulator coordinates. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000

variable {m p N : ℕ} {esc : ℝ}

theorem originalPad_projection_eq_split (m p : ℕ) (x : Euc (m+p)) :
    Dense.projection (originalPadDim m p) x=(physicalBlockSplit m p x).1 := by
  ext i
  rw [Dense.projection_apply]
  rfl

theorem originalPad_split_eq (m p : ℕ) (x : Euc m) :
    physicalBlockSplit m p (Dense.padding (originalPadDim m p) x)=(x,0) := by
  let z := Dense.padding (originalPadDim m p) x
  have hF : (physicalBlockSplit m p z).1=x := by
    rw [← originalPad_projection_eq_split]
    exact Dense.projection_padding _ _
  have hN := physicalBlockSplit_norm_sq (r:=m) (m:=p) z
  rw [hF,show ‖z‖=‖x‖ from Dense.norm_padding _ _] at hN
  have hS : ‖(physicalBlockSplit m p z).2‖ = 0 := by
    have H : ‖(physicalBlockSplit m p z).2‖^2=0 := by linarith only [hN]
    by_contra ht
    exact (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm ht)) _).ne' H
  exact Prod.ext hF (norm_eq_zero.mp hS)

theorem originalPad_join_zero (m p : ℕ) (x : Euc m) :
    (physicalBlockSplit m p).symm (x,0)=Dense.padding (originalPadDim m p) x :=
  (LinearEquiv.symm_apply_eq _).2 (originalPad_split_eq m p x).symm

def originalPadExtraRow (kind : TrainingKind) (p : ℕ) : Measure (Euc p) :=
  match kind with
  | .clean => Measure.dirac 0
  | .endpoint => stdGaussian (Euc p)

instance originalPadExtraRow_probability (kind : TrainingKind) (p : ℕ) :
    IsProbabilityMeasure (originalPadExtraRow kind p) := by
  cases kind <;> unfold originalPadExtraRow <;> infer_instance

def originalPadExtraData (kind : TrainingKind) (p N : ℕ) : Measure (PairData p N) :=
  trainingLaw N (originalPadExtraRow kind p)

instance originalPadExtraData_probability (kind : TrainingKind) (p N : ℕ) :
    IsProbabilityMeasure (originalPadExtraData kind p N) := by unfold originalPadExtraData; infer_instance

theorem originalPad_noisy_row_law (P : Measure (Euc m)) [IsProbabilityMeasure P] :
    ((smoothed P 1).prod (stdGaussian (Euc p))).map (physicalBlockSplit m p).symm =
      smoothed (Dense.embeddedPrior (originalPadDim m p) 1 P) 1 := by
  let e := physicalBlockSplit m p
  let B := stdGaussian (Euc (m+p))
  let L := stdGaussian (Euc m)
  let R := stdGaussian (Euc p)
  let pad : Euc m → Euc (m+p) := Dense.padding (originalPadDim m p)
  have hpad : Measurable pad := (Dense.padding (originalPadDim m p)).continuous.measurable
  let addLow : Euc m × Euc m → Euc m := fun z => z.1+z.2
  have hLow : Measurable addLow := by unfold addLow; fun_prop
  have hLowLaw : smoothed P 1=(P.prod L).map addLow := by
    unfold smoothed
    simp only [sqrt_one,one_smul]
    rfl
  let f : Euc m × Euc (m+p) → Euc (m+p) := fun z => pad z.1+z.2
  have hf : Measurable f := (hpad.comp measurable_fst).add measurable_snd
  have hHighLaw : smoothed (Dense.embeddedPrior (originalPadDim m p) 1 P) 1=(P.prod B).map f := by
    unfold smoothed Dense.embeddedPrior
    simp only [sqrt_one,one_smul]
    rw [show (P.map pad).prod B=(P.prod B).map (Prod.map pad id) by
      simpa only [Measure.map_id] using Measure.map_prod_map P B hpad measurable_id,
      Measure.map_map (by fun_prop : Measurable (fun z : Euc (m+p) × Euc (m+p) => z.1+z.2))
        (hpad.prodMap measurable_id)]
    rfl
  let gs : Euc m × Euc (m+p) → Euc m × (Euc m × Euc p) := Prod.map id e
  have hgs : Measurable gs := measurable_id.prodMap e.continuous.measurable
  have hG : (P.prod B).map gs=P.prod (L.prod R) := by
    unfold gs
    rw [← Measure.map_prod_map _ _ measurable_id e.continuous.measurable,Measure.map_id]
    exact congrArg (fun μ => P.prod μ) (native_referenceGaussian_blocks_independent m p)
  let E : Euc m × (Euc m × Euc p) ≃ᵐ (Euc m × Euc m) × Euc p :=
    MeasurableEquiv.prodAssoc.symm
  have hA : (P.prod (L.prod R)).map E=(P.prod L).prod R :=
    (measurePreserving_prodAssoc P L R).symm.map_eq
  have hAdd : ((P.prod L).prod R).map (Prod.map addLow id)=((P.prod L).map addLow).prod R := by
    rw [← Measure.map_prod_map _ _ hLow measurable_id,Measure.map_id]
  change ((smoothed P 1).prod R).map e.symm=_
  rw [hLowLaw,hHighLaw,← hAdd,← hA,← hG,
    Measure.map_map (hLow.prodMap measurable_id) E.measurable,
    Measure.map_map e.symm.continuous.measurable ((hLow.prodMap measurable_id).comp E.measurable),
    Measure.map_map (e.symm.continuous.measurable.comp ((hLow.prodMap measurable_id).comp E.measurable)) hgs]
  congr 1
  funext z
  change e.symm (z.1+(e z.2).1,(e z.2).2)=pad z.1+z.2
  apply e.injective
  rw [e.apply_symm_apply,map_add]
  rw [show e (pad z.1)=(z.1,0) from originalPad_split_eq m p z.1]
  exact Prod.ext rfl (zero_add _).symm

theorem originalPad_training_row_law (P : Measure (Euc m)) [IsProbabilityMeasure P]
    (kind : TrainingKind) :
    ((diffusionObservation kind 1 P).prod (originalPadExtraRow kind p)).map (physicalBlockSplit m p).symm =
      diffusionObservation kind 1 (Dense.embeddedPrior (originalPadDim m p) 1 P) := by
  cases kind
  · change (P.prod (Measure.dirac 0)).map (physicalBlockSplit m p).symm=_
    have hg : Measurable (fun x : Euc m => (x,(0:Euc p))) := measurable_id.prodMk measurable_const
    rw [Measure.prod_dirac,Measure.map_map (physicalBlockSplit m p).symm.continuous.measurable hg]
    unfold diffusionObservation Dense.embeddedPrior
    congr 1
    funext x
    simpa only [Function.comp_apply,one_smul] using originalPad_join_zero m p x
  · exact originalPad_noisy_row_law P

def originalPadDataset (m p N : ℕ) (z : PairData m N × PairData p N) : PairData (m+p) N :=
  fun j => (physicalBlockSplit m p).symm (z.1 j,z.2 j)

theorem originalPadDataset_measurable (m p N : ℕ) : Measurable (originalPadDataset m p N) := by
  apply Measurable.of_eval
  intro j
  exact (physicalBlockSplit m p).symm.continuous.measurable.comp
    (((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))

theorem originalPad_training_data_law (P : Measure (Euc m)) [IsProbabilityMeasure P]
    (kind : TrainingKind) :
    ((trainingLaw N (diffusionObservation kind 1 P)).prod (originalPadExtraData kind p N)).map
      (originalPadDataset m p N)=
      trainingLaw N (diffusionObservation kind 1 (Dense.embeddedPrior (originalPadDim m p) 1 P)) := by
  let μ := diffusionObservation kind 1 P
  let ν := originalPadExtraRow kind p
  let e := MeasurableEquiv.arrowProdEquivProdArrow (Euc m) (Euc p) (Fin N)
  have h := (measurePreserving_arrowProdEquivProdArrow (Euc m) (Euc p) (Fin N)
    (fun _ => μ) (fun _ => ν)).symm.map_eq
  let f : (Fin N → Euc m × Euc p) → PairData (m+p) N := fun z => fun j => (physicalBlockSplit m p).symm (z j)
  have hf : Measurable f := Measurable.of_eval (fun j => (physicalBlockSplit m p).symm.continuous.measurable.comp
    (measurable_pi_apply j))
  have hfEq : originalPadDataset m p N=f ∘ e.symm := rfl
  have hpad : ((Measure.pi (fun _ : Fin N => μ.prod ν)).map f) =
      Measure.pi (fun _ : Fin N => diffusionObservation kind 1 (Dense.embeddedPrior (originalPadDim m p) 1 P)) := by
    have h1 := Measure.pi_map_pi (μ:=fun _ : Fin N => μ.prod ν) (f:=fun _ => (physicalBlockSplit m p).symm)
      (fun _ => (physicalBlockSplit m p).symm.continuous.measurable.aemeasurable)
    simp_rw [show (μ.prod ν).map (physicalBlockSplit m p).symm=diffusionObservation kind 1
      (Dense.embeddedPrior (originalPadDim m p) 1 P) from originalPad_training_row_law P kind] at h1
    exact h1
  change ((Measure.pi (fun _ : Fin N => μ)).prod (Measure.pi (fun _ : Fin N => ν))).map
    (originalPadDataset m p N)=_
  rw [hfEq,← Measure.map_map hf e.symm.measurable,h,hpad]
  rfl

end
end DiffusionLower.Revision20261203
