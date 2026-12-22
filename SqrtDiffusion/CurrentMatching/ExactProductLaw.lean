import DiffusionLower.Revision20261203.PreprocessingLabeledSourceScores
import SqrtDiffusion.Channel.GaussianDensity
import Mathlib.MeasureTheory.Constructions.Pi

/-! Independent physical Gaussian smoothing commutes with the actual
Euclidean block join. The prior and terminal laws remain literal products. -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal BigOperators
namespace SqrtDiffusion.CurrentMatching.ExactProduct
open DiffusionLower DiffusionLower.Revision20261203
variable {r m : ℕ}

theorem smoothed_join_split (A : Measure (Euc r)) (B : Measure (Euc m))
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] {t : ℝ} (ht : 0<t) :
    (smoothed ((A.prod B).map (physicalBlockSplit r m).symm) t).map (physicalBlockSplit r m) =
      (smoothed A t).prod (smoothed B t) := by
  let e := (physicalBlockSplit r m).toHomeomorph.toMeasurableEquiv
  let f := fun z : Euc (r+m) => ENNReal.ofReal (smoothedDensity ((A.prod B).map e.symm) t z)
  have hf : Measurable f := ((Dense.PhysicalChannel.measurable_smoothedDensity
    ((A.prod B).map e.symm)).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hV : (volume : Measure (Euc (r+m))).map e = volume := (physicalBlockSplit_volume r m).map_eq
  change (smoothed ((A.prod B).map e.symm) t).map e = _
  rw [Dense.PhysicalChannel.smoothed_eq_withDensity _ ht]
  change (volume.withDensity f).map e = _
  rw [SqrtDiffusion.Channel.map_withDensity_equiv _ e f hf,hV,
    Dense.PhysicalChannel.smoothed_eq_withDensity A ht,Dense.PhysicalChannel.smoothed_eq_withDensity B ht]
  have hA : Measurable (fun x : Euc r => ENNReal.ofReal (smoothedDensity A t x)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity A).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hB : Measurable (fun x : Euc m => ENNReal.ofReal (smoothedDensity B t x)) :=
    ((Dense.PhysicalChannel.measurable_smoothedDensity B).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [prod_withDensity hA hB]
  congr 1
  funext p
  dsimp [f]
  change ENNReal.ofReal (smoothedDensity ((A.prod B).map (physicalBlockSplit r m).symm) t
    ((physicalBlockSplit r m).symm p)) = _
  rw [physical_split_smoothed_refProd_density A B ht]
  change ENNReal.ofReal (smoothedDensity A t (e (e.symm p)).1 * smoothedDensity B t (e (e.symm p)).2) = _
  rw [e.apply_symm_apply,ENNReal.ofReal_mul (Dense.PhysicalChannel.smoothedDensity_pos A ht p.1).le]

def dim (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | J+1 => n+dim n J

theorem dim_eq (n J : ℕ) : dim n J = J*n := by
  induction J with
  | zero => simp [dim]
  | succ J ih => simp [dim,ih,Nat.succ_mul,Nat.add_comm]

def prior {n : ℕ} (P : Measure (Euc n)) : (J : ℕ) → Measure (Euc (dim n J))
  | 0 => Measure.dirac 0
  | J+1 => (P.prod (prior P J)).map (physicalBlockSplit n (dim n J)).symm

instance prior_probability {n : ℕ} (P : Measure (Euc n)) [IsProbabilityMeasure P] (J : ℕ) :
    IsProbabilityMeasure (prior P J) := by
  induction J with
  | zero => unfold prior; infer_instance
  | succ J ih =>
    let := ih
    exact (Measure.isProbabilityMeasure_map_iff
      (physicalBlockSplit n (dim n J)).symm.continuous.measurable.aemeasurable).2 inferInstance

def blocks (n : ℕ) : (J : ℕ) → Euc (dim n J) → (Fin J → Euc n)
  | 0, _ => Fin.elim0
  | J+1, x => Fin.cons (physicalBlockSplit n (dim n J) x).1
      (blocks n J (physicalBlockSplit n (dim n J) x).2)

theorem measurable_blocks (n J : ℕ) : Measurable (blocks n J) := by
  induction J with
  | zero => exact Measurable.of_eval fun i => Fin.elim0 i
  | succ J ih =>
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst.comp (physicalBlockSplit n (dim n J)).continuous.measurable
    · exact ((measurable_pi_apply j).comp ih).comp
        (measurable_snd.comp (physicalBlockSplit n (dim n J)).continuous.measurable)

end SqrtDiffusion.CurrentMatching.ExactProduct
