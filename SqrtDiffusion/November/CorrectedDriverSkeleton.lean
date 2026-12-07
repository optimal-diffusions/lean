import SqrtDiffusion.November.CorrectedDriverEulerDensity
import SqrtDiffusion.November.CorrectedDriverVariation

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι W : Type*} [Fintype ι] [MeasurableSpace W] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι

def skeletonDensity (q : E→ℝ) (g : ℕ→E→E) (s : ℝ) (k : ℕ) (x : Fin (k+1) → E) : ℝ≥0∞ :=
  ENNReal.ofReal (q (x 0)) * ∏ i : Fin k, ENNReal.ofReal (noiseDensity s (x i.succ-g i (x i.castSucc)))

theorem measurable_skeletonDensity (q : E→ℝ) (mq : Measurable q) (g : ℕ→E→E)
    (mg : ∀ j, Measurable (g j)) (s : ℝ) (k : ℕ) : Measurable (skeletonDensity q g s k) := by
  apply (mq.comp (measurable_pi_apply 0)).ennreal_ofReal.mul
  apply Finset.measurable_prod
  intro i _
  exact (noiseDensity_measurable _).ennreal_ofReal.comp
    ((measurable_pi_apply i.succ).sub ((mg i).comp (measurable_pi_apply i.castSucc)))

private def split (k : ℕ) : (Fin (k+1)→E) ≃ᵐ (Fin k→E) × E :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => E) (Fin.last k)).trans MeasurableEquiv.prodComm

omit [Fintype ι] in
private theorem split_apply (k : ℕ) (x : Fin (k+1)→E) :
    split k x=(fun i => x i.castSucc,x (Fin.last k)) := by
  change ((fun j => x ((Fin.last k).succAbove j)),x (Fin.last k))=_
  simp

private theorem split_volume (k : ℕ) :
    MeasurePreserving (split (ι:=ι) k) volume (volume.prod volume) :=
  (Measure.measurePreserving_swap (μ:=volume) (ν:=volume)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => E) (Fin.last k))

private theorem snoc_density (q : E→ℝ) (g : ℕ→E→E) (s : ℝ) (k : ℕ) (x : Fin (k+2)→E) :
    skeletonDensity q g s (k+1) x =
      skeletonDensity q g s k (fun i => x i.castSucc) *
      ENNReal.ofReal (noiseDensity s (x (Fin.last (k+1))-g k (x (Fin.last k).castSucc))) := by
  unfold skeletonDensity
  rw [Fin.prod_univ_castSucc,←mul_assoc]
  rfl

/-- Complete ordered node law from independent fresh standardized innovations.
The density is taken against the full finite product of Lebesgue measures. -/
theorem skeleton_density {N : ℕ} (P : Measure W) [IsProbabilityMeasure P]
    (q : E→ℝ) (mq : Measurable q) (g : ℕ→E→E) (mg : ∀ j, Measurable (g j))
    {s : ℝ} (hs : s≠0) (X Z : ℕ→W→E) (mx : ∀ j,Measurable (X j)) (mz : ∀ j,Measurable (Z j))
    (start : P.map (X 0)=volume.withDensity (fun x => ENNReal.ofReal (q x)))
    (step : ∀ j<N,∀ w,X (j+1) w=g j (X j w)+s • Z j w)
    (fresh : ∀ j<N,IndepFun (fun w (i : Fin (j+1)) => X i w) (Z j) P)
    (normal : ∀ j<N,P.map (Z j)=stdGaussian E) :
    ∀ k≤N,P.map (fun w (i : Fin (k+1)) => X i w)=volume.withDensity (skeletonDensity q g s k) := by
  let path := fun (k : ℕ) (w : W) (i : Fin (k+1)) => X i w
  have mp k : Measurable (path k) := measurable_pi_iff.mpr fun i => mx i
  intro k
  induction k with
  | zero =>
    intro _
    let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => E)
    apply MeasurableEquiv.map_measurableEquiv_injective e
    rw [Measure.map_map e.measurable (mp 0),map_withDensity_equiv _ _ _ (measurable_skeletonDensity q mq g mg s 0)]
    have vol : (volume : Measure (Fin 1→E)).map e=volume := (measurePreserving_piUnique (fun _ : Fin 1 => (volume : Measure E))).map_eq
    rw [vol]
    change P.map (X 0)=_
    rw [start]
    congr 1;funext y;simp [skeletonDensity];rfl
  | succ k ih =>
    intro hk
    have lt : k<N := hk
    let e := split (ι:=ι) (k+1)
    let mean := fun x : Fin (k+1)→E => g k (x (Fin.last k))
    let f := skeletonDensity q g s k
    have appendLaw := append_euler_density P (volume : Measure (Fin (k+1)→E)) (path k) (Z k) (mp k) (mz k)
      f (measurable_skeletonDensity q mq g mg s k) (ih lt.le) (fresh k lt) (normal k lt)
      mean ((mg k).comp (measurable_pi_apply _)) hs
    apply MeasurableEquiv.map_measurableEquiv_injective e
    rw [Measure.map_map e.measurable (mp (k+1)),map_withDensity_equiv _ _ _ (measurable_skeletonDensity q mq g mg s (k+1)),(split_volume (ι:=ι) (k+1)).map_eq]
    have lhs : (e ∘ path (k+1))=(fun w => (path k w,mean (path k w)+s • Z k w)) := by
      funext w;rw [Function.comp_apply,show e=split (ι:=ι) (k+1) by rfl,split_apply]
      exact Prod.ext rfl (step k lt w)
    change P.map (e ∘ path (k+1))=_
    rw [lhs,appendLaw]
    congr 1;funext p
    obtain ⟨x,rfl⟩ := e.surjective p
    rw [e.symm_apply_apply,show e=split (ι:=ι) (k+1) by rfl,split_apply]
    exact (snoc_density q g s k x).symm

end SqrtDiffusion.November.CorrectedDriver
