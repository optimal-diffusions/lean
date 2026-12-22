import DiffusionLower.Revision20261203.PreprocessingGaussianIteration
import DiffusionLower.Revision20261203.PreprocessingResidualSmallBall
import DiffusionLower.Revision20261203.PreprocessingGaussianBox

/-! Exponentially small unconditional chance of reconstruction after
adaptive linear measurements; subsequent legal Gaussian conditioning is
accounted for explicitly. -/

open MeasureTheory ProbabilityTheory Real Set InnerProductSpace
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section

variable {S : Type*} [MeasurableSpace S] {m n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "Stage" => GaussianStage S m n

def smallReconstructionEvent (a : Stage → V) : Set (Stage × V) :=
  {p | ∑ i, |p.2 i-a p.1 i| ≤ (m:ℝ)/64}

theorem smallReconstructionEvent_measurable {a : Stage → V} (ha : Measurable a) :
    MeasurableSet (smallReconstructionEvent a) := by
  unfold smallReconstructionEvent
  apply measurableSet_le _ measurable_const
  apply Finset.measurable_sum
  intro i hi
  have hEval : Continuous (fun x : V => x i) := by fun_prop
  exact continuous_abs.measurable.comp ((hEval.measurable.comp measurable_snd).sub
    (hEval.measurable.comp (ha.comp measurable_fst)))

/-- The real adaptive transcript may be arbitrarily nonlinear in the
earlier answers. Its residual Gaussian has uniformly large rank. -/
theorem adaptive_linear_small_reconstruction (hm : 0 < m) (hCap : 4*n ≤ m)
    (A : AdaptiveLinearProgram S m) (ν : Measure S) [IsProbabilityMeasure ν]
    (a : Stage → V) (ha : Measurable a) :
    (A.stageObservedLaw ν n) (smallReconstructionEvent a) ≤ ENNReal.ofReal (exp (-(m:ℝ)/16)) := by
  rw [A.finite_adaptive_residual_law ν n]
  let f := fun p : Stage × V => (p.1,p.1.val.2.1+p.1.val.2.2 p.2)
  have hf : Measurable f := by
    have hSV : Measurable (fun p : Stage => p.val) := measurable_subtype_coe
    have hM : Measurable (fun p : Stage × V => p.1.val.2.1) :=
      measurable_fst.comp (measurable_snd.comp (hSV.comp measurable_fst))
    have hP : Measurable (fun p : Stage × V => p.1.val.2.2) :=
      measurable_snd.comp (measurable_snd.comp (hSV.comp measurable_fst))
    have hEval : Continuous (fun p : (V →L[ℝ] V) × V => p.1 p.2) := by fun_prop
    exact measurable_fst.prodMk (hM.add (hEval.measurable.comp (hP.prodMk measurable_snd)))
  have hE := smallReconstructionEvent_measurable ha
  change (((A.stageInnovationLaw ν n).prod (stdGaussian V)).map f) (smallReconstructionEvent a) ≤ _
  rw [Measure.map_apply hf hE,Measure.prod_apply (hE.preimage hf)]
  calc
    _ ≤ ∫⁻ _ : Stage, ENNReal.ofReal (exp (-(m:ℝ)/16)) ∂(A.stageInnovationLaw ν n) := by
      apply lintegral_mono
      intro s
      have hRankOld := s.2.2
      have hRank : 3*m ≤ 4*Module.finrank ℝ (LinearMap.range s.val.2.2.toLinearMap) := by omega
      exact actual_residual_small_ball hm s.val.2.2 s.2.1 hRank s.val.2.1 (a s)
    _ = _ := by simp

private theorem AdaptiveLinearProgram.measurable_stageObserved (A : AdaptiveLinearProgram S m) (i : ℕ) :
    Measurable (A.stageObserved i) := by
  let T := GaussianStage S m i
  let s := fun p : T × V => p.1.val.1
  have hSV : Measurable (fun p : T => p.val) := measurable_subtype_coe
  have hs : Measurable s := measurable_fst.comp (hSV.comp measurable_fst)
  have hInner : Continuous (fun p : V × V => ⟪p.1,p.2⟫) := by fun_prop
  have hRead : Measurable (fun p : T × V => ⟪A.row i (s p),p.2⟫) :=
    hInner.measurable.comp (((A.row_measurable i).comp hs).prodMk measurable_snd)
  exact ((A.measurable_stageStep i).comp (measurable_fst.prodMk hRead)).prodMk measurable_snd

theorem AdaptiveLinearProgram.original_latent_marginal (A : AdaptiveLinearProgram S m)
    (ν : Measure S) [IsProbabilityMeasure ν] (i : ℕ) :
    (A.stageObservedLaw ν i).map Prod.snd=stdGaussian V := by
  induction i with
  | zero =>
    let f : S × V → GaussianStage S m 0 × V := fun p => (initialGaussianStage p.1,p.2)
    have hf : Measurable f := (initialGaussianStage_measurable.comp measurable_fst).prodMk measurable_snd
    change (((ν.prod (stdGaussian V)).map f).map Prod.snd)=_
    rw [Measure.map_map measurable_snd hf]
    change (ν.prod (stdGaussian V)).map Prod.snd=_
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  | succ i ih =>
    change (((A.stageObservedLaw ν i).map (A.stageObserved i)).map Prod.snd)=_
    rw [Measure.map_map measurable_snd (A.measurable_stageObserved i)]
    exact ih

/-- Truncate the actual latent *after* proving the unconditional adaptive
bound. This preserves a uniform exponential estimate. -/
theorem adaptive_linear_small_reconstruction_conditioned (hm : 0 < m) (hCap : 4*n ≤ m)
    (A : AdaptiveLinearProgram S m) (ν : Measure S) [IsProbabilityMeasure ν]
    (a : Stage → V) (ha : Measurable a) {B : ℝ}
    (hBox : ENNReal.ofReal (exp (-(m:ℝ)/32)) ≤ (stdGaussian V) (gaussianCoordinateBox B)) :
    let μ := A.stageObservedLaw ν n
    let F := Prod.snd ⁻¹' gaussianCoordinateBox B
    ((μ F)⁻¹ • μ.restrict F) (smallReconstructionEvent a) ≤ ENNReal.ofReal (exp (-(m:ℝ)/32)) := by
  intro μ F
  have hF : ENNReal.ofReal (exp (-(m:ℝ)/32)) ≤ μ F := by
    change ENNReal.ofReal (exp (-(m:ℝ)/32)) ≤ μ (Prod.snd ⁻¹' gaussianCoordinateBox B)
    rw [← Measure.map_apply measurable_snd (gaussianCoordinateBox_measurable B),
      A.original_latent_marginal ν n]
    exact hBox
  exact box_conditioning_preserves_exponential_small_ball μ (smallReconstructionEvent_measurable ha)
    hF (adaptive_linear_small_reconstruction hm hCap A ν a ha)

end
end DiffusionLower.Revision20261203
