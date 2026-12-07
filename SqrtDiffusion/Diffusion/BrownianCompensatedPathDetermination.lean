import SqrtDiffusion.Diffusion.BrownianCompensatedPath
import SqrtDiffusion.Diffusion.ContinuousPathLawExt
import Mathlib.Data.Finset.Sort

/-! # Continuous compensated-path determination from fixed-grid increment laws

The remaining fixed-grid law identities are explicit premises. Initial-zero
support of the actual tilted compensated path is derived from the unchanged
original law and absolute continuity, rather than imposed on the path carrier.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian ProgressiveAverage
open scoped Topology

private theorem vectorPathLaw_eq_of_grid_increments {ι : Type*} [Fintype ι]
    {a b : ℝ} (hab : a ≤ b) (P R : Measure (VectorPath a b ι))
    [IsFiniteMeasure P] [IsFiniteMeasure R]
    (hP : ∀ᵐ w ∂P, w ⟨a, le_rfl, hab⟩ = 0)
    (hR : ∀ᵐ w ∂R, w ⟨a, le_rfl, hab⟩ = 0)
    (hinc : ∀ (n : ℕ) (obs : Fin (n+1) → Icc a b), Monotone obs →
      obs 0 = ⟨a, le_rfl, hab⟩ →
      P.map (fun w => fun j : Fin n => w (obs j.succ) - w (obs j.castSucc)) =
      R.map (fun w => fun j : Fin n => w (obs j.succ) - w (obs j.castSucc))) : P = R := by
  classical
  apply continuousPathLaw_ext
  intro I
  let e := I.orderIsoOfFin rfl
  let obs : Fin (I.card+1) → Icc a b := Fin.cons ⟨a, le_rfl, hab⟩ (fun j => (e j).val)
  have hmono : Monotone obs := by
    intro i j hij
    induction i using Fin.cases with
    | zero => exact (obs j).property.1
    | succ i =>
      induction j using Fin.cases with
      | zero => simp at hij
      | succ j => exact e.monotone (Fin.succ_le_succ_iff.mp hij)
  have hfirst : obs 0 = ⟨a, le_rfl, hab⟩ := rfl
  let inc := fun (w : VectorPath a b ι) (j : Fin I.card) => w (obs j.succ) - w (obs j.castSucc)
  let recon := fun (v : Fin I.card → EuclideanSpace ℝ ι) (i : I) => Fin.partialSum v (e.symm i).succ
  have hm : Measurable inc := by
    apply Measurable.of_eval
    intro j
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hr : Measurable recon := by
    have hp (j : Fin (I.card+1)) : Measurable (fun v : Fin I.card → EuclideanSpace ℝ ι => Fin.partialSum v j) := by
      induction j using Fin.inductionOn with
      | zero => simp
      | succ j ih =>
        simp only [Fin.partialSum_succ]
        exact ih.add (measurable_pi_apply j)
    exact Measurable.of_eval (fun i => hp (e.symm i).succ)
  have hrec (w : VectorPath a b ι) (hw : w ⟨a, le_rfl, hab⟩ = 0) :
      recon (inc w) = I.restrict (w : Icc a b → EuclideanSpace ℝ ι) := by
    have hp (j : Fin (I.card+1)) : Fin.partialSum (inc w) j = w (obs j) := by
      induction j using Fin.inductionOn with
      | zero => simpa [hfirst] using hw.symm
      | succ j ih => rw [Fin.partialSum_succ, ih]; dsimp only [inc]; abel
    funext i
    change Fin.partialSum (inc w) (e.symm i).succ = w i.val
    rw [hp]
    simp [obs]
  have he := congrArg (Measure.map recon) (hinc I.card obs hmono hfirst)
  rw [Measure.map_map hr hm, Measure.map_map hr hm] at he
  calc
    P.map (fun w : VectorPath a b ι => I.restrict (w : Icc a b → EuclideanSpace ℝ ι)) = P.map (recon ∘ inc) :=
      Measure.map_congr (hP.mono fun w hw => (hrec w hw).symm)
    _ = R.map (recon ∘ inc) := he
    _ = R.map (fun w : VectorPath a b ι => I.restrict (w : Icc a b → EuclideanSpace ℝ ι)) :=
      Measure.map_congr (hR.mono fun w hw => hrec w hw)

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K : ℝ}

/-- Full continuous-path law equality follows once the actual tilted law has the
original Brownian increment-vector law on every finite ordered grid starting at a.
The finite-law premise is explicit; repeated nodes and empty vectors are allowed. -/
theorem brownianCompensatedPath_law_of_grid_increments
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (Theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
    (hK : 0 ≤ K) (hbound : ∀ t ω, ‖Theta t ω‖ ≤ K) (lambda : ℝ)
    (hinc : ∀ (n : ℕ) (obs : Fin (n+1) → Icc a b), Monotone obs →
      obs 0 = ⟨a, le_rfl, hab⟩ →
      (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
        (fun ω => fun j : Fin n =>
          brownianCompensatedPath hab Theta hTheta hK hbound lambda ω (obs j.succ) -
          brownianCompensatedPath hab Theta hTheta hK hbound lambda ω (obs j.castSucc)) =
      (vectorPathLaw hab ι).map (fun w => fun j : Fin n => w (obs j.succ) - w (obs j.castSucc))) :
    (brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda).map
      (brownianCompensatedPath hab Theta hTheta hK hbound lambda) = vectorPathLaw hab ι := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Q := brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  let X := brownianCompensatedPath hab Theta hTheta hK hbound lambda
  have hX : Measurable X := measurable_brownianCompensatedPath hab Theta hTheta hK hbound lambda
  let _ := isProbabilityMeasure_brownianEndpointTiltedMeasure hab μ Theta hTheta hK hbound lambda
  have hQP : Q ≪ P := (brownianEndpointTiltedMeasure_equivalent hab μ Theta hTheta hK hbound lambda).1
  have hzero : ∀ᵐ ω ∂P, ω.2 ⟨a, le_rfl, hab⟩ = 0 :=
    Measure.quasiMeasurePreserving_snd.ae (vectorPathLaw_initial (ι:=ι) hab)
  have hXzero : ∀ᵐ w ∂Q.map X, w ⟨a, le_rfl, hab⟩ = 0 := by
    apply (ae_map_iff hX.aemeasurable ((isClosed_eq (continuous_eval_const _) continuous_const).measurableSet)).mpr
    filter_upwards [hQP.ae_le hzero] with ω hω
    change brownianCompensatedPath hab Theta hTheta hK hbound lambda ω _ = 0
    rw [brownianCompensatedPath_initial]
    exact hω
  apply vectorPathLaw_eq_of_grid_increments hab (Q.map X) (vectorPathLaw hab ι)
    hXzero (vectorPathLaw_initial hab)
  intro n obs hobs hfirst
  have hm : Measurable (fun w : VectorPath a b ι => fun j : Fin n =>
      w (obs j.succ) - w (obs j.castSucc)) :=
    Measurable.of_eval fun j => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  rw [Measure.map_map hm hX]
  exact hinc n obs hobs hfirst

end SqrtDiffusion.Diffusion
