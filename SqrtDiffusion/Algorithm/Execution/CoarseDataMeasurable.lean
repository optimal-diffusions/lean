import SqrtDiffusion.Algorithm.Execution.FiniteListMeasurable
import SqrtDiffusion.Algorithm.Execution.CoarseLoopSemantics
import SqrtDiffusion.Algorithm.Execution.CoarseStoredDerivative
import SqrtDiffusion.Algorithm.Execution.CoarsePrefixMeasurable

/-! # Full stored-data spaces and pure fixed-parameter coarse arithmetic -/
noncomputable section
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open Predictor MeasureTheory
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

instance coarseStoredSpace (J : ℕ) : MeasurableSpace (CoarseStored J ι) :=
  MeasurableSpace.comap (Equiv.optionEquivSumPUnit.{0,u} (CoarseArray J ι)) inferInstance

def coarseStoredMeasurableEquiv (J : ℕ) : CoarseStored J ι ≃ᵐ (CoarseArray J ι ⊕ PUnit) where
  toEquiv := Equiv.optionEquivSumPUnit (CoarseArray J ι)
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    apply measurable_comap_iff.2
    change Measurable (fun p : CoarseArray J ι ⊕ PUnit => p)
    exact measurable_id

variable {α : Type v} [MeasurableSpace α]
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

omit [Fintype ι] in
theorem measurable_someCoarse {values : α → CoarseArray J ι} (hv : Measurable values) :
    Measurable (fun a => (some (values a) : CoarseStored J ι)) := by
  apply measurable_comap_iff.2
  exact measurable_inl.comp hv

theorem measurable_coarseIntegral (u : ℝ) {values : α → CoarseArray J ι}
    (hv : Measurable values) :
    Measurable (fun a => directCoarseNodalIntegral hJ s h (values a) u) := by
  have hm (i : Fin J) (t : ℝ) : Measurable (fun a => directCoarsePanelPrimitive hJ s h (values a) i t) := by
    unfold directCoarsePanelPrimitive integratedLobatto
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hv)).const_smul
        ((basedPolynomialPrimitive (directCoarseEndpoint J s h i.castSucc)
          (Lagrange.basis Finset.univ (lobattoNode J hJ (directCoarseEndpoint J s h i.castSucc)
            (directCoarseEndpoint J s h i.succ)) j)).eval t)
  unfold directCoarseNodalIntegral piecewisePrimitive
  exact Finset.measurable_sum Finset.univ fun i _ =>
    (hm i (panelClamp (directCoarseEndpoint J s h i.castSucc) (directCoarseEndpoint J s h i.succ) u)).sub
      (hm i (directCoarseEndpoint J s h i.castSucc))

theorem measurable_coarseStoredCorrection (u : ℝ) {previous : α → CoarseStored J ι}
    (hp : Measurable previous) :
    Measurable (fun a => match previous a with
      | none => (0 : E)
      | some values => directCoarseNodalIntegral hJ s h values u) := by
  have hm := (measurable_coarseIntegral hJ s h u measurable_id).sumElim
    (measurable_const : Measurable (fun _ : PUnit => (0 : E)))
  have he := hm.comp ((coarseStoredMeasurableEquiv J).measurable.comp hp)
  convert he using 1
  funext a
  dsimp only [Function.comp_def]
  cases previous a <;> rfl

theorem measurable_coarseStoredEval (u : ℝ) {z m : α → E} {previous : α → CoarseStored J ι}
    (hz : Measurable z) (hm : Measurable m) (hp : Measurable previous) :
    Measurable (fun a => coarseStoredEval hJ s h (z a) (m a) (previous a) u) :=
  (hz.add (hm.const_smul (Real.exp (u - s) - 1))).add
    (measurable_coarseStoredCorrection hJ s h u hp)

theorem measurable_coarseCoefficient {values : α → CoarseArray J ι}
    (hv : Measurable values) (i r : Fin J) :
    Measurable (fun a => coarseCoefficient hJ (values a) i r) := by
  have hm : Measurable (fun a => ∑ j : Fin (J - 1 + 1),
      (lobattoSampleWeight (J - 1) j * lobattoChebyshevValue (J - 1) (Fin.cast (by omega) r) j) •
        values a i (Fin.cast (by omega) j)) :=
    Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply (Fin.cast (by omega) j)).comp ((measurable_pi_apply i).comp hv)).const_smul
        (lobattoSampleWeight (J - 1) j * lobattoChebyshevValue (J - 1) (Fin.cast (by omega) r) j)
  exact hm.const_smul (2 / (J - 1 : ℕ) * lobattoModeWeight (J - 1) (Fin.cast (by omega) r))

theorem measurable_coarseAuxPoint (Cstar : ℝ) {z m : α → E} {values : α → CoarseArray J ι}
    (hz : Measurable z) (hm : Measurable m) (hv : Measurable values) (k : Posterior.HullIndex J) :
    Measurable (fun a => coarseAuxPoint hJ s h Cstar (z a) (m a) (values a) k) := by
  have he : Measurable (fun a => directEulerCurve s (z a) (m a) (s + 3 * h)) :=
    hz.add (hm.const_smul (Real.exp (s + 3 * h - s) - 1))
  exact he.add ((measurable_coarseCoefficient hJ hv k.1.1 k.1.2).const_smul
    (Posterior.hullAuxSign k.2 * (Cstar * h * (J : ℝ) ^ 2 * (26 / 25 : ℝ) ^ k.1.2.val)))

theorem measurable_coarsePanelDerivative (u : ℝ) {m : α → E} {values : α → CoarseArray J ι}
    (hm : Measurable m) (hv : Measurable values) (i : Fin J) :
    Measurable (fun a => coarseStoredPanelDerivative hJ s (h := h) (m a) (values a) i u) := by
  have hs : Measurable (fun a => lobattoInterpolate hJ (directCoarseEndpoint J s h i.castSucc)
      (directCoarseEndpoint J s h i.succ) (values a i) u) := by
    unfold lobattoInterpolate vectorInterpolate
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hv)).const_smul
        ((Lagrange.basis Finset.univ (lobattoNode J hJ (directCoarseEndpoint J s h i.castSucc)
          (directCoarseEndpoint J s h i.succ)) j).eval u)
  exact (hm.const_smul (Real.exp (u - s))).add hs

end SqrtDiffusion.Algorithm.Execution
