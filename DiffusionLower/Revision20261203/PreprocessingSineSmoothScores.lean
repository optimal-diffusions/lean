import DiffusionLower.Revision20261203.PreprocessingSineSmoothBridge
import Mathlib.Analysis.InnerProductSpace.Dual

/-! For every positive variance the programmed one-read field is
literally a finite sum of smooth gated corrections. The true
physical score is jointly smooth by the exact log density ratio. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ContDiff Topology BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 230000

variable {r k : ℕ}

private theorem sine_contDiffOn_prod {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Finset I) (f : I → X → ℝ) (D : Set X) (H : ∀ j, ContDiffOn ℝ ∞ (f j) D) :
    ContDiffOn ℝ ∞ (fun p => ∏ j∈U, f j p) D := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (contDiffOn_const (c:=(1:ℝ)))
  | @insert j U hj ih =>
    simp only [Finset.prod_insert hj]
    exact (H j).mul ih

private theorem sine_contDiffOn_sum {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : Finset I) (f : I → X → ℝ) (D : Set X) (H : ∀ j, ContDiffOn ℝ ∞ (f j) D) :
    ContDiffOn ℝ ∞ (fun p => ∑ j∈U, f j p) D := by
  classical
  induction U using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
  | @insert j U hj ih =>
    simp only [Finset.sum_insert hj]
    exact (H j).add ih

abbrev SineChart (r : ℕ) := ℝ × (Euc r × ℝ)

private theorem sine_pos_denom (p : SineChart r) (hp : p∈sinePosTime (Euc r × ℝ)) :
    (1+p.1 : ℝ)≠0 := by
  change 0<p.1 at hp
  positivity

private theorem sine_smooth_fraction :
    ContDiffOn ℝ ∞ (fun p : SineChart r => p.1/(1+p.1)) (sinePosTime (Euc r × ℝ)) := by
  exact (contDiff_fst.contDiffOn).div (by fun_prop) sine_pos_denom

private theorem sine_smooth_sqrt_fraction :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sqrt (p.1/(1+p.1))) (sinePosTime (Euc r × ℝ)) := by
  apply sine_smooth_fraction.sqrt
  intro p hp
  change 0<p.1 at hp
  positivity

private theorem sine_smooth_phase (w : ℝ) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => w*p.2.2/(1+p.1)) (sinePosTime (Euc r × ℝ)) := by
  exact (show ContDiffOn ℝ ∞ (fun p : SineChart r => w*p.2.2) _ by fun_prop).div
    (by fun_prop) sine_pos_denom

private theorem sine_smooth_damp (w : ℝ) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => exp (-(p.1/(1+p.1))*w^2/2)) (sinePosTime (Euc r × ℝ)) := by
  apply ContDiffOn.exp
  exact ((sine_smooth_fraction (r:=r)).neg.mul contDiffOn_const).div_const 2

theorem sineNativeValue_smooth (w sig : ℝ) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sineNativeValue w sig p.1 p.2.2) (sinePosTime (Euc r × ℝ)) := by
  unfold sineNativeValue
  exact ((contDiffOn_const (c:=sig)).mul (sine_smooth_damp w)).mul
    ((sine_smooth_phase w).sin)

theorem sineNativeSlope_smooth (w sig : ℝ) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sineNativeSlope w sig p.1 p.2.2) (sinePosTime (Euc r × ℝ)) := by
  unfold sineNativeSlope
  have hc : ContDiffOn ℝ ∞ (fun p : SineChart r => w/(1+p.1)) _ :=
    contDiffOn_const.div (by fun_prop) sine_pos_denom
  exact (((contDiffOn_const (c:=sig)).mul hc).mul (sine_smooth_damp w)).mul
    ((sine_smooth_phase w).cos)

private theorem sine_smooth_weight (h : ℝ) (j : Orthant r) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => physicalBridgeOrthantWeight h p.1 j p.2.1)
      (sinePosTime (Euc r × ℝ)) := by
  let e : SineChart r → ℝ × Euc r := fun p => (p.1,p.2.1)
  have he : ContDiffOn ℝ ∞ e (sinePosTime (Euc r × ℝ)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
  let w : ℝ × Euc r → ℝ := fun p => physicalBridgeOrthantWeight h p.1 j p.2
  have hw : ContDiffOn ℝ ∞ w (sinePosTime (Euc r)) := sineBridgeWeight_joint_smooth h j
  change ContDiffOn ℝ ∞ (w ∘ e) _
  exact hw.comp he (fun _ hp => hp)

private theorem sine_smooth_wire_gate (h : ℝ) (hh : 0<h) (j : Orthant r) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sineWireGate h p.1 j p.2.1)
      (sinePosTime (Euc r × ℝ)) := by
  unfold sineWireGate orthantMask
  apply sine_contDiffOn_prod
  intro i
  apply Dense.contDiff_cutoff.comp_contDiffOn
  apply ContDiffOn.div (by fun_prop) (by fun_prop)
  intro p hp
  change 0<p.1 at hp
  positivity

private theorem sine_smooth_time_gate (T : ℝ) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sineTimeGate T p.1)
      (sinePosTime (Euc r × ℝ)) := by
  unfold sineTimeGate
  exact Dense.contDiff_cutoff.comp_contDiffOn (by fun_prop)

private theorem sine_smooth_frequency_gate (lo hi w : ℝ) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sineFrequencyGate lo hi (sqrt (p.1/(1+p.1))*w))
      (sinePosTime (Euc r × ℝ)) := by
  unfold sineFrequencyGate
  have hs := (sine_smooth_sqrt_fraction (r:=r)).mul (contDiffOn_const (c:=w))
  exact (Dense.contDiff_cutoff.comp_contDiffOn (hs.div_const lo)).mul
    (Dense.contDiff_cutoff.comp_contDiffOn
      (contDiffOn_const.sub (((contDiffOn_const (c:=(2:ℝ))).mul hs).div_const hi)))

theorem sineNativeCorrection_smooth {h : ℝ} (hh : 0<h) (T lo hi : ℝ)
    (j : Orthant r) (sg : Bool) (w : ℝ) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sineNativeCorrection h T lo hi p.1 p.2.1 p.2.2 j sg w)
      (sinePosTime (Euc r × ℝ)) := by
  unfold sineNativeCorrection
  have ha := sine_smooth_weight h j
  have hv := sineNativeValue_smooth (r:=r) w (orthantSign sg)
  have hd := (contDiffOn_const (c:=(2:ℝ))).add (ha.mul hv)
  have hD (p : SineChart r) (hp : p∈sinePosTime (Euc r × ℝ)) :
      2+physicalBridgeOrthantWeight h p.1 j p.2.1*sineNativeValue w (orthantSign sg) p.1 p.2.2≠0 := by
    change 0<p.1 at hp
    let a := physicalBridgeOrthantWeight h p.1 j p.2.1
    have a0 : 0≤a := sineBridgeWeight_nonneg h p.1 j p.2.1
    have a1 : a≤1 := (Finset.single_le_sum
      (fun i (_ : i∈(Finset.univ : Finset (Orthant r))) => sineBridgeWeight_nonneg h p.1 i p.2.1)
      (Finset.mem_univ j)).trans (physicalBridgeOrthantWeights_sum_le hh hp p.2.1)
    have hv0 := (abs_le.1 (sineNativeValue_abs_le_one hp w p.2.2 sg)).1
    have H := mul_le_mul_of_nonneg_left hv0 a0
    change 2+a*sineNativeValue w (orthantSign sg) p.1 p.2.2≠0
    linarith only [H,a1]
  have H := (ha.mul (sineNativeSlope_smooth (r:=r) w (orthantSign sg))).div hd hD
  exact (((sine_smooth_time_gate T).mul (sine_smooth_wire_gate h hh j)).mul
    (sine_smooth_frequency_gate lo hi w)).mul H

theorem sineNativePayloadApprox_joint_smooth {h : ℝ} (hh : 0<h) (T lo hi M B : ℝ)
    (X : SineBooks r k) :
    ContDiffOn ℝ ∞ (fun p : SineChart r => sineNativePayloadApprox h T lo hi M B X p.1 p.2.1 p.2.2)
      (sinePosTime (Euc r × ℝ)) := by
  let f := fun j : Orthant r => fun p : SineChart r =>
    sineNativeCorrection h T lo hi p.1 p.2.1 p.2.2 j (X j).1 (M*B^((X j).2:ℕ))
  have H := sine_contDiffOn_sum Finset.univ f (sinePosTime (Euc r × ℝ))
    (fun j => sineNativeCorrection_smooth hh T lo hi j (X j).1 (M*B^((X j).2:ℕ)))
  apply H.congr
  intro p hp
  exact sineNativePayloadApprox_eq_full_sum hh X hp p.2.1 p.2.2

def sineCoordinateCLM (r : ℕ) : Euc (r+1) →L[ℝ] (Euc r × ℝ) :=
  (ContinuousLinearMap.fst ℝ (Euc r) (Euc 1)).comp (physicalBlockSplit r 1).toContinuousLinearMap |>.prod
    ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 1)).comp
      ((ContinuousLinearMap.snd ℝ (Euc r) (Euc 1)).comp (physicalBlockSplit r 1).toContinuousLinearMap))

theorem sinePhysicalField_joint_smooth {h : ℝ} (hh : 0<h) (T lo hi M B : ℝ) (X : SineBooks r k) :
    ContDiffOn ℝ ∞ (Function.uncurry (sinePhysicalField h T lo hi M B X)) (sinePosTime (Euc (r+1))) := by
  let D := sinePosTime (Euc (r+1))
  let e : (ℝ × Euc (r+1)) → SineChart r := fun p => (p.1,sineCoordinateCLM r p.2)
  have he : ContDiffOn ℝ ∞ e D :=
    (contDiff_fst.prodMk ((sineCoordinateCLM r).contDiff.comp contDiff_snd)).contDiffOn
  have hf := (sineNativePayloadApprox_joint_smooth hh T lo hi M B X).comp he (fun _ hp => hp)
  have hR : ContDiffOn ℝ ∞ (fun p : ℝ × Euc (r+1) => (-1/(1+p.1)) • p.2) D := by
    have hC : ContDiffOn ℝ ∞ (fun p : ℝ × Euc (r+1) => -1/(1+p.1)) D := by
      apply ContDiffOn.div contDiffOn_const (by fun_prop)
      intro p hp
      change 0<p.1 at hp
      positivity
    have hY : ContDiffOn ℝ ∞ (fun p : ℝ × Euc (r+1) => p.2) D := contDiff_snd.contDiffOn
    exact hC.smul hY
  exact hR.add ((sineScalarEmbed r).contDiff.comp_contDiffOn hf)

end
end DiffusionLower.Revision20261203
