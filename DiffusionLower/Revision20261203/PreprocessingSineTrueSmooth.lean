import DiffusionLower.Revision20261203.PreprocessingSineSmoothScores

/-! Positive-time joint smoothness of the true physical score. The
Euclidean gradient is obtained by restricting the true log-ratio
derivative to physical position directions. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ContDiff Topology BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 500000

variable {r : ℕ}

theorem sine_true_log_ratio_joint_smooth {h : ℝ} (hh : 0<h) (sg : Orthant r → Bool)
    (w : Orthant r → ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Euc (r+1) =>
      log (nativeDensityRatio (stdGaussian (Euc (r+1))) (physicalSinePrior h sg w) p.1 p.2))
      (sinePosTime (Euc (r+1))) := by
  let D := sinePosTime (Euc (r+1))
  let e : ℝ × Euc (r+1) → SineChart r := fun p => (p.1,sineCoordinateCLM r p.2)
  let ez : SineChart r → ℝ × Euc r := fun p => (p.1,p.2.1)
  have he : ContDiffOn ℝ ∞ e D :=
    (contDiff_fst.prodMk ((sineCoordinateCLM r).contDiff.comp contDiff_snd)).contDiffOn
  have hz : ContDiffOn ℝ ∞ ez (sinePosTime (Euc r × ℝ)) :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
  let F : SineChart r → ℝ := fun p => sineBridgeScalarRatio h p.1 p.2.1 sg w p.2.2
  have H (U : Finset (Orthant r)) :
      ContDiffOn ℝ ∞ (fun p : SineChart r => ∑ j∈U,
        physicalBridgeOrthantWeight h p.1 j p.2.1*sineNativeValue (w j) (orthantSign (sg j)) p.1 p.2.2)
        (sinePosTime (Euc r × ℝ)) := by
    classical
    induction U using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffOn_const (c:=(0:ℝ)))
    | @insert j U hj ih =>
      simp only [Finset.sum_insert hj]
      let a : ℝ × Euc r → ℝ := fun p => physicalBridgeOrthantWeight h p.1 j p.2
      have ha : ContDiffOn ℝ ∞ a (sinePosTime (Euc r)) := sineBridgeWeight_joint_smooth h j
      have hC := ha.comp hz (fun _ hp => hp)
      exact (hC.mul (sineNativeValue_smooth (w j) (orthantSign (sg j)))).add ih
  have hF : ContDiffOn ℝ ∞ F (sinePosTime (Euc r × ℝ)) := by
    unfold F sineBridgeScalarRatio
    exact contDiffOn_const.add ((contDiffOn_const (c:=(1/2:ℝ))).mul (H Finset.univ))
  have hFL : ContDiffOn ℝ ∞ (fun p => log (F p)) (sinePosTime (Euc r × ℝ)) :=
    hF.log (fun p hp => ne_of_gt (lt_of_lt_of_le (by norm_num)
      (sineBridgeScalarRatio_lower hh hp _ _ _ _)))
  have h := hFL.comp he (fun _ hp => hp)
  apply h.congr
  intro p hp
  rw [sineBridgeScalarRatio_eq_actual hh hp]
  rfl

theorem sine_exactPhysicalScore_joint_smooth {h : ℝ} (hh : 0<h)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) :
    ContDiffOn ℝ ∞ (Function.uncurry (exactScore (physicalSinePrior h sg w))) (sinePosTime (Euc (r+1))) := by
  let V := Euc (r+1)
  let D := sinePosTime V
  let L : ℝ × V → ℝ := fun p => log (nativeDensityRatio (stdGaussian V) (physicalSinePrior h sg w) p.1 p.2)
  have hL : ContDiffOn ℝ ∞ L D := sine_true_log_ratio_joint_smooth hh sg w
  let i := ContinuousLinearMap.inr ℝ ℝ V
  let m : (ℝ × V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ V (ℝ × V) ℝ).flip i
  let dual : (V →L[ℝ] ℝ) →L[ℝ] V := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hF : ContDiffOn ℝ ∞ (fderiv ℝ L) D :=
    hL.fderiv_of_isOpen (sinePosTime_isOpen V) (by simp)
  have hGrad := dual.contDiff.comp_contDiffOn (m.contDiff.comp_contDiffOn hF)
  let b : ℝ × V → V := fun p => (-1/(1+p.1)) • p.2
  have hb : ContDiffOn ℝ ∞ b D := by
    have hC : ContDiffOn ℝ ∞ (fun p : ℝ × V => -1/(1+p.1)) D := by
      apply ContDiffOn.div contDiffOn_const (by fun_prop)
      intro p hp
      change 0<p.1 at hp
      positivity
    have hY : ContDiffOn ℝ ∞ (fun p : ℝ × V => p.2) D := contDiff_snd.contDiffOn
    exact hC.smul hY
  apply (hb.add hGrad).congr
  intro p hp
  let g := exactScore (physicalSinePrior h sg w) p.1 p.2
  let map := fun y : V => (p.1,y)
  have hD : HasFDerivAt L (fderiv ℝ L p) p :=
    ((hL.contDiffAt ((sinePosTime_isOpen V).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hmap : HasFDerivAt map i p.2 := (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hComp : HasFDerivAt (fun y => L (p.1,y)) ((fderiv ℝ L p).comp i) p.2 :=
    by
      have hDP : HasFDerivAt L (fderiv ℝ L p) (map p.2) := by
        simpa only [map,Prod.eta] using hD
      exact hDP.comp p.2 hmap
  have hExact := physical_sine_log_ratio_fderiv_is_score_difference hh hp sg w p.2
  have hEq : m (fderiv ℝ L p)=innerSL ℝ (g-b p) := by
    change (fderiv ℝ L p).comp i=_
    exact hComp.unique hExact
  have hFinal : dual (innerSL ℝ (g-b p))=g-b p :=
    (InnerProductSpace.toDual ℝ V).symm_apply_apply _
  change g=b p+dual (m (fderiv ℝ L p))
  rw [hEq,hFinal]
  abel

end
end DiffusionLower.Revision20261203
