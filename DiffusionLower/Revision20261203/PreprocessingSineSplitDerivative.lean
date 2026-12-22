import DiffusionLower.Revision20261203.PreprocessingSineGaussianScore
import DiffusionLower.Revision20261203.PreprocessingLabeledRawRegularity
import DiffusionLower.Revision20261203.PreprocessingLabeledJointSmooth

/-! Identify the two differentiated blocks of the actual Euclidean log
density ratio. The scalar derivate is literally the last coordinate of
the original non-Gaussian correction. -/
open MeasureTheory ProbabilityTheory InnerProductSpace Real Set
open scoped ENNReal RealInnerProductSpace

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2600000
variable {r : ℕ}

def sineOneVector (b : ℝ) : Euc 1 := EuclideanSpace.single 0 b

theorem sineOneVector_coord (b : ℝ) : sineOneVector b 0=b := by
  simp [sineOneVector,EuclideanSpace.single]

theorem sineOneVector_eta (y : Euc 1) : sineOneVector (y 0)=y := by
  ext i
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  exact sineOneVector_coord _

theorem sineOneVector_norm (b : ℝ) : ‖sineOneVector b‖=|b| := by
  rw [sineOneVector,EuclideanSpace.single,PiLp.norm_single,Real.norm_eq_abs]

def sineLabelEmbed (r : ℕ) : Euc r →L[ℝ] Euc (r+1) :=
  (physicalBlockSplit r 1).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc r) (Euc 1))

def sineScalarEmbed (r : ℕ) : ℝ →L[ℝ] Euc (r+1) :=
  (physicalBlockSplit r 1).symm.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.inr ℝ (Euc r) (Euc 1)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ (sineOneVector 1))

theorem sineScalarEmbed_apply (u : ℝ) :
    sineScalarEmbed r u=physical_score_join (0:Euc r) (sineOneVector u) := by
  rw [physical_score_join_eq_symm]
  change (physicalBlockSplit r 1).symm (0,u • sineOneVector 1)=_
  congr 1
  congr 1
  rw [← sineOneVector_eta (u • sineOneVector 1)]
  simp [sineOneVector_coord]

theorem sineLabelEmbed_apply (z : Euc r) :
    sineLabelEmbed r z=physical_score_join z (0:Euc 1) := by
  rw [physical_score_join_eq_symm]
  rfl

theorem sineLabelEmbed_inner (z : Euc (r+1)) (x : Euc r) :
    inner ℝ z (sineLabelEmbed r x)=inner ℝ (physicalSineCoordinates z).1 x := by
  rw [← (physicalBlockSplitIsometry r 1).inner_map_map,WithLp.prod_inner_apply,
    sineLabelEmbed_apply]
  have hY : (physicalBlockSplit r 1) (physical_score_join x (0:Euc 1))=(x,0) :=
    physical_split_score_join _ _
  change inner ℝ ((physicalBlockSplit r 1) z).1
      ((physicalBlockSplit r 1) (physical_score_join x (0:Euc 1))).1+
    inner ℝ ((physicalBlockSplit r 1) z).2 ((physicalBlockSplit r 1)
      (physical_score_join x (0:Euc 1))).2=_
  rw [hY]
  simp [physicalSineCoordinates]

theorem sineScalarEmbed_unit_inner (z : Euc (r+1)) :
    inner ℝ z (sineScalarEmbed r 1)=(physicalSineCoordinates z).2 := by
  rw [← (physicalBlockSplitIsometry r 1).inner_map_map,WithLp.prod_inner_apply,
    sineScalarEmbed_apply]
  have hY : (physicalBlockSplit r 1) (physical_score_join (0:Euc r) (sineOneVector 1))=(0,sineOneVector 1) :=
    physical_split_score_join _ _
  change inner ℝ ((physicalBlockSplit r 1) z).1
      ((physicalBlockSplit r 1) (physical_score_join (0:Euc r) (sineOneVector 1))).1+
    inner ℝ ((physicalBlockSplit r 1) z).2 ((physicalBlockSplit r 1)
      (physical_score_join (0:Euc r) (sineOneVector 1))).2=_
  rw [hY]
  simp [physicalSineCoordinates,sineOneVector,real_inner_comm,EuclideanSpace.inner_single_left]

theorem physical_sine_split_derivatives {h t : ℝ} (hh : 0<h) (ht : 0<t)
    (sg : Orthant r → Bool) (w : Orthant r → ℝ) (y : Euc (r+1)) :
    let z := (physicalSineCoordinates y).1
    let x := (physicalSineCoordinates y).2
    let G := exactScore (physicalSinePrior h sg w) t y-(-1/(1+t)) • y
    (HasFDerivAt (fun p => log (sineBridgeScalarRatio h t p sg w x))
      (innerSL ℝ (physicalSineCoordinates G).1) z) ∧
    (HasDerivAt (fun q => log (sineBridgeScalarRatio h t z sg w q))
      (physicalSineCoordinates G).2 x) := by
  intro z x G
  let F := fun v : Euc (r+1) => log (nativeDensityRatio (stdGaussian (Euc (r+1)))
    (physicalSinePrior h sg w) t v)
  have hF : HasFDerivAt F (innerSL ℝ G) y :=
    physical_sine_log_ratio_fderiv_is_score_difference hh ht sg w y
  let Y : Euc r → Euc (r+1) := fun p => y+sineLabelEmbed r (p-z)
  have hY : HasFDerivAt Y (sineLabelEmbed r) z :=
    ((sineLabelEmbed r).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z)).const_add y
  have hY0 : Y z=y := by simp [Y]
  have hYcoord (p : Euc r) : physicalSineCoordinates (Y p)=(p,x) := by
    unfold Y
    rw [← one_smul ℝ (sineLabelEmbed r (p-z)),physicalSineCoordinates_add_smul,
      one_smul,one_mul,sineLabelEmbed_apply]
    have hs : (physicalBlockSplit r 1) (physical_score_join (p-z) (0:Euc 1))=(p-z,0) :=
      physical_split_score_join _ _
    change (z+(physicalBlockSplit r 1 (physical_score_join (p-z) (0:Euc 1))).1,
      x+((physicalBlockSplit r 1 (physical_score_join (p-z) (0:Euc 1))).2 0))=_
    rw [hs]
    simp [sub_eq_add_neg,add_comm,add_left_comm]
  have hFY : F ∘ Y=fun p => log (sineBridgeScalarRatio h t p sg w x) := by
    funext p
    simp only [F,Function.comp_apply]
    rw [sineBridgeScalarRatio_eq_actual hh ht,hYcoord]
  let X : ℝ → Euc (r+1) := fun q => y+sineScalarEmbed r (q-x)
  have hX : HasFDerivAt X (sineScalarEmbed r) x :=
    ((sineScalarEmbed r).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add y
  have hX0 : X x=y := by simp [X]
  have hXcoord (q : ℝ) : physicalSineCoordinates (X q)=(z,q) := by
    unfold X
    rw [← one_smul ℝ (sineScalarEmbed r (q-x)),physicalSineCoordinates_add_smul,
      one_smul,one_mul,sineScalarEmbed_apply]
    have hs : (physicalBlockSplit r 1) (physical_score_join (0:Euc r) (sineOneVector (q-x)))=
        (0,sineOneVector (q-x)) := physical_split_score_join _ _
    change (z+(physicalBlockSplit r 1 (physical_score_join (0:Euc r) (sineOneVector (q-x)))).1,
      x+((physicalBlockSplit r 1 (physical_score_join (0:Euc r) (sineOneVector (q-x)))).2 0))=_
    rw [hs]
    simp [sineOneVector_coord]
  have hFX : F ∘ X=fun q => log (sineBridgeScalarRatio h t z sg w q) := by
    funext q
    simp only [F,Function.comp_apply]
    rw [sineBridgeScalarRatio_eq_actual hh ht,hXcoord]
  constructor
  · have hc := (show HasFDerivAt F (innerSL ℝ G) (Y z) by rwa [hY0]).comp z hY
    rw [hFY] at hc
    convert hc using 1
    ext p
    exact (sineLabelEmbed_inner G p).symm
  · have hc := (show HasFDerivAt F (innerSL ℝ G) (X x) by rwa [hX0]).comp x hX
    rw [hFX] at hc
    have H := hc.hasDerivAt
    convert H using 1
    exact (sineScalarEmbed_unit_inner G).symm

end
end DiffusionLower.Revision20261203
