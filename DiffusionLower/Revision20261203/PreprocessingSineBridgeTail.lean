import DiffusionLower.Revision20261203.PreprocessingSineBridgeCrossing

/-! Quantitative actual posterior wrong-orthant and partially-gated
mass at all positive variances; these are the losses in the nonlinear
normalized score quotient. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2100000

variable {r : ℕ}

theorem native_gaussian_coordinate_abs_tail (i : Fin r) {a : ℝ} (ha : 0≤a) :
    (stdGaussian (Euc r)).real {g | a≤|g i|} ≤ 2*exp (-(a^2)/2) := by
  let G := stdGaussian (Euc r)
  let H := gaussianReal 0 1
  let g : Euc r → ℝ := fun z => z i
  let E : Set ℝ := {x | a≤|x|}
  have hE : E=Iic (-a) ∪ Ici a := by
    ext x
    constructor
    · intro hx
      change a≤|x| at hx
      by_cases h : 0≤x
      · exact Or.inr (abs_of_nonneg h ▸ hx)
      · apply Or.inl
        rw [abs_of_neg (lt_of_not_ge h)] at hx
        change x≤ -a
        linarith only [hx]
    · intro hx
      rcases hx with hx | hx
      · change x≤ -a at hx
        change a≤|x|
        exact (show a≤ -x by linarith only [hx]).trans (neg_le_abs _)
      · exact (show a≤x from hx).trans (le_abs_self _)
  have hH : MeasurableSet E := hE ▸ (measurableSet_Iic.union measurableSet_Ici)
  have hg : Measurable g := by unfold g; fun_prop
  change G.real (g ⁻¹' E)≤_
  rw [measureReal_def,← Measure.map_apply hg hH,Ambiguity.stdGaussian_map_coordinate]
  change H.real E≤_
  rw [hE]
  have hL := compact_gaussian_unit_left_tail (mean:=0) ha
  have hR := compact_gaussian_unit_right_tail (mean:=0) ha
  exact (measureReal_union_le _ _).trans ((add_le_add (by simpa only [zero_sub] using hL)
    (by simpa only [zero_add] using hR)).trans_eq (by ring))

theorem native_gaussian_any_coordinate_abs_tail {a : ℝ} (ha : 0≤a) :
    (stdGaussian (Euc r)).real {g | ∃ i : Fin r, a≤|g i|}≤
      2*(r:ℝ)*exp (-(a^2)/2) := by
  let G := stdGaussian (Euc r)
  let E (i : Fin r) := {g : Euc r | a≤|g i|}
  have hE : {g : Euc r | ∃ i : Fin r, a≤|g i|}=⋃ i, E i := by ext g; simp [E]
  rw [hE]
  calc
    _ ≤ ∑ i, G.real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin r, 2*exp (-(a^2)/2) :=
      Finset.sum_le_sum (fun i _ => native_gaussian_coordinate_abs_tail i ha)
    _ = _ := by simp; ring

theorem actual_sine_wrong_bridge_mass {h t : ℝ} (hh : 0<h) (ht : 0<t) (z : Euc r) :
    (∑ j ∈ Finset.univ.erase (trueOrthant z), physicalBridgeOrthantWeight h t j z)≤
      2*(r:ℝ)*exp (-h^2/(2*t)) := by
  classical
  let s := t/(1+t)
  let σ := sqrt s
  let a := 1/(1+t)
  let G := stdGaussian (Euc r)
  let y := fun g : Euc r => a • z+σ • g
  let E := {g : Euc r | ∃ i : Fin r, h/σ≤|g i|}
  let U := Finset.univ.erase (trueOrthant z)
  have hs : 0<s := by unfold s; positivity
  have hσ : 0<σ := sqrt_pos.2 hs
  have ha : 0≤a := by unfold a; positivity
  have hEta : s≤t := (div_le_self ht.le (by linarith only [ht]))
  have hE : MeasurableSet E := by
    have he : E=⋃ i : Fin r, {g : Euc r | h/σ≤|g i|} := by ext g; simp [E]
    rw [he]
    exact MeasurableSet.iUnion (fun _ => measurableSet_le measurable_const (by fun_prop))
  have hI (j : Orthant r) : Integrable (fun g => orthantMask h j (y g)) G :=
    (integrable_const (1:ℝ)).mono' ((orthantMask_measurable h j).comp (by unfold y; fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun g => by
        rw [Real.norm_eq_abs,abs_of_nonneg (orthantMask_nonneg _ _ _)]
        exact orthantMask_le_one _ _ _))
  have hPoint : (fun g => ∑ j∈U, orthantMask h j (y g)) ≤ E.indicator (fun _ => (1:ℝ)) := by
    intro g
    by_cases hG : g∈E
    · rw [indicator_of_mem hG]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
        (fun j _ _ => orthantMask_nonneg _ _ _)).trans (orthantMask_sum_le_one hh _)
    · rw [indicator_of_notMem hG]
      change (∑ j∈U, orthantMask h j (y g))≤0
      suffices ∀ j∈U, orthantMask h j (y g)=0 by
        rw [Finset.sum_eq_zero this]
      intro j hj
      by_contra H
      exact hG (wrong_orthant_activation_requires_coordinate_gap hh ha hσ z g j
        (Finset.ne_of_mem_erase hj) (lt_of_le_of_ne (orthantMask_nonneg _ _ _) (Ne.symm H)))
  change (∑ j∈U, physicalBridgeOrthantWeight h t j z)≤_
  simp_rw [physicalBridgeOrthantWeight_actual ht h]
  change (∑ j∈U, ∫ g, orthantMask h j (y g) ∂G)≤_
  rw [← integral_finsetSum _ (fun j _ => hI j)]
  have H := integral_mono (integrable_finsetSum _ (fun j _ => hI j))
    ((integrable_const (1:ℝ)).indicator hE) hPoint
  rw [integral_indicator hE,integral_const,measureReal_restrict_apply_univ,smul_eq_mul,mul_one] at H
  refine H.trans ((native_gaussian_any_coordinate_abs_tail (div_nonneg hh.le hσ.le)).trans ?_)
  unfold σ
  rw [div_pow,sq_sqrt hs.le]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have H' := div_le_div_of_nonneg_left (sq_nonneg h) hs hEta
  rw [show -h^2/(2*t)=-(h^2/t)/2 by ring]
  linarith only [H']

end
end DiffusionLower.Revision20261203
