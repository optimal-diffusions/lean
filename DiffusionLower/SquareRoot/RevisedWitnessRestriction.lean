import DiffusionLower.SquareRoot.RevisedTheorem31

open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.SquareRoot.Revised
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]
variable {m : ℕ} {δ esc : ℝ}
variable (A : Algorithm Ω (PositiveQuery m) (Euc m) (Euc m))
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

set_option maxHeartbeats 1000000 in
/-- Restrict the sparse lower bound to its actual witnesses only. This is needed
for padding with exact intrinsic-dimension control. -/
theorem count_ge_window_fraction_of_mem
    {S : Set (Input m m δ esc)} (hm : 4 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 < esc) (he1 : esc ≤ 1)
    (hRef : referenceInput (show 1 ≤ m by omega) hδ hδ1 he.le ∈ S)
    (hHidden : ∀ h : Hidden m sizeRate (width m esc windowConstant),
      hiddenInput (show 1 ≤ m by omega) (zero_le_one.trans (publicWidth_reserves hm he he1).1)
        hδ hδ1 he h ∈ S)
    (hTrue : Real.exp (-(m:ℝ)/20) ≤ 1/8)
    (hFalse : 2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*m) ≤ 1/16)
    (hterm : positiveTerminatesOn A μ S)
    (hacc : positiveTVOn A μ S ≤ 3/16) :
    ENNReal.ofReal ((count m sizeRate (width m esc windowConstant) : ℝ)/16) ≤ positiveCountOn A μ S := by
  let w := width m esc windowConstant
  let k := count m sizeRate w
  have hw1 : 1 ≤ w := (publicWidth_reserves hm he he1).1
  have hw : 0 < w := by linarith
  have hm1 : 1 ≤ m := by omega
  have hk0 : (0:ℝ) < k := by exact_mod_cast count_pos m sizeRate w
  let ν := hiddenLaw m sizeRate w
  let _ := isProbabilityMeasure_hiddenLaw hm1 sizeRate w
  let I : Hidden m sizeRate w → S := fun h =>
    ⟨hiddenInput hm1 hw.le hδ hδ1 he h,hHidden h⟩
  let J : S := ⟨referenceInput hm1 hδ hδ1 he.le,
    hRef⟩
  let W := physicalRevealingSet (m:=m) (κ:=sizeRate) (w:=w) δ esc
  let Γ := fun h : Hidden m sizeRate w => hiddenPrivateSet h δ
  let ρ := ENNReal.ofReal (2/(k:ℝ))
  let u := ENNReal.ofReal (1/16)
  have hρ : ∀ q, ν {h | q ∈ W h} ≤ ρ := fun q =>
    (hidden_revealing_probability_le hm he he1 sizeRate_pos.le sizeRate_le_one (rawQuery δ q)).trans
      (min_le_right _ _)
  have hu (x : Euc m) : ν {h | x ∈ Γ h} ≤ u := by
    have hhit := (hiddenLaw_private_hit_le hm1 hw sizeRate_pos.le δ x).trans hFalse
    change hiddenLaw m sizeRate w {h | x ∈ hiddenPrivateSet h δ} ≤ ENNReal.ofReal (1/16)
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hhit
  have ha (h : Hidden m sizeRate w) : (7/16:ℝ) ≤ (I h).val.target.real (Γ h) := by
    have hh := hidden_private_mass_ge hm1 hw.le h hδ
    change (7/16:ℝ) ≤ (smoothed (DiffusionLower.Cloud.dilate (Real.sqrt δ) (hiddenPrior h)) δ).real (Γ h)
    have hP : IsProbabilityMeasure (smoothed (DiffusionLower.Cloud.dilate (Real.sqrt δ) (hiddenPrior h)) δ) :=
      (inferInstance : IsProbabilityMeasure (I h).val.target)
    have hle : (7/16:ℝ) ≤ (1-Real.exp (-(m:ℝ)/20))/2 := by linarith
    have hb := ENNReal.ofReal_le_ofReal hle
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp (hb.trans hh)
  change ENNReal.ofReal ((k:ℝ)/16) ≤ _
  by_contra! hsmall
  have hcap : ρ*A.expectedCount J.val.positiveOracle μ +u ≤ ENNReal.ofReal (3/16) := by
    have hreference := (positive_expectedCount_le_countOn A μ S J).trans hsmall.le
    calc
      _ ≤ ρ*ENNReal.ofReal ((k:ℝ)/16)+u := add_le_add (mul_le_mul' le_rfl hreference) le_rfl
      _ = _ := by
        change ENNReal.ofReal (2/(k:ℝ))*ENNReal.ofReal ((k:ℝ)/16)+ENNReal.ofReal (1/16) = _
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/(k:ℝ)),
          ← ENNReal.ofReal_add (by positivity) (by norm_num : (0:ℝ) ≤ 1/16)]
        congr 1
        field_simp [hk0.ne']
        norm_num
  have hI : Measurable fun p : Hidden m sizeRate w × PositiveQuery m =>
      (I p.1).val.positiveOracle p.2 := measurable_actualHiddenOracle hm1 hw.le hδ hδ1 he
  have hW : MeasurableSet {p : Hidden m sizeRate w × PositiveQuery m | p.2 ∈ W p.1} :=
    measurableSet_joint_physicalRevealingSet hm1 δ esc
  have hΓ : MeasurableSet {p : Hidden m sizeRate w × Euc m | p.2 ∈ Γ p.1} :=
    measurableSet_joint_hiddenPrivateSet δ
  have hagree (h : Hidden m sizeRate w) (q : PositiveQuery m) (hq : q ∉ W h) :
      (I h).val.positiveOracle q = J.val.positiveOracle q :=
    actualOracle_eq_of_not_revealing hm1 hw.le hδ hδ1 he h q hq
  obtain ⟨h,htv⟩ := A.reference_tv (μ:=μ) (ν:=ν) J.val.measurable_positiveOracle
    hI hW hΓ hagree hρ hu (hterm J) (fun h => (I h).val.target) (b:=3/16)
    (by norm_num) ha hcap
  have hupper := (positive_tv_le_on A μ S (I h)).trans hacc
  change (7/16:ℝ)-3/16 ≤ totalVariationDistance (I h).val.target (positiveOutput A μ (I h).val) at htv
  linarith


end
end DiffusionLower.SquareRoot.Revised
