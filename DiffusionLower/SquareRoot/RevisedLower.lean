import DiffusionLower.SquareRoot.RevisedPositiveFamily

/-!
# Revised Theorem 3.1: the actual pointwise, informative-window lower bound

Every paid query has an arbitrary positive variance. The worst-case cost and
the terminal accuracy come from exactly the same input subclass. Constants
are fixed before d, δ and ε_sc; only the final inverse-polynomial corollary
chooses a constant depending on a.
-/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion
open scoped ENNReal

namespace DiffusionLower.SquareRoot.Revised

def sizeRate : ℝ := min 1 (DiffusionLower.Cloud.Revised.falseHitRate / 2)

theorem sizeRate_pos : 0 < sizeRate :=
  lt_min (by norm_num) (by
    have := DiffusionLower.Cloud.Revised.falseHitRate_pos
    linarith)

theorem sizeRate_le_one : sizeRate ≤ 1 := min_le_left _ _

theorem sizeRate_gap_pos : 0 < DiffusionLower.Cloud.Revised.falseHitRate-sizeRate := by
  have h := min_le_right 1 (DiffusionLower.Cloud.Revised.falseHitRate / 2)
  have := DiffusionLower.Cloud.Revised.falseHitRate_pos
  unfold sizeRate
  linarith

theorem exists_absolute_terminal_threshold :
    ∃ d₀ : ℕ, 4 ≤ d₀ ∧ ∀ d : ℕ, d₀ ≤ d →
      Real.exp (-(d:ℝ)/20) ≤ 1/8 ∧
      2*Real.exp (-(DiffusionLower.Cloud.Revised.falseHitRate-sizeRate)*d) ≤ 1/16 := by
  let r := DiffusionLower.Cloud.Revised.falseHitRate-sizeRate
  obtain ⟨d₀,hd₀⟩ := exists_nat_gt (max 140 (31/r))
  refine ⟨d₀, ?_, fun d hd => ?_⟩
  · have h : (140:ℝ) < d₀ := (le_max_left _ _).trans_lt hd₀
    have hh : 140 < d₀ := by exact_mod_cast h
    omega
  have hdR : (d₀:ℝ) ≤ d := Nat.cast_le.mpr hd
  have hd140 : (140:ℝ) ≤ d := ((le_max_left _ _).trans hd₀.le).trans hdR
  have hdr : 31/r ≤ d := ((le_max_right _ _).trans hd₀.le).trans hdR
  have hrd : 31 ≤ r*(d:ℝ) := by
    have hh := (div_le_iff₀ sizeRate_gap_pos).1 hdr
    simpa only [mul_comm] using hh
  have hA : (8:ℝ) ≤ Real.exp ((d:ℝ)/20) := by
    have h := Real.add_one_le_exp ((d:ℝ)/20)
    linarith
  have hB : (32:ℝ) ≤ Real.exp (r*(d:ℝ)) := by
    have h := Real.add_one_le_exp (r*(d:ℝ))
    linarith
  change Real.exp (-(d:ℝ)/20) ≤ 1/8 ∧ 2*Real.exp (-r*(d:ℝ)) ≤ 1/16
  rw [neg_div, neg_mul,Real.exp_neg,Real.exp_neg]
  constructor
  · exact (inv_anti₀ (by norm_num : (0:ℝ) < 8) hA).trans_eq (one_div 8).symm
  · have h := inv_anti₀ (by norm_num : (0:ℝ) < 32) hB
    linarith

section
variable {Ω : Type*} [MeasurableSpace Ω]
variable {m : ℕ} {δ esc C : ℝ}
variable (A : Algorithm Ω (PositiveQuery m) (Euc m) (Euc m))
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

set_option maxHeartbeats 1000000 in
/-- Internal quantitative proof. It allows any class containing the exact
smooth pointwise subclass, without shrinking a supremum on the RHS. -/
theorem count_ge_window_fraction
    {S : Set (Input m m δ esc)} (hm : 4 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (he : 0 < esc) (he1 : esc ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hχ : ∀ y, |deriv Dense.cutoff y| ≤ M)
    (hS : strongClass m δ esc (14+40*M) ⊆ S)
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
    ⟨hiddenInput hm1 hw.le hδ hδ1 he h,hS (hiddenInput_strongClass hm1 hw.le hδ hδ1 he h hM hχ)⟩
  let J : S := ⟨referenceInput hm1 hδ hδ1 he.le,
    hS (referenceInput_strongClass hm1 hδ hδ1 he.le (by linarith))⟩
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
