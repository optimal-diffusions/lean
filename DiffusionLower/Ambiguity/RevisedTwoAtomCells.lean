import DiffusionLower.Ambiguity.RevisedTwoAtom
import DiffusionLower.Ambiguity.RevisedTwoAtomParameters
import DiffusionLower.Ambiguity.GaussianDecoder

/-! The original physical terminal cells and their exact Gaussian masses. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace DiffusionLower.Ambiguity.Revised

variable {d : ℕ}

def terminalCell (hd : 0 < d) (δ a : ℝ) : Set (Euc d) :=
  {x | |axis hd x-a| ≤ 3*Real.sqrt δ}

theorem measurableSet_terminalCell (hd : 0 < d) (δ a : ℝ) :
    MeasurableSet (terminalCell hd δ a) :=
  measurableSet_le (by unfold axis; fun_prop) measurable_const

theorem smoothedDirac_axis_map (hd : 0 < d) (y t : ℝ) :
    (smoothed (Measure.dirac (line hd y)) t).map (axis hd) =
      (gaussianReal 0 1).map (fun g => y+Real.sqrt t*g) := by
  unfold axis
  rw [smoothed_dirac, Measure.map_map (by fun_prop) (by fun_prop),
    ← stdGaussian_map_coordinate ⟨0,hd⟩, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

theorem measureReal_smoothed_dirac_axis (hd : 0 < d) (y t : ℝ)
    {S : Set ℝ} (hS : MeasurableSet S) :
    (smoothed (Measure.dirac (line hd y)) t).real (axis hd ⁻¹' S) =
      (gaussianReal 0 1).real ((fun g => y+Real.sqrt t*g) ⁻¹' S) := by
  have hm := smoothedDirac_axis_map hd y t
  change (smoothed (Measure.dirac (line hd y)) t).map (axis hd) = _ at hm
  have hp := congrArg (fun μ : Measure ℝ => μ S) hm
  rw [Measure.map_apply (measurable_axis hd) hS,Measure.map_apply (by fun_prop) hS] at hp
  exact congrArg ENNReal.toReal hp

theorem half_le_own_cell (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) :
    (1/2:ℝ) ≤ (smoothed (Measure.dirac (line hd a)) δ).real (terminalCell hd δ a) := by
  let S : Set ℝ := {y | |y-a| ≤ 3*Real.sqrt δ}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  change (1/2:ℝ) ≤ (smoothed (Measure.dirac (line hd a)) δ).real (axis hd ⁻¹' S)
  rw [measureReal_smoothed_dirac_axis hd a δ hS]
  have hσ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have he : ((fun g : ℝ => a+Real.sqrt δ*g) ⁻¹' S) = {g : ℝ | |g| ≤ 3} := by
    ext g
    change |a+Real.sqrt δ*g-a| ≤ 3*Real.sqrt δ ↔ |g| ≤ 3
    rw [show a+Real.sqrt δ*g-a = Real.sqrt δ*g by ring,abs_mul,abs_of_pos hσ]
    simpa only [mul_comm (3:ℝ)] using
      (mul_le_mul_iff_of_pos_left hσ : Real.sqrt δ*|g| ≤ Real.sqrt δ*3 ↔ _)
  rw [he]
  let V : Set ℝ := {g | |g| ≤ 3}
  have hV : MeasurableSet V := measurableSet_le (by fun_prop) measurable_const
  have hsub : Vᶜ ⊆ {g : ℝ | (3:ℝ) ≤ |g|} := fun g hg =>
    (lt_of_not_ge (show ¬ |g| ≤ 3 from hg)).le
  have htail := (measureReal_mono (μ:=gaussianReal 0 1) hsub).trans (gaussian_abs_tail_le (by norm_num : (0:ℝ) ≤ 3))
  have hsum := measureReal_add_measureReal_compl (μ:=gaussianReal 0 1) hV
  rw [probReal_univ] at hsum
  have he4 : (4:ℝ) ≤ Real.exp ((3:ℝ)^2/2) := by
    linarith only [Real.add_one_le_exp ((3:ℝ)^2/2)]
  have hsmall : 2*Real.exp (-((3:ℝ)^2)/2) ≤ 1/2 := by
    rw [neg_div,Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0:ℝ) < 4) he4
    linarith
  change (1/2:ℝ) ≤ (gaussianReal 0 1).real V
  linarith

theorem smoothed_background_high_tail (hd : 0 < d) {δ R : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) :
    (smoothed (Measure.dirac (0 : Euc d)) δ).real {x | R/4 ≤ axis hd x} ≤
      Real.exp (-R^2/(32*δ)) := by
  let S : Set ℝ := Set.Ici (R/4)
  have hS : MeasurableSet S := measurableSet_Ici
  rw [← line_zero hd]
  change (smoothed (Measure.dirac (line hd 0)) δ).real (axis hd ⁻¹' S) ≤ _
  rw [measureReal_smoothed_dirac_axis hd 0 δ hS]
  have hσ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have he : ((fun g : ℝ => 0+Real.sqrt δ*g) ⁻¹' S) = {g : ℝ | R/(4*Real.sqrt δ) ≤ g} := by
    ext g
    change R/4 ≤ 0+Real.sqrt δ*g ↔ R/(4*Real.sqrt δ) ≤ g
    rw [zero_add,div_le_iff₀ (show 0 < 4*Real.sqrt δ by positivity)]
    constructor <;> intro hh <;> linarith only [hh]
  rw [he]
  apply (gaussian_upper_tail_le (by positivity : 0 ≤ R/(4*Real.sqrt δ))).trans
  apply le_of_eq
  congr 1
  rw [div_pow,mul_pow,Real.sq_sqrt hδ.le]
  ring

theorem measureReal_smoothed_twoAtoms (hd : 0 < d) {β a : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℝ) {S : Set (Euc d)} (_hS : MeasurableSet S) :
    (smoothed (twoAtoms hd β a hβ hβ1).prior t).real S =
      (1-β)*(smoothed (Measure.dirac (0 : Euc d)) t).real S+
        β*(smoothed (Measure.dirac (line hd a)) t).real S := by
  let _ := isProbabilityMeasure_smoothed (Measure.dirac (0:Euc d)) t
  let _ := isProbabilityMeasure_smoothed (Measure.dirac (line hd a)) t
  unfold Measure.real
  rw [smoothed_twoAtoms hd hβ hβ1,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sub_nonneg.mpr hβ1),
    ENNReal.toReal_ofReal hβ]

theorem own_terminal_mass (hd : 0 < d) {β a δ : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (hδ : 0 < δ) :
    β/2 ≤ (smoothed (twoAtoms hd β a hβ hβ1).prior δ).real (terminalCell hd δ a) := by
  rw [measureReal_smoothed_twoAtoms hd hβ hβ1 _ (measurableSet_terminalCell hd δ a)]
  have h := mul_le_mul_of_nonneg_left (half_le_own_cell hd hδ a) hβ
  have h0 := mul_nonneg (sub_nonneg.mpr hβ1)
    (measureReal_nonneg (μ:=smoothed (Measure.dirac (0:Euc d)) δ) (s:=terminalCell hd δ a))
  linarith

theorem terminal_cells_pairwise (hd : 0 < d) {β δ : ℝ} (hδ : 0 < δ) :
    Pairwise (fun i j : Fin (atomCount d β δ) =>
      Disjoint (terminalCell hd δ (atomLocation d β δ i)) (terminalCell hd δ (atomLocation d β δ j))) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hI hJ
  have hI' : |axis hd x-atomLocation d β δ i| ≤ 3*Real.sqrt δ := hI
  have hJ' : |axis hd x-atomLocation d β δ j| ≤ 3*Real.sqrt δ := hJ
  have hσ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hl : (i:ℝ)+1 ≤ (j:ℝ) := by exact_mod_cast (show (i:ℕ)+1 ≤ (j:ℕ) from hlt)
    have hSep : 8*Real.sqrt δ ≤ atomLocation d β δ j-atomLocation d β δ i := by
      unfold atomLocation
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hσ.le]
    linarith [(abs_le.mp hI').2,(abs_le.mp hJ').1]
  · have hl : (j:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show (j:ℕ)+1 ≤ (i:ℕ) from hgt)
    have hSep : 8*Real.sqrt δ ≤ atomLocation d β δ i-atomLocation d β δ j := by
      unfold atomLocation
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hσ.le]
    linarith [(abs_le.mp hJ').2,(abs_le.mp hI').1]

theorem union_terminal_mass (hd : 0 < d) {β a δ : ℝ} (hβ : 0 < β) (hβcap : β ≤ betaCap)
    (hδ : 0 < δ) (hsep : 12*Real.sqrt δ ≤ radius d β)
    (hTail : Real.exp (-(radius d β)^2/(32*δ)) ≤ β) :
    (smoothed (twoAtoms hd β a hβ.le (hβcap.trans (betaCap_le_quarter.trans (by norm_num)))).prior δ).real
      (⋃ j : Fin (atomCount d β δ), terminalCell hd δ (atomLocation d β δ j)) ≤ 2*β := by
  let U := ⋃ j : Fin (atomCount d β δ), terminalCell hd δ (atomLocation d β δ j)
  have hU : MeasurableSet U := MeasurableSet.iUnion (fun _ => measurableSet_terminalCell hd _ _)
  have hsub : U ⊆ {x | radius d β / 4 ≤ axis hd x} := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    have hh : |axis hd x-atomLocation d β δ i| ≤ 3*Real.sqrt δ := hi
    have hl := (location_in_window hd hβ hβcap hδ i).1
    unfold anchor at hl
    have hh' := (abs_le.mp hh).1
    change radius d β/4 ≤ axis hd x
    linarith
  have h1 : β ≤ 1 := hβcap.trans (betaCap_le_quarter.trans (by norm_num))
  rw [measureReal_smoothed_twoAtoms hd hβ.le h1 _ hU]
  let _ := isProbabilityMeasure_smoothed (Measure.dirac (0:Euc d)) δ
  have h := (measureReal_mono (μ:=smoothed (Measure.dirac (0:Euc d)) δ) hsub).trans
    ((smoothed_background_high_tail hd hδ (Real.sqrt_nonneg _)).trans hTail)
  let _ := isProbabilityMeasure_smoothed (Measure.dirac (line hd a)) δ
  have hrare : (smoothed (Measure.dirac (line hd a)) δ).real U ≤ 1 := measureReal_le_one
  have hA := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h1)
  have hB := mul_le_mul_of_nonneg_left hrare hβ.le
  nlinarith [sq_nonneg β]

end DiffusionLower.Ambiguity.Revised
