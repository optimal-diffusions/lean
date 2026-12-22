import DiffusionLower.CurrentManuscript.PreprocessingUniformRemainder
import DiffusionLower.CurrentManuscript.DenseCalibration

/-! All dimension thresholds for the arbitrary-mass preprocessing family are chosen before beta and K. -/

noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised

theorem current_preprocessing_dimension_threshold :
    ∃ m₀ : ℕ, 128≤m₀ ∧ ∀ m≥m₀, ∀ r : ℕ, m≤r → r≤m+1 →
      LabeledModerateFiniteBounds m r (1/64) (exp (-labeledAbsRate*(r+m:ℕ))) ∧
      exp (-labeledAbsRate*(r+m:ℕ))≤1/64 ∧
      8*log 2≤κ*(m:ℝ) ∧
      16*(24*cloudRatio)^2*(m:ℝ)^2≤A₀^2*exp (κ*(m:ℝ)/16) ∧
      128*(m:ℝ)^2*(2:ℝ)^(-3*(m:ℝ)/16)≤1 ∧
      exp (-labeledAbsB*m/4)≤1/2 := by
  obtain ⟨p,hp,hpSpec⟩ := labeled_large_dimension_uniform
  obtain ⟨q,hq,hqSpec⟩ := exists_current_dense_dimension_threshold
  obtain ⟨n,hn⟩ := exists_nat_ge (log (64:ℝ)/(2*labeledAbsRate))
  have hb : 0<labeledAbsB := by unfold labeledAbsB; positivity [kappa_pos]
  obtain ⟨l,hl⟩ := exists_nat_ge (4/labeledAbsB)
  let m₀ := max 128 (max p (max q (max n l)))
  refine ⟨m₀,le_max_left _ _,?_⟩
  intro m hm r hMr hRm
  have hpM : p≤m := (le_max_left p _).trans ((le_max_right 128 _).trans hm)
  have hqM : q≤m := (le_max_left q _).trans ((le_max_right p _).trans ((le_max_right 128 _).trans hm))
  have hnM : n≤m := (le_max_left n l).trans ((le_max_right q _).trans
    ((le_max_right p _).trans ((le_max_right 128 _).trans hm)))
  have hlM : l≤m := (le_max_right n l).trans ((le_max_right q _).trans
    ((le_max_right p _).trans ((le_max_right 128 _).trans hm)))
  obtain ⟨hD,hsize,hLog,hPoly⟩ := hpSpec m hpM
  obtain ⟨_,_,hdecay⟩ := hqSpec m hqM
  have hmpos : 0<m := by have hh := hp.trans hpM; omega
  have hσ : exp (-labeledAbsRate*(r+m:ℕ))≤1/64 := by
    have hnR := hn.trans (Nat.cast_le.mpr hnM)
    have hh := (div_le_iff₀ (by positivity [labeledAbsRate_pos] : 0<2*labeledAbsRate)).mp hnR
    have hdim : 2*(m:ℝ)≤((r+m:ℕ):ℝ) := by exact_mod_cast (show 2*m≤r+m by omega)
    have hlog : log (64:ℝ)≤labeledAbsRate*((r+m:ℕ):ℝ) := by nlinarith [labeledAbsRate_pos]
    have he := exp_le_exp.mpr (neg_le_neg hlog)
    rw [exp_neg (log (64:ℝ)),exp_log (by norm_num : (0:ℝ)<64)] at he
    simpa only [one_div,neg_mul] using he
  have hES : exp (-(2*labeledAbsRate)*(r+m:ℕ))≤(exp (-labeledAbsRate*(r+m:ℕ)))^2 := by
    rw [pow_two,← exp_add]
    apply exp_le_exp.mpr
    nlinarith
  have hH := labeled_moderate_finite_bounds_from_large_dimensions hmpos hMr hRm hD hsize hLog hPoly hσ le_rfl hES
  have hTail : exp (-labeledAbsB*m/4)≤1/2 := by
    have hlR := hl.trans (Nat.cast_le.mpr hlM)
    have hh := (div_le_iff₀ hb).mp hlR
    rw [show -labeledAbsB*m/4=-(labeledAbsB*m/4) by ring,exp_neg,one_div]
    apply (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ)<2)).mpr
    linarith [add_one_le_exp (labeledAbsB*m/4)]
  exact ⟨hH,hσ,hD,hsize,hdecay,hTail⟩

end DiffusionLower.CurrentManuscript
