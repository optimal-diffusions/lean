import DiffusionLower.Ambiguity.MixtureDensity
import DiffusionLower.Ambiguity.Pairs
import DiffusionLower.Model.RevisedScoreDerivative

/-! The actual two-atom family in the original ambient position space. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace DiffusionLower.Ambiguity.Revised

variable {d : ℕ}

def axis (hd : 0 < d) (x : Euc d) : ℝ := x ⟨0,hd⟩

@[fun_prop] theorem measurable_axis (hd : 0 < d) :
    Measurable (axis hd) := by unfold axis; fun_prop

@[fun_prop] theorem continuous_axis (hd : 0 < d) :
    Continuous (axis hd) := by unfold axis; fun_prop

@[simp] theorem axis_line (hd : 0 < d) (a : ℝ) : axis hd (line hd a) = a := by
  simp [axis,line]

@[simp] theorem line_zero (hd : 0 < d) : line hd 0 = 0 := by simp [line]

theorem line_sub (hd : 0 < d) (a b : ℝ) : line hd (a-b) = line hd a-line hd b := by
  ext i : 1
  by_cases h : i = (⟨0,hd⟩ : Fin d)
  · subst i
    simp [line]
  · simp [line,h]

theorem line_smul (hd : 0 < d) (r a : ℝ) : line hd (r*a) = r • line hd a := by
  ext i : 1
  by_cases h : i = (⟨0,hd⟩ : Fin d)
  · subst i
    simp [line]
  · simp [line,h]

theorem abs_axis_sub_le (hd : 0 < d) (x y : Euc d) :
    |axis hd x-axis hd y| ≤ ‖x-y‖ := by
  change |(x-y) ⟨0,hd⟩| ≤ _
  exact (Real.norm_eq_abs _).ge.trans (PiLp.norm_apply_le (x-y) (⟨0,hd⟩ : Fin d))

/-- The fixed Bernoulli weights and the literal ambient atoms from (5.2). -/
def twoAtoms (hd : 0 < d) (β a : ℝ) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    FiniteMixture Bool d where
  weight := fun s => if s then β else 1-β
  weight_nonneg := by intro s; cases s <;> simp [hβ,hβ1]
  weight_sum := by simp
  atom := fun s => if s then line hd a else 0

theorem prior_twoAtoms (hd : 0 < d) {β a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    (twoAtoms hd β a hβ hβ1).prior =
      ENNReal.ofReal (1-β) • Measure.dirac 0 + ENNReal.ofReal β • Measure.dirac (line hd a) := by
  rw [FiniteMixture.prior,Fintype.sum_bool]
  simp only [twoAtoms, Bool.false_eq_true, ite_false, ite_true]
  ac_rfl

theorem smoothed_twoAtoms (hd : 0 < d) {β a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℝ) :
    smoothed (twoAtoms hd β a hβ hβ1).prior t =
      ENNReal.ofReal (1-β) • smoothed (Measure.dirac 0) t +
        ENNReal.ofReal β • smoothed (Measure.dirac (line hd a)) t := by
  rw [FiniteMixture.smoothed_prior_eq_sum,Fintype.sum_bool]
  simp only [twoAtoms,Bool.false_eq_true,ite_false,ite_true]
  ac_rfl

theorem isAdmissiblePrior_twoAtoms (hd : 0 < d) {β a δ : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hmoment : β*a^2 ≤ (d:ℝ)) :
    IsAdmissiblePrior d (d:ℝ) δ (twoAtoms hd β a hβ hβ1).prior := by
  refine ⟨inferInstance, ?_, SqrtDiffusion.Channel.intrinsicDimension_le_dimension (by omega) _ _⟩
  rw [prior_twoAtoms,lintegral_add_measure,lintegral_smul_measure,lintegral_smul_measure,
    lintegral_dirac' _ (by fun_prop),lintegral_dirac' _ (by fun_prop)]
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0),ENNReal.ofReal_zero,smul_eq_mul,mul_zero,
    zero_add,norm_line,sq_abs,← ENNReal.ofReal_mul hβ]
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hmoment

theorem ae_norm_prior_le (hd : 0 < d) {β a : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) :
    ∀ᵐ x ∂(twoAtoms hd β a hβ hβ1).prior, ‖x‖ ≤ |a| := by
  rw [prior_twoAtoms,ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    simp only [ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet,
      norm_zero,abs_nonneg]
  · apply Measure.ae_smul_measure
    simp only [ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet,
      norm_line,le_rfl]

/-- Posterior Bernoulli weight of the rare atom, always in [0,1]. -/
def rarePosterior (hd : 0 < d) {β a : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (t : ℝ) (x : Euc d) : ℝ := (twoAtoms hd β a hβ hβ1).posteriorWeight t x true

theorem rarePosterior_mem (hd : 0 < d) {β a t : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (ht : 0 < t) (x : Euc d) :
    rarePosterior hd (a:=a) hβ hβ1 t x ∈ Set.Icc 0 1 := by
  let P := twoAtoms hd β a hβ hβ1
  have h := P.posteriorWeight_sum ht x
  rw [Fintype.sum_bool] at h
  refine ⟨P.posteriorWeight_nonneg ht x true,?_⟩
  change P.posteriorWeight t x true ≤ 1
  linarith [P.posteriorWeight_nonneg ht x false]

theorem posteriorMean_twoAtoms (hd : 0 < d) {β a : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (t : ℝ) (x : Euc d) :
    (twoAtoms hd β a hβ hβ1).posteriorMean t x =
      line hd (rarePosterior hd (a:=a) hβ hβ1 t x*a) := by
  rw [FiniteMixture.posteriorMean,Fintype.sum_bool,line_smul]
  simp only [rarePosterior,twoAtoms,Bool.false_eq_true,ite_false,ite_true,smul_zero,
    add_zero]

theorem exactScore_twoAtoms (hd : 0 < d) {β a t : ℝ}
    (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (ht : 0 < t) (x : Euc d) :
    exactScore (twoAtoms hd β a hβ hβ1).prior t x =
      t⁻¹ • (line hd (rarePosterior hd (a:=a) hβ hβ1 t x*a)-x) := by
  rw [FiniteMixture.exactScore_eq _ ht,posteriorMean_twoAtoms]

end DiffusionLower.Ambiguity.Revised
