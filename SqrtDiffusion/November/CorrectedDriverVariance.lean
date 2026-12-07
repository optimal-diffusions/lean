import SqrtDiffusion.November.CorrectedDriverQuadratic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped InnerProductSpace ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

/-- The leading fluctuation has a true conditional mean of zero. -/
theorem quadratic_condExp (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (A : Ω → E →L[ℝ] E)
    (mA : Measurable[brownianHistoryFiltration hab s] A) {M : ℝ} (hM : 0≤M)
    (hA : ∀ ω, ‖A ω‖≤M) :
    let P := μ.prod (vectorPathLaw hab ι)
    P[quadratic A s t | brownianHistoryFiltration hab s] =ᵐ[P] 0 := by
  intro P
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((brownianHistoryFiltration hab).le s)
    (quadratic_mean hab μ hst A mA hA).1
  · intro S _ _;exact (integrable_zero _ _ _).integrableOn
  · intro S hS _;rw [quadratic_setIntegral hab μ hst A mA hM hA hS];simp
  · exact stronglyMeasurable_const.aestronglyMeasurable

theorem quadratic_secondMoment (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    {s t : Icc a b} (hst : s≤t) (A : Ω → E →L[ℝ] E)
    (mA : Measurable[brownianHistoryFiltration hab s] A) {M : ℝ}
    (hA : ∀ ω, ‖A ω‖≤M) :
    let P := μ.prod (vectorPathLaw hab ι)
    let Δ := t.val-s.val
    let D := ‖(operatorTrace (ι:=ι))‖
    MemLp (quadratic A s t) 2 P ∧
    (∫ w,(quadratic A s t w)^2 ∂P)≤(2*D^2+6*(Fintype.card ι:ℝ)^2)*M^2*Δ^2 := by
  intro P Δ D
  let W := brownianVectorIncrement (H:=H) (ι:=ι) s t
  have hΔ : 0≤Δ := sub_nonneg.mpr hst
  have iw := (memLp_brownianVectorIncrement_four (ι:=ι) hab μ s t).integrable_norm_pow (by norm_num : (4:ℕ)≠0)
  let U := fun w => 2*(Δ*D*M)^2+(2*M^2)*‖W w‖^4
  have iU : Integrable U P := (integrable_const _).add (iw.const_mul _)
  have qI := (quadratic_mean hab μ hst A mA hA).1
  have bound w : (quadratic A s t w)^2 ≤ U w := by
    have bt : |operatorTrace (A w)|≤D*M := (operatorTrace.le_opNorm (A w)).trans
      (mul_le_mul_of_nonneg_left (hA w) (norm_nonneg _))
    have bQ : |⟪A w (W w),W w⟫_ℝ|≤M*‖W w‖^2 := by
      calc
        _ ≤ (‖A w‖*‖W w‖)*‖W w‖ := (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right ((A w).le_opNorm _) (norm_nonneg _))
        _ ≤ _ := by rw [pow_two,←mul_assoc];gcongr;exact hA w
    have z : |quadratic A s t w|≤Δ*D*M+M*‖W w‖^2 := by
      change |Δ*operatorTrace (A w)-⟪A w (W w),W w⟫_ℝ|≤_
      calc
        _ ≤ |Δ*operatorTrace (A w)|+|⟪A w (W w),W w⟫_ℝ| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (Δ*operatorTrace (A w)) (-⟪A w (W w),W w⟫_ℝ)
        _ ≤ _ := by rw [abs_mul,abs_of_nonneg hΔ,mul_assoc];exact add_le_add (mul_le_mul_of_nonneg_left bt hΔ) bQ
    have sq := sq_le_sq' (by linarith [neg_abs_le (quadratic A s t w)]) (le_trans (le_abs_self _) z)
    dsimp [U];nlinarith only [sq,sq_nonneg (Δ*D*M-M*‖W w‖^2)]
  have q2 : Integrable (fun w => (quadratic A s t w)^2) P :=
    iU.mono' (qI.aestronglyMeasurable.pow 2) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact bound w)
  refine ⟨(memLp_two_iff_integrable_sq qI.aestronglyMeasurable).mpr q2,?_⟩
  apply (integral_mono q2 iU bound).trans
  dsimp only [U]
  rw [integral_add (integrable_const _) (iw.const_mul (2*M^2)),integral_const_mul,
      integral_const,probReal_univ,one_smul]
  change 2*(Δ*D*M)^2+(∫ w,2*M^2*‖W w‖^4 ∂P)≤_
  rw [integral_const_mul]
  have fourth := integral_brownianVectorIncrement_norm_four_le (ι:=ι) hab μ hst
  change (∫ w,‖W w‖^4 ∂P)≤3*(Fintype.card ι:ℝ)^2*Δ^2 at fourth
  nlinarith only [mul_le_mul_of_nonneg_left fourth (show 0≤2*M^2 by positivity)]

end SqrtDiffusion.November.CorrectedDriver
