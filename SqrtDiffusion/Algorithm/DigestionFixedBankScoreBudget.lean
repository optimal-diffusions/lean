import SqrtDiffusion.Algorithm.DigestionFixedSelectorProbability
import SqrtDiffusion.Algorithm.DigestionFixedSelectorSourceMargins
import SqrtDiffusion.Algorithm.NovemberIndependentPaperBudgetLedger

/-! The fixed-a bank score term charges a site's true maximal length,
not a dimension times its visit count. The constant is independent of
the final confidence multiplier and dissipation. -/
noncomputable section
open MeasureTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open scoped ENNReal
namespace SqrtDiffusion.Algorithm.Digestion

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

theorem fixedBank_source_budget {N J q : ℕ}
    (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    {a b D ell σ η κ c : ℝ} (hab : a < b) (hη : 0 < η)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hD : 0 < D) (hell : 1 ≤ ell)
    (hκ : 0 ≤ κ) (hc : 0 < c) (err : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc a b,
      (∫⁻ z, learnedErrorSq prior oracle u z ∂Channel.outputLaw prior u) ≤ err)
    (s : Site N) (hs : s.val < N) :
    let hf := (b-a)/(N:ℝ)
    let H := step hf (capacity J s.val hs)
    let prec := selectorPrecision σ ell D
    let t := uniformClock a b s + Real.log (Oracle.queryScale prec)
    η*H*D ≤ σ → t ∈ Icc a b →
    gaussianSiteSourceBudget J q prior oracle a b (siteCoefficient (J := J) hf prec s)
      σ D κ ell ell (2*c*ell) c s ≤
      actualSelectorNum q ell c + ENNReal.ofReal H *
        (ENNReal.ofReal ((1+Real.exp (2+16*κ))*576*ell/(η*σ^2))*err) := by
  intro hf H prec t hHcap ht
  have he : 0 < ell := zero_lt_one.trans_le hell
  have hN := Nat.zero_lt_of_lt hs
  have hH : 0 < H := step_pos (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) _
  have hprec : 0 < prec := by unfold prec selectorPrecision; positivity
  let clock := uniformClock a b s
  let r := Real.sqrt prec*(σ/(8*H)/3)
  let K := ENNReal.ofReal (Real.exp (1+c/(2*(2*c*ell))+(prec*(32*(κ*D)))/2))
  let B := fun t => ∫⁻ z, learnedErrorSq prior oracle t z ∂Channel.outputLaw prior t
  have hu : siteCoefficient (J:=J) hf prec s*H = prec := by
    simp [siteCoefficient,hs,H,div_mul_cancel₀ _ hH.ne']
  have hcI : B clock ≤ err := hMSE _ (uniformClock_mem hN hab.le s)
  have htI : B t ≤ err := hMSE _ ht
  have hdiv : c/(2*(2*c*ell)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(2*c*ell))).2
    nlinarith only [mul_le_mul_of_nonneg_left hell hc.le,hc.le]
  have hDim : prec*D ≤ 1 := by
    calc
      _ = σ/ell := by unfold prec selectorPrecision; field_simp
      _ ≤ 1 := (div_le_self hσ.le hell).trans hσ1
  have hK : K ≤ ENNReal.ofReal (Real.exp (2+16*κ)) := by
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr _)
    nlinarith only [hdiv,mul_le_mul_of_nonneg_left hDim (show 0 ≤ 16*κ by positivity)]
  have hr : 0 < r := by dsimp only [r]; positivity
  have hinv : (r^2)⁻¹ ≤ 576*ell*H/(η*σ^2) :=
    selector_fixed_inverse_threshold_charge hσ he hD hH hη hHcap
  have hrc : (ENNReal.ofReal (r^2))⁻¹ ≤ ENNReal.ofReal (576*ell*H/(η*σ^2)) := by
    rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hr)]
    exact ENNReal.ofReal_le_ofReal hinv
  have heq : gaussianSiteSourceBudget J q prior oracle a b (siteCoefficient (J := J) hf prec s)
      σ D κ ell ell (2*c*ell) c s =
      actualSelectorNum q ell c + (B clock/ENNReal.ofReal (r^2) + K*B t/ENNReal.ofReal (r^2)) := by
    simp only [gaussianSiteSourceBudget, dite_eq_left hs, actualSelectorNum]
    change _ = actualSelectorNum q ell c + _
    simp only [actualSelectorNum]
    dsimp only [clock,K,t,r,B,H] at *
    rw [hu]
    ring
  rw [heq]
  apply add_le_add le_rfl
  simp only [div_eq_mul_inv]
  calc
    _ ≤ err*ENNReal.ofReal (576*ell*H/(η*σ^2))+
        (ENNReal.ofReal (Real.exp (2+16*κ))*err)*ENNReal.ofReal (576*ell*H/(η*σ^2)) :=
      add_le_add (mul_le_mul' hcI hrc) (mul_le_mul' (mul_le_mul' hK htI) hrc)
    _ = ((1+ENNReal.ofReal (Real.exp (2+16*κ)))*ENNReal.ofReal (576*ell*H/(η*σ^2)))*err := by ring
    _ = _ := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (by norm_num) (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity),← mul_assoc,← ENNReal.ofReal_mul hH.le]
      congr 2
      ring

/-- Comparison-only padding of the dimension used by the analytic source
gate does not change the fixed bank precision or the native program. -/
theorem fixedBank_source_budget_padded {N J q : ℕ}
    (prior : Measure E) [IsProbabilityMeasure prior] (oracle : ℝ × E → E)
    {a b D D' ell σ η κ c : ℝ} (hab : a < b) (hη : 0 < η)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hD : 0 < D) (hell : 1 ≤ ell)
    (hD' : 0 ≤ D') (hpad : D' ≤ 4*D)
    (hκ : 0 ≤ κ) (hc : 0 < c) (err : ℝ≥0∞)
    (hMSE : ∀ u ∈ Icc a b,
      (∫⁻ z, learnedErrorSq prior oracle u z ∂Channel.outputLaw prior u) ≤ err)
    (s : Site N) (hs : s.val < N) :
    let hf := (b-a)/(N:ℝ)
    let H := step hf (capacity J s.val hs)
    let prec := selectorPrecision σ ell D
    let t := uniformClock a b s + Real.log (Oracle.queryScale prec)
    η*H*D ≤ σ → t ∈ Icc a b →
    gaussianSiteSourceBudget J q prior oracle a b (siteCoefficient (J := J) hf prec s)
      σ D' κ ell ell (2*c*ell) c s ≤
      actualSelectorNum q ell c + ENNReal.ofReal H *
        (ENNReal.ofReal ((1+Real.exp (2+64*κ))*576*ell/(η*σ^2))*err) := by
  intro hf H prec t hHcap ht
  let κ' := κ*D'/D
  have hκ' : 0 ≤ κ' := by dsimp only [κ']; positivity
  have hκeq : κ'*D = κ*D' := div_mul_cancel₀ _ hD.ne'
  have hκUpper : κ' ≤ 4*κ := by
    apply (div_le_iff₀ hD).2
    nlinarith only [mul_le_mul_of_nonneg_left hpad hκ]
  have hB := fixedBank_source_budget (N := N) (J := J) (q := q) prior oracle
    hab hη hσ hσ1 hD hell hκ' hc err hMSE s hs hHcap ht
  have hEq :
      gaussianSiteSourceBudget J q prior oracle a b (siteCoefficient (J := J) hf prec s)
        σ D' κ ell ell (2*c*ell) c s =
      gaussianSiteSourceBudget J q prior oracle a b (siteCoefficient (J := J) hf prec s)
        σ D κ' ell ell (2*c*ell) c s := by
    simp only [gaussianSiteSourceBudget, dite_eq_left hs, hκeq]
  rw [hEq]
  refine hB.trans (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)))
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity : 0 ≤ ell)
  apply mul_le_mul_of_nonneg_right _ (by norm_num : 0 ≤ (576:ℝ))
  exact add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith only [hκUpper]))

end SqrtDiffusion.Algorithm.Digestion
