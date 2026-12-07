import SqrtDiffusion.Algorithm.NovemberFORSScoreTransferClippedCost

/-! Pointwise F.2 on the literal uncut FORS law. Clipping keeps the
comparison valid before raw score-square integrability is established. -/
noncomputable section
set_option maxHeartbeats 3800000
open MeasureTheory ProbabilityTheory InformationTheory SqrtDiffusion.Algorithm.Execution
open SqrtDiffusion.Simulation
open scoped ENNReal
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Law produced by uncut FORS at the indicated center and hot denoiser. -/
def physicalFORSClippedLaw (B u τ : ℝ) (score : ℝ → V → V) (g D : V) : Measure V :=
  (CCDR.forsGaussian g τ).tilted (physicalFORSPotential B u τ score g D)

theorem physicalFORSClippedLaw_prob (B u τ : ℝ) (hB : 0<B)
    (score : ℝ → V → V) (hs : Measurable (Function.uncurry score)) (g D : V) :
    IsProbabilityMeasure (physicalFORSClippedLaw B u τ score g D) := by
  apply isProbabilityMeasure_tilted
  exact CCDR.fors_integrable_exp_of_bound _ (physicalFORSPotential_measurable B u τ hB score hs g D)
    (fun x => (le_abs_self _).trans (physicalFORSPotential_abs_le B u τ hB score hs g D x))

private theorem integral_diff_sq_bounded (P : Measure V) [IsProbabilityMeasure P]
    {h₁ h₀ : V → ℝ} (hm₁ : Measurable h₁) (hm₀ : Measurable h₀) {B : ℝ}
    (hb₁ : ∀ x,|h₁ x|≤B) (hb₀ : ∀ x,|h₀ x|≤B) :
    Integrable (fun x => (h₁ x-h₀ x)^2) P :=
  CCDR.fors_integrable_of_bound P ((hm₁.sub hm₀).pow_const 2) (b:=(2*B)^2)
    (fun x => by
      rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans ((add_le_add (hb₁ x) (hb₀ x)).trans_eq (two_mul B).symm)) 2)

private theorem diff_sq_bounded {h₁ h₀ : V → ℝ} {B : ℝ}
    (hb₁ : ∀ x,|h₁ x|≤B) (hb₀ : ∀ x,|h₀ x|≤B) (x : V) :
    (h₁ x-h₀ x)^2≤(2*B)^2 := by
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub _ _).trans ((add_le_add (hb₁ x) (hb₀ x)).trans_eq (two_mul B).symm)) 2

/-- The two changes in the actual clipped potential, one in the auxiliary
anchor and the other in the score, paid respectively from the physical
Gaussian mean displacement and a bounded score cost under the true law. -/
theorem physicalFORSPotential_diff_sq_le (B u : ℝ) (hB : 0<B) {τ : ℝ} (hτ : 0<τ)
    (P : Measure V) [IsProbabilityMeasure P]
    (score₀ score₁ : ℝ → V → V)
    (hs₀ : Measurable (Function.uncurry score₀)) (hs₁ : Measurable (Function.uncurry score₁))
    (g₀ g₁ D₀ D₁ : V)
    (hfin : klDiv P (physicalFORSClippedLaw B u τ score₀ g₀ D₀) ≠ ∞) :
    let R := physicalFORSClippedLaw B u τ score₀ g₀ D₀
    let h₀ := physicalFORSPotential B u τ score₀ g₀ D₀
    let h₁ := physicalFORSPotential B u τ score₁ g₁ D₁
    let C := physicalFORSClippedScoreCost B τ (physicalFORSDeltaField u score₀ score₁ D₀ D₁)
    (∫ x,(h₁ x-h₀ x)^2 ∂R) ≤ 16*B^2*(‖g₁-g₀‖^2/τ) +
      4*Real.exp (4*B)*((∫ x,C x ∂P)+(2*B)^2*(klDiv P R).toReal) := by
  intro R h₀ h₁ C
  let G := CCDR.forsGaussian g₀ τ
  let hₘ := physicalFORSPotential B u τ score₁ g₀ D₁
  let S := ‖g₁-g₀‖^2/τ
  let Z := fun x => (hₘ x-h₀ x)^2
  let _ : IsProbabilityMeasure R := physicalFORSClippedLaw_prob B u τ hB score₀ hs₀ g₀ D₀
  have hm₀ : Measurable h₀ := physicalFORSPotential_measurable B u τ hB score₀ hs₀ _ _
  have hmₘ : Measurable hₘ := physicalFORSPotential_measurable B u τ hB score₁ hs₁ _ _
  have hm₁ : Measurable h₁ := physicalFORSPotential_measurable B u τ hB score₁ hs₁ _ _
  have hb₀ : ∀ x,|h₀ x|≤B := physicalFORSPotential_abs_le B u τ hB score₀ hs₀ _ _
  have hbₘ : ∀ x,|hₘ x|≤B := physicalFORSPotential_abs_le B u τ hB score₁ hs₁ _ _
  have hb₁ : ∀ x,|h₁ x|≤B := physicalFORSPotential_abs_le B u τ hB score₁ hs₁ _ _
  have hC : Measurable C := physicalFORSClippedScoreCost_measurable B τ
    (physicalFORSDeltaField_measurable u score₀ score₁ hs₀ hs₁ D₀ D₁)
  have hC0 : ∀ x,0≤C x := physicalFORSClippedScoreCost_nonneg B hτ.le _
  have hCB : ∀ x,C x≤(2*B)^2 := physicalFORSClippedScoreCost_le B τ _
  have hsA (x : V) : (h₁ x-hₘ x)^2 ≤ 8*B^2*S := by
    have h := physicalFORSPotential_anchor_shift_sq B u hB hτ score₁ hs₁ g₁ g₀ D₁ x
    change (h₁ x-hₘ x)^2 ≤ _ at h
    exact h.trans_eq (by dsimp only [S]; ring)
  have hPt (x : V) : (h₁ x-h₀ x)^2 ≤ 16*B^2*S + 2*Z x := by
    dsimp only [Z]
    nlinarith only [hsA x, sq_nonneg (h₁ x-hₘ x-(hₘ x-h₀ x))]
  have hzi : Integrable Z R := integral_diff_sq_bounded R hmₘ hm₀ hbₘ hb₀
  have hSplit := integral_mono (integral_diff_sq_bounded R hm₁ hm₀ hb₁ hb₀)
    ((integrable_const (16*B^2*S)).add (hzi.const_mul 2)) hPt
  change (∫ x,(h₁ x-h₀ x)^2 ∂R) ≤ (∫ x,16*B^2*S+2*Z x ∂R) at hSplit
  rw [integral_add (integrable_const (16*B^2*S)) (hzi.const_mul 2),
    integral_const,probReal_univ,one_smul,integral_const_mul] at hSplit
  have hZ : (∫ x,Z x ∂R) ≤ Real.exp (2*B)*(∫ x,Z x ∂G) :=
    (CCDR.fors_bounded_tilt_cost G hm₀ hb₀ ((hmₘ.sub hm₀).pow_const 2)
      (fun x => sq_nonneg (hₘ x-h₀ x)) (diff_sq_bounded hbₘ hb₀)).1
  have hZG : (∫ x,Z x ∂G) ≤ ∫ x,C x ∂G :=
    physicalFORSPotential_same_anchor_sq B u hB hτ.le score₀ score₁ hs₀ hs₁ g₀ D₀ D₁
  have hCR : (∫ x,C x ∂G) ≤ Real.exp (2*B)*(∫ x,C x ∂R) :=
    (CCDR.fors_bounded_tilt_cost G hm₀ hb₀ hC hC0 hCB).2
  have hCP : (∫ x,C x ∂R) ≤ 2*(∫ x,C x ∂P)+2*(2*B)^2*(klDiv P R).toReal :=
    CCDR.fors_bounded_cost_reference_le P R hfin C hC (by positivity) hC0 hCB
  have h2 : (∫ x,Z x ∂R) ≤ Real.exp (2*B) *
        (Real.exp (2*B)*(2*(∫ x,C x ∂P)+2*(2*B)^2*(klDiv P R).toReal)) :=
    hZ.trans (mul_le_mul_of_nonneg_left
      (hZG.trans (hCR.trans (mul_le_mul_of_nonneg_left hCP (Real.exp_nonneg _)))) (Real.exp_nonneg _))
  rw [←mul_assoc,←Real.exp_add,show 2*B+2*B=4*B by ring] at h2
  linarith only [hSplit,h2]

/-- Separate, explicit constants rather than unspecified factors depending on B. -/
def physicalFORSKLBaseConstant (B : ℝ) : ℝ := 4+16*Real.exp (6*B)*(2*B)^2
def physicalFORSKLMeanConstant (B : ℝ) : ℝ := Real.exp (4*B)+64*B^2*Real.exp (2*B)
def physicalFORSKLCostConstant (B : ℝ) : ℝ := 16*Real.exp (6*B)

set_option maxHeartbeats 4300000 in
/-- The pointwise F.2 estimate before expanding the two adjacent heat-clock
score errors. All quantities other than the input KL are bounded costs or
explicit displacement; the output forward KL is finite whenever input is. -/
theorem physicalFORSClippedLaw_kl_transfer_finite (B u : ℝ) (hB : 0<B) {τ : ℝ} (hτ : 0<τ)
    (P : Measure V) [IsProbabilityMeasure P]
    (score₀ score₁ : ℝ → V → V)
    (hs₀ : Measurable (Function.uncurry score₀)) (hs₁ : Measurable (Function.uncurry score₁))
    (g₀ g₁ D₀ D₁ : V)
    (hfin : klDiv P (physicalFORSClippedLaw B u τ score₀ g₀ D₀) ≠ ∞) :
    let R₀ := physicalFORSClippedLaw B u τ score₀ g₀ D₀
    let R₁ := physicalFORSClippedLaw B u τ score₁ g₁ D₁
    let C := physicalFORSClippedScoreCost B τ (physicalFORSDeltaField u score₀ score₁ D₀ D₁)
    klDiv P R₁ ≠ ∞ ∧ (klDiv P R₁).toReal ≤
      physicalFORSKLBaseConstant B*(klDiv P R₀).toReal +
      physicalFORSKLMeanConstant B*(‖g₁-g₀‖^2/τ) +
      physicalFORSKLCostConstant B*(∫ x,C x ∂P) := by
  intro R₀ R₁ C
  let h₀ := physicalFORSPotential B u τ score₀ g₀ D₀
  let h₁ := physicalFORSPotential B u τ score₁ g₁ D₁
  have m₀ : Measurable h₀ := physicalFORSPotential_measurable B u τ hB score₀ hs₀ g₀ D₀
  have m₁ : Measurable h₁ := physicalFORSPotential_measurable B u τ hB score₁ hs₁ g₁ D₁
  obtain ⟨hfin',h⟩ := CCDR.fors_kl_gaussian_tilt_transfer_finite P g₀ g₁ hτ h₀ h₁ m₀ m₁ hB.le
    (physicalFORSPotential_abs_le B u τ hB score₀ hs₀ g₀ D₀)
    (physicalFORSPotential_abs_le B u τ hB score₁ hs₁ g₁ D₁) hfin
  have h₂ := physicalFORSPotential_diff_sq_le B u hB hτ P score₀ score₁ hs₀ hs₁ g₀ g₁ D₀ D₁ hfin
  change (∫ x,(h₁ x-h₀ x)^2 ∂R₀) ≤ 16*B^2*(‖g₁-g₀‖^2/τ) +
    4*Real.exp (4*B)*((∫ x,C x ∂P)+(2*B)^2*(klDiv P R₀).toReal) at h₂
  change (klDiv P R₁).toReal ≤ 4*(klDiv P R₀).toReal+
    4*Real.exp (2*B)*(∫ x,(h₁ x-h₀ x)^2 ∂R₀)+Real.exp (4*B)*(‖g₀-g₁‖^2/τ) at h
  rw [norm_sub_rev g₀ g₁] at h
  refine ⟨hfin', h.trans ?_⟩
  calc
    _ ≤ 4*(klDiv P R₀).toReal + 4*Real.exp (2*B)*
        (16*B^2*(‖g₁-g₀‖^2/τ) + 4*Real.exp (4*B)*((∫ x,C x ∂P)+(2*B)^2*(klDiv P R₀).toReal)) +
        Real.exp (4*B)*(‖g₁-g₀‖^2/τ) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ (show 0≤4*Real.exp (2*B) by positivity))) le_rfl
    _ = _ := by
      unfold physicalFORSKLBaseConstant physicalFORSKLMeanConstant physicalFORSKLCostConstant
      rw [show 6*B=2*B+4*B by ring,Real.exp_add]
      ring

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
