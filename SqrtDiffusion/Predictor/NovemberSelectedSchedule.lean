import SqrtDiffusion.Predictor.NovemberSelectedScalarMargins

/-! Actual selected-level schedule: the fixed step constant exists and the
retained-start scalar hypotheses all follow from the paper parameter choices. -/
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- All numerical margins admit one positive step constant, chosen solely
from the fixed cap constants. No dependence on dimension, level or rounds. -/
theorem exists_stepSmall {f w c : ℝ} (hf : 1 ≤ f) (hw : 0 ≤ w) (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ StepSmall f w c ρ := by
  have hf₀ : 0 ≤ f := le_trans (by norm_num) hf
  have hv : 0 ≤ velCoeff f w := by unfold velCoeff; positivity
  have hb : 0 ≤ pairCoeff f w := by unfold pairCoeff absCoeff; positivity
  have hm : 0 ≤ slopeCoeff f := by unfold slopeCoeff; positivity
  have hl : 0 ≤ lipCoeff f w := by unfold lipCoeff; positivity
  have hd : 0 ≤ derivCoeff f w := by unfold derivCoeff; positivity
  have hj : 0 ≤ jacCoeff f w := by unfold jacCoeff; positivity
  have h96 : 0 ≤ 96/c := by positivity
  have h260 : 0 ≤ 260/c := by positivity
  let b := 1 + 96/c + 260/c + slopeCoeff f + pairCoeff f w + velCoeff f w +
    48*lipCoeff f w + 5*jacCoeff f w
  have h1b : 1 ≤ b := by dsimp [b]; linarith only [hm,hb,hv,hl,hj,h96,h260]
  have h0b : 0 < b := lt_of_lt_of_le (by norm_num) h1b
  have h1 : b⁻¹ ≤ 1 := inv_le_one_iff₀.mpr (Or.inr h1b)
  have hden (n : ℝ) (h : n/c ≤ b) : n*b⁻¹ ≤ c :=
    (mul_inv_le_iff₀ h0b).mpr (by linarith only [(div_le_iff₀ hc).mp h])
  refine ⟨b⁻¹, inv_pos.mpr h0b, ?_⟩
  constructor
  · exact h1
  · apply hden; dsimp [b]; linarith only [hm,hb,hv,hl,hj,h260]
  · apply (mul_inv_le_iff₀ h0b).mpr; dsimp [b]; linarith only [hm,hb,hv,hl,hj,h96,h260]
  · apply (mul_inv_le_iff₀ h0b).mpr; dsimp [b]; linarith only [hm,hb,hv,hl,hj,h96,h260]
  · apply (mul_inv_le_iff₀ h0b).mpr; dsimp [b]; linarith only [hm,hb,hv,hl,hj,h96,h260]
  · apply (mul_inv_le_iff₀ h0b).mpr; dsimp [b]; linarith only [hm,hb,hv,hj,h96,h260]
  · apply (mul_inv_le_iff₀ h0b).mpr; dsimp [b]; linarith only [hm,hb,hv,hl,h96,h260]
  · have bound : 260*b⁻¹ ≤ c := hden _ (by dsimp [b]; linarith only [hm,hb,hv,hl,hj,h96])
    have hs := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr h0b.le)
    nlinarith only [hs,bound]

/-- All nongeneric scalar inputs to the source-retention lemma. The only
scale-dependent assumptions are upper bounds on the paper's two normalized
quantities, the level range and the specified high-moment choice. -/
theorem gates_of_selected_schedule {p h γ τ ℓ lev D f w k₀ a ρ c : ℝ}
    (hp : 4 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hγₛ : γ ≤ 1/16)
    (hτ : 0 ≤ τ) (hτh : τ ≤ h) (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hk₀ : 0 < k₀) (ha : 0 ≤ a) (haf : a ≤ 1/360)
    (haK : 2*a^2 ≤ k₀) (hc : 0 < c) (hρ : StepSmall f w c ρ)
    (hbud : p*h*lev ≤ (4/5)*ρ) (hℓ : 0 ≤ ℓ)
    (hmoment : 6*(ℓ+1+Real.log (2+D)) ≤ p)
    (hx : ℓ/p ≤ 1/5120) (hxa : ℓ/p ≤ a^2/(11520*f)) :
    let small := (2+2*Real.exp 2)*(2*Real.exp (4*ℓ/p)-2)
    let T := Real.sqrt (Real.exp (2-p)*((4/3:ℝ)^p*Real.exp ℓ))
    small ≤ 1/16 ∧ a*Real.sqrt lev ≤ Real.sqrt (k₀*D) ∧
      Gates (h+2*γ*(h+τ)) p (Real.exp 1) (1/2) c (a*Real.sqrt lev) (f*lev) (w*D)
        (Real.sqrt lev) (k₀*D) (meshCoeff c*p*(k₀*D))⁻¹
        (velCoeff f w*lev) (absCoeff f w*lev) T (4*small) := by
  dsimp only
  have hp0 : 0 < p := by linarith only [hp]
  have hf0 : 0 < f := by linarith only [hf]
  have hl0 : 0 ≤ lev := by linarith only [hlev]
  have hd0 : 0 ≤ D := by linarith only [hD]
  have hs := small_cap (div_nonneg hℓ hp0.le) hf0 hx hxa
  dsimp only at hs
  rw [← mul_div_assoc] at hs
  obtain ⟨hH,hbudget⟩ := tapered_step hh hτ hτh hγ hγₛ hp0.le hl0 hbud
  refine ⟨hs.1, amplitude_le_radius ha hl0 hd0 hlevD haK, ?_⟩
  exact gates_of_normalized_step hp hH hlev hD hf hw hk₀ ha haf hc hρ hbudget
    (tail_cap hD hℓ hmoment) (Real.sqrt_nonneg _) hs.2.1 hs.2.2.1 hs.2.2.2

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
