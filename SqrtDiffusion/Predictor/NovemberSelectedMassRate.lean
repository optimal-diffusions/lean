import SqrtDiffusion.Predictor.NovemberSelectedMassMargins
import Mathlib.Basic.ENNReal.Inv

/-! The entire RHS of the finite selected-level exclusion theorem, with the
literal ceiling grid and both exponentials, is bounded by C·N·D·exp(3−ℓ).
This concerns scalar arithmetic only, not the suppliers of the starting caps. -/
noncomputable section
open scoped ENNReal
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins

/-- Arithmetic in the codomain of the nominal exceptional-volume bound. -/
theorem rescale_nominal {j N : ℕ} {D g t t₀ B B₀ ℓ : ℝ}
    (hgrid : (j:ℝ)^2 ≤ g^2*D) (ht : t ≤ t₀) (hB : B ≤ B₀) :
    let C := max (ENNReal.ofReal (Real.exp t)) (2*ENNReal.ofReal (Real.exp (B/2)))
    (N:ℝ≥0∞)*((j*j:ℕ):ℝ≥0∞)*(C/ENNReal.ofReal (Real.exp (ℓ-3))) ≤
      (N:ℝ≥0∞)*ENNReal.ofReal D*
        ENNReal.ofReal (g^2*(max (Real.exp t₀) (2*Real.exp (B₀/2))))*
        ENNReal.ofReal (Real.exp (3-ℓ)) := by
  dsimp only
  let C₀ := max (Real.exp t₀) (2*Real.exp (B₀/2))
  have hgrid' : ((j*j:ℕ):ℝ≥0∞) ≤ ENNReal.ofReal (g^2*D) := by
    rw [← ENNReal.ofReal_natCast]; apply ENNReal.ofReal_le_ofReal
    rw [Nat.cast_mul]; simpa only [sq] using hgrid
  have hC : max (ENNReal.ofReal (Real.exp t)) (2*ENNReal.ofReal (Real.exp (B/2))) ≤ ENNReal.ofReal C₀ := by
    apply max_le
    · exact ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr ht).trans (le_max_left ..))
    · have hreal : 2*Real.exp (B/2) ≤ C₀ := le_trans (by gcongr) (le_max_right ..)
      have hcast := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at hcast
      exact hcast
  have hi : (ENNReal.ofReal (Real.exp (ℓ-3)))⁻¹ = ENNReal.ofReal (Real.exp (3-ℓ)) := by
    rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg]
    congr 2; ring
  rw [div_eq_mul_inv,hi]
  calc _ ≤ (N:ℝ≥0∞)*ENNReal.ofReal (g^2*D)*(ENNReal.ofReal C₀*ENNReal.ofReal (Real.exp (3-ℓ))) := by gcongr
       _ = (N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (g^2*C₀)*ENNReal.ofReal (Real.exp (3-ℓ)) := by
            rw [ENNReal.ofReal_mul (sq_nonneg g),ENNReal.ofReal_mul (sq_nonneg g)]; ac_rfl

/-- Real constant multiplying N·D·exp(3−ℓ), independent of the selected
level, ambient dimension, tolerance, step, and number of Picard rounds. -/
def rateCoeff (f w c k₀ a ρ : ℝ) : ℝ :=
  (2+4*meshCoeff c*k₀*ρ)^2 * max (Real.exp ((5/4)*meshCoeff c*k₀))
    (2*Real.exp (ρ^2*(4*k₀+576*a^2+6*(jacCoeff f w)^2+260*k₀/c)/2))

/-- Dotty's full nominal bound in the scalar choices of the November schedule.
One uses N=K_Pic+1 to include the zeroth round. The two h budgets come from
the maximum of the manuscript level and √D; the printed exponent is 3−ℓ. -/
theorem nominal_scalar_rate {p h γ τ lev D f w k₀ a ρ c ℓ : ℝ} (N : ℕ)
    (hp : 4 ≤ p) (hh : 0 ≤ h) (hγ : 0 ≤ γ) (hγₛ : γ ≤ 1/16)
    (hτ : 0 ≤ τ) (hτh : τ ≤ h) (hτp : τ ≤ 1/(p*D))
    (hlev : 1 ≤ lev) (hD : 1 ≤ D) (hf : 1 ≤ f) (hw : 0 ≤ w)
    (hk : 0 < k₀) (hc : 0 < c) (hρ : StepSmall f w c ρ)
    (hbud : p*h*lev ≤ (4/5)*ρ) (hbudD : p*h*Real.sqrt D ≤ (4/5)*ρ) :
    let H := h+2*γ*(h+τ)
    let scale := 4*p
    let e := Real.exp 1
    let K := k₀*D
    let F := f*lev
    let A := a*Real.sqrt lev
    let Bv := velCoeff f w*lev
    let D' := 2*(Bv*(1+(2*H)*F)+e*F)
    let M := (12/c+12)*p*K*(2*e+e^2)
    let J := scale*H*(4*F+2*e*D')
    let W' := (4*scale+16*scale^2)*H^2
    let B := 4*scale*H^2*K+scale^2*(2*e*(A*H))^2+6*J^2+W'*K/c
    let C := max (ENNReal.ofReal (Real.exp (M*((1+4*γ)*τ)))) (2*ENNReal.ofReal (Real.exp (B/2)))
    let mesh := (meshCoeff c*p*K)⁻¹
    let Jnet := Nat.ceil (4*H/mesh)+1
    (N:ℝ≥0∞)*((Jnet*Jnet:ℕ):ℝ≥0∞)*(C/ENNReal.ofReal (Real.exp (ℓ-3))) ≤
      (N:ℝ≥0∞)*ENNReal.ofReal D*ENNReal.ofReal (rateCoeff f w c k₀ a ρ)*ENNReal.ofReal (Real.exp (3-ℓ)) := by
  dsimp only
  have hp0 : 0 < p := by linarith only [hp]
  have hl0 : 0 ≤ lev := by linarith only [hlev]
  have hd0 : 0 < D := by linarith only [hD]
  obtain ⟨hH,hbudget⟩ := tapered_step hh hτ hτh hγ hγₛ hp0.le hl0 hbud
  have htrace := (tapered_step hh hτ hτh hγ hγₛ hp0.le (Real.sqrt_nonneg D) hbudD).2
  exact rescale_nominal (grid_sq_le hH hp0 hD hc hk htrace)
    (short_time_exponent_le hp0 hd0 hc hk.le hγ hγₛ hτ hτp)
    (mass_exponent_le hp hH hlev hD hf hw hk.le hc hρ hbudget htrace)

end SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
