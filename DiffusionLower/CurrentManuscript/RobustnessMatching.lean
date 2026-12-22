import DiffusionLower.CurrentManuscript.RobustnessPrecision

/-! The robustness matching range uses the identical literal public minimax quantity. -/

noncomputable section
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching

theorem robustness_public_matching_bounds :
    ∃ g c C : ℝ, 0 < g ∧ 0 < c ∧ 0 < C ∧ ∀ C₀ : ℝ, 0 < C₀ →
      ∀ (d : ℕ) (δ ε B : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1/16 → 0 < B →
      let L := Real.log ((d:ℝ)/(δ*ε))
      let esc := robustnessScale C₀*ε/B
      let Lsc := Real.log (Real.exp 1*B/(robustnessScale C₀*ε))
      let M := max 1 (max (Real.sqrt ((d:ℝ)/Lsc)) ((d:ℝ)/(2*C₀*B^2)))
      (robustnessScale C₀/g)*Real.sqrt L ≤ B →
      ENNReal.ofReal (c*M) ≤ ambientQueryComplexity d δ esc ε ∧
      ambientQueryComplexity d δ esc ε ≤
        ENNReal.ofReal (C*L^12*max (Real.sqrt d) ((d:ℝ)/(2*C₀*B^2))) ∧
      ∀ A : ℝ, 0 ≤ A → min (d:ℝ) Lsc ≤ L^A →
        ambientQueryComplexity d δ esc ε ≤ ENNReal.ofReal (C*L^(12+A/2)*M) := by
  obtain ⟨g,c,C,hg,hc,hC,h⟩ := ambient_queryComplexity_matching
  refine ⟨g,c,C,hg,hc,hC,?_⟩
  intro C₀ hC₀ d δ ε B hd hδ hδ' hε hε' hB L esc Lsc M hFloor
  have hL : 1 ≤ L := matchingLog_ge_one hd hδ hδ' hε hε'
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have he : 0 < esc := div_pos (mul_pos (robustnessScale_pos hC₀) hε) hB
  have hgate : esc ≤ g*ε/Real.sqrt L := by
    have hh : robustnessScale C₀*Real.sqrt L ≤ g*B := by
      calc
        _ = g*((robustnessScale C₀/g)*Real.sqrt L) := by field_simp
        _ ≤ g*B := mul_le_mul_of_nonneg_left hFloor hg.le
    calc
      _ = ε*(robustnessScale C₀/B) := by dsimp [esc]; ring
      _ ≤ ε*(g/Real.sqrt L) := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hB hroot).mpr hh) hε.le
      _ = _ := by ring
  have hsc : Real.log (Real.exp 1/esc)=Lsc := by
    dsimp [esc,Lsc]
    congr 1
    field_simp
  have hratio : (d:ℝ)*esc^2/ε^2=(d:ℝ)/(2*C₀*B^2) := by
    dsimp [esc]
    rw [div_pow,mul_pow,robustnessScale_sq hC₀]
    field_simp
  have hh := h d δ ε esc hd hδ hδ' hε hε' he hgate
  simpa only [hsc,hratio] using hh

theorem robustness_matching_polynomial_dimension :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧ ∀ (C₀ A : ℝ), 0 < C₀ → 0 ≤ A →
      ∀ (d : ℕ) (δ ε B : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1/16 → 0 < B →
      let L := Real.log ((d:ℝ)/(δ*ε))
      let esc := robustnessScale C₀*ε/B
      let Lsc := Real.log (Real.exp 1*B/(robustnessScale C₀*ε))
      (robustnessScale C₀/g)*Real.sqrt L ≤ B → (d:ℝ) ≤ L^A →
      ambientQueryComplexity d δ esc ε ≤ ENNReal.ofReal (C*L^(12+A/2)*
        max 1 (max (Real.sqrt ((d:ℝ)/Lsc)) ((d:ℝ)/(2*C₀*B^2)))) := by
  obtain ⟨g,c,C,hg,_hc,hC,h⟩ := robustness_public_matching_bounds
  refine ⟨g,C,hg,hC,?_⟩
  intro C₀ A hC₀ hA d δ ε B hd hδ hδ' hε hε' hB L esc Lsc hFloor hDim
  have hh := h C₀ hC₀ d δ ε B hd hδ hδ' hε hε' hB hFloor
  exact hh.2.2 A hA ((min_le_left _ _).trans hDim)

theorem robustness_matching_exponential_precision :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧ ∀ (C₀ A : ℝ), 0 < C₀ → 0 ≤ A →
      ∃ p : ℝ, 0 < p ∧ ∀ (d : ℕ) (δ ε B : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 →
        0 < ε → ε ≤ 1/16 → 0 < B →
      let L := Real.log ((d:ℝ)/(δ*ε))
      let esc := robustnessScale C₀*ε/B
      let Lsc := Real.log (Real.exp 1*B/(robustnessScale C₀*ε))
      (robustnessScale C₀/g)*Real.sqrt L ≤ B → B ≤ Real.exp (L^A) →
      ambientQueryComplexity d δ esc ε ≤ ENNReal.ofReal (C*L^(12+p/2)*
        max 1 (max (Real.sqrt ((d:ℝ)/Lsc)) ((d:ℝ)/(2*C₀*B^2)))) := by
  obtain ⟨g,c,C,hg,_hc,hC,h⟩ := robustness_public_matching_bounds
  refine ⟨g,C,hg,hC,?_⟩
  intro C₀ A hC₀ hA
  obtain ⟨p,hp,hpRange⟩ := robustness_precision_matching_range hC₀ hA
  refine ⟨p,hp,?_⟩
  intro d δ ε B hd hδ hδ' hε hε' hB L esc Lsc hFloor hCap
  have hh := h C₀ hC₀ d δ ε B hd hδ hδ' hε hε' hB hFloor
  exact hh.2.2 p hp.le (hpRange d δ ε B hd hδ hδ' hε hε' hB hCap)

end DiffusionLower.CurrentManuscript.PublicPolicy
