import DiffusionLower.CurrentManuscript.MatchingMinimax
import SqrtDiffusion.CurrentMatching.Robustness

/-! Price of robustness for the same literal public policies and arbitrary entire-field output maps. -/

noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Set
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript.PublicPolicy
open SqrtDiffusion.CurrentMatching

theorem robustness_public_product :
    ∃ c : ℝ, 0 < c ∧ ∀ (C₀ : ℝ), 0 < C₀ →
      ∀ (d : ℕ) (δ ε B : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1/10 → 0 < B →
      let esc := robustnessScale C₀*ε/B
      ∀ (κ : Policy d) [IsMarkovKernel κ] (S : Set (Input d d δ esc)),
        allTimeScoreClass d d δ esc ⊆ S → ∀ hterm : terminatesOn κ S,
        squaredHellingerOn κ S hterm ≤ C₀*((robustnessScale C₀*ε)^2+B^2*esc^2) →
        ENNReal.ofReal ((c/(2*C₀))*(d:ℝ)) ≤ countOn κ S*ENNReal.ofReal (B^2) ∧
        ∀ K : ℝ, 0 < K → countOn κ S ≤ ENNReal.ofReal (K*Real.sqrt d) →
          Real.sqrt (c/(2*C₀*K))*Real.sqrt (Real.sqrt d) ≤ B := by
  obtain ⟨c,hc,hquery⟩ := accuracy_dependent_query
  refine ⟨c,hc,?_⟩
  intro C₀ hC d δ ε B hd hδ hδ' hε hε' hB esc κ _ S hClass hterm hRob
  have he : 0 < esc := div_pos (mul_pos (robustnessScale_pos hC) hε) hB
  have hH : squaredHellingerOn κ S hterm ≤ ε^2 :=
    hRob.trans_eq (robustness_accuracy_calibration hC hB.ne')
  have hq := hquery d δ esc ε hd hδ hδ' he.le hε hε' κ S hClass hterm hH
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp := robustness_product_extended hC hc.le hd0.le hε.ne' hB hq
  refine ⟨hp,?_⟩
  intro K hK hBudget
  have hfinite : countOn κ S ≠ ⊤ := ne_of_lt (hBudget.trans_lt ENNReal.ofReal_lt_top)
  have hprod := ENNReal.toReal_mono (ENNReal.mul_ne_top hfinite ENNReal.ofReal_ne_top) hp
  rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg B)] at hprod
  have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hBudget
  rw [ENNReal.toReal_ofReal (by positivity)] at hb
  exact squareRoot_budget_amplification hC hc.le hd0 hB.le hK hprod hb

theorem robustness_field_amplification {d : ℕ} (hd : 1 ≤ d) {C₀ δ ε B : ℝ}
    (hC : 0 < C₀) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1/10) (hB : 0 < B)
    (F : Field d → ProbabilityMeasure (Euc d))
    (hF : ∀ I ∈ allTimeScoreClass d d δ (robustnessScale C₀*ε/B),
      squaredHellinger I.target (F I.field : Measure (Euc d)) ≤
        C₀*((robustnessScale C₀*ε)^2+B^2*(robustnessScale C₀*ε/B)^2)) :
    (robustnessScale C₀/Real.sqrt currentNecessaryHellingerConstant)*
      Real.sqrt (Real.log ((d:ℝ)/(δ*ε))) ≤ B := by
  let esc := robustnessScale C₀*ε/B
  have he : 0 < esc := div_pos (mul_pos (robustnessScale_pos hC) hε) hB
  have hfull : ∀ I ∈ allTimeEstimatorClass d d δ esc 129,
      squaredHellinger I.target (F I.field : Measure (Euc d)) ≤ ε^2 := by
    intro I hI
    exact (hF I hI.1).trans_eq (robustness_accuracy_calibration hC hB.ne')
  have hn := necessary_accuracy_field_hellinger hd hδ hδ' he.le hε hε' (by norm_num : (129:ℝ) ≤ 129) F hfull
  have hL := (physical_accuracy_log_pos hd hδ hδ' hε hε').2
  have hr : 0 < Real.sqrt currentNecessaryHellingerConstant := Real.sqrt_pos.mpr currentNecessaryHellingerConstant_pos
  have hb := (le_div_iff₀ (Real.sqrt_pos.mpr hL)).mp hn
  have hNec : (Real.sqrt currentNecessaryHellingerConstant)⁻¹*esc*
      Real.sqrt (Real.log ((d:ℝ)/(δ*ε))) ≤ ε := by
    calc
      _ = (Real.sqrt currentNecessaryHellingerConstant)⁻¹*(esc*Real.sqrt (Real.log ((d:ℝ)/(δ*ε)))) := by ring
      _ ≤ (Real.sqrt currentNecessaryHellingerConstant)⁻¹*(Real.sqrt currentNecessaryHellingerConstant*ε) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ε := by field_simp
  have hh := robustness_amplification_floor hC hε hB hNec
  convert hh using 1
  ring

theorem robustness_public_sufficiency :
    ∃ g C : ℝ, 0 < g ∧ 0 < C ∧ ∀ (C₀ : ℝ), 0 < C₀ →
      ∀ (d : ℕ) (δ ε B : ℝ), 1 ≤ d → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1/16 → 0 < B →
      let L := Real.log ((d:ℝ)/(δ*ε))
      let esc := robustnessScale C₀*ε/B
      (robustnessScale C₀/g)*Real.sqrt L ≤ B →
      ∃ K : MarkovPolicy d, ∀ S : Set (Input d d δ esc), Feasible K ε S ∧
        count K S ≤ ENNReal.ofReal (C*L^12*max (Real.sqrt d) ((d:ℝ)/(2*C₀*B^2))) := by
  obtain ⟨g,C,hg,hC,hupper⟩ := public_hellinger_matching_upper
  refine ⟨g,C,hg,hC,?_⟩
  intro C₀ hC₀ d δ ε B hd hδ hδ' hε hε' hB L esc hFloor
  have hL : 1 ≤ L := matchingLog_ge_one hd hδ hδ' hε hε'
  have hroot : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
  have hgate : esc ≤ g*ε/Real.sqrt L := by
    have hh : robustnessScale C₀*Real.sqrt L ≤ g*B := by
      calc
        _ = g*((robustnessScale C₀/g)*Real.sqrt L) := by field_simp
        _ ≤ g*B := mul_le_mul_of_nonneg_left hFloor hg.le
    calc
      _ = ε*(robustnessScale C₀/B) := by dsimp [esc]; ring
      _ ≤ ε*(g/Real.sqrt L) := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hB hroot).mpr hh) hε.le
      _ = _ := by ring
  have he : 0 ≤ esc := by dsimp [esc]; positivity [robustnessScale_pos hC₀]
  obtain ⟨K,hK⟩ := hupper d hd d δ ε esc (by exact_mod_cast hd) le_rfl hδ hδ' hε hε' he hgate
  have hratio : (d:ℝ)*esc^2/ε^2=(d:ℝ)/(2*C₀*B^2) := by
    dsimp [esc]
    rw [div_pow,mul_pow,robustnessScale_sq hC₀]
    field_simp
  refine ⟨K,?_⟩
  intro S
  simpa only [hratio] using hK S

end DiffusionLower.CurrentManuscript.PublicPolicy
