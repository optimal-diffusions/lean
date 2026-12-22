import DiffusionLower.Revision20261203.PreprocessingRemark38Degenerate

/-! Complete uniform-original (3.15) conclusion on the two
exponentially small branches. No square-root lower-bound supplier
from Appendix A.7 is needed on these branches. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {d N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def remark38PrepayExponent : ℝ := min (labeledAbsRate/2) (1/256)

theorem remark38PrepayExponent_pos : 0<remark38PrepayExponent :=
  lt_min (by positivity [labeledAbsRate_pos]) (by norm_num)

theorem remark38PrepayExponent_lt : remark38PrepayExponent<labeledAbsRate :=
  (min_le_left _ _).trans_lt (by linarith only [labeledAbsRate_pos])

theorem remark38PrepayExponent_le_floor : remark38PrepayExponent≤(1/256:ℝ) := min_le_right _ _

def remark38DegenerateRegime (d : ℝ) (useH : Bool) (α esc : ℝ) : Prop :=
  remark38Tolerance useH α≤exp (-(labeledAbsRate*d)) ∨
    esc^2≤exp (-(2*labeledAbsRate*d))

theorem original_remark38_degenerate_full_rate :
    ∃ d₀ : ℕ, ∃ c α₀ : ℝ, 0<c ∧ 0<α₀ ∧ α₀≤1/64 ∧
      ∀ (d N : ℕ) (_ : d₀≤d)
      (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ) (kind : TrainingKind)
      (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
      (useH : Bool) (δ esc α C : ℝ) (_ : 0<δ) (_ : δ≤1) (_ : 0≤esc) (_ : 0<α) (_ : α≤α₀)
      (_ : 3072≤C) (P q : ℝ≥0∞)
      (_ : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (remark38PrepayExponent*d)))
      (_ : remark38DegenerateRegime d useH α esc),
      OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh useH α P q →
      ENNReal.ofReal (c*remark38Rate d esc (remark38Tolerance useH α))≤q := by
  obtain ⟨dF,cF,αF,hcF,hαF,hFloor⟩ := original_exact_score_universal_fresh_floor (Ω:=Ω) (Λ:=Λ) (S:=S)
  obtain ⟨dM,hMargins⟩ := original_remark38_budget_margins labeledAbsRate_pos remark38PrepayExponent_lt
  let α₀ := min αF (min remark38AbsTinyCap (1/64:ℝ))
  have hα₀ : 0<α₀ := lt_min hαF (lt_min remark38AbsTinyCap_pos (by norm_num))
  let C₁ := max (sqrt (labeledAbsRate/4)⁻¹) (sqrt labeledAbsRate⁻¹)
  let C₂ := max (max (163840/labeledAbsRate) ((11520/exp (-64))/labeledAbsRate)) labeledAbsRate⁻¹
  let R := max 1 (max C₁ C₂)
  have hR : 0<R := zero_lt_one.trans_le (le_max_left _ _)
  let c := cF/R
  have hc : 0<c := div_pos hcF hR
  refine ⟨max dF dM,c,α₀,hc,hα₀,(min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro d N hd A F kind offline fresh hOff hOn useH δ esc α C hδ hδ1 he hα hαcap hC P q hBudget hReg HG
  have hF : dF≤d := (le_max_left _ _).trans hd
  have hM : dM≤d := (le_max_right _ _).trans hd
  obtain ⟨hd1,hLarge,hB,hE⟩ := hMargins d hM
  have hd1R : (1:ℝ)≤d := by exact_mod_cast hd1
  have H := HG.restrict hδ hC
  have hBudget₀ : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp ((d:ℝ)/256)) := by
    rw [div_eq_inv_mul]
    exact remark38_count_budget_mono (by simpa only [one_div] using remark38PrepayExponent_le_floor) hBudget
  have hf : ENNReal.ofReal cF≤q :=
    hFloor d N hF A F kind offline fresh useH δ esc hδ hδ1 P q hBudget₀
      H.offline_bound H.fresh_bound (fun I hI => (H.loss_bound I hI).trans (hαcap.trans (min_le_left _ _)))
  let u := remark38Tolerance useH α
  have hUpper : remark38Middle d esc≤C₁ ∧ remark38Bulk d esc u≤C₂ := by
    by_cases hT : u≤exp (-(labeledAbsRate*d))
    · have hta : α≤remark38AbsTinyCap := hαcap.trans ((min_le_right _ _).trans (min_le_left _ _))
      obtain ⟨h1,h2⟩ := original_remark38_tiny_protocol_terms useH A F kind offline fresh
        hδ hδ1 hd1 he labeledAbsRate_pos hC hα hta hT hLarge ⟨hB,hE⟩ hBudget HG
      exact ⟨h1.trans (le_max_left _ _),h2.trans (le_max_left _ _)⟩
    · have hS : esc^2≤exp (-(2*labeledAbsRate*d)) := hReg.resolve_left hT
      have h := remark38_small_score_moderate_tolerance hd1R labeledAbsRate_pos he (le_of_lt (lt_of_not_ge hT)) hS
      exact ⟨h.1.trans (le_max_right _ _),h.2.trans (le_max_right _ _)⟩
  have hR' : remark38Rate d esc u≤R :=
    max_le (le_max_left _ _) ((max_le_max hUpper.1 hUpper.2).trans (le_max_right _ _))
  refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hR' hc.le)).trans ?_
  rw [show c*R=cF by unfold c; exact div_mul_cancel₀ cF hR.ne']
  exact hf

end
end DiffusionLower.Revision20261203
