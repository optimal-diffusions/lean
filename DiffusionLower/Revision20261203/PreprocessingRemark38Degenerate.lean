import DiffusionLower.Revision20261203.PreprocessingRemark38UniformProtocol

/-! The two rate terms in (3.15) are bounded where the score tolerance
or requested accuracy is exponentially small. These are deductions
from the actual two-phase protocol and matched physical training laws,
not additional hypotheses on the rates. -/
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2000000

variable {d N : ℕ} {Ω Λ S : Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def remark38AbsTinyCap : ℝ := min (exp (-64)/64) (1/4096)

theorem remark38AbsTinyCap_pos : 0<remark38AbsTinyCap :=
  lt_min (by positivity) (by norm_num)

theorem original_remark38_tiny_protocol_terms
    (useH : Bool) (A : OriginalPrep d N Ω S) (F : OriginalFresh d N S Λ)
    (kind : TrainingKind) (offline : Measure Ω) (fresh : Measure Λ)
    [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    {δ esc α a c C : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) (hd : 1≤d) (he : 0≤esc)
    (ha : 0<a) (hC : 3072≤C) (hα : 0<α) (hαb : α≤remark38AbsTinyCap)
    (hExp : remark38Tolerance useH α≤exp (-(a*d)))
    (hLarge : 2≤a*d)
    (hMargins : 8192≤exp ((a-c)*d) ∧
      max 81920 (11520/exp (-64))≤exp (a*d/2))
    {P q : ℝ≥0∞} (hBudget : (N:ℝ≥0∞)+P≤ENNReal.ofReal (exp (c*d)))
    (H : OriginalUniformGuarantees (δ:=δ) (esc:=esc) C A F kind offline fresh useH α P q) :
    remark38Middle d esc≤sqrt (a/4)⁻¹ ∧
      remark38Bulk d esc (remark38Tolerance useH α)≤max (163840/a) ((11520/exp (-64))/a) := by
  have hdR : (1:ℝ)≤d := by exact_mod_cast hd
  have hN := remark38_count_budget_N hBudget
  have h := H.restrict hδ hC
  have hα0 := hαb.trans (min_le_left (exp (-64)/64) (1/4096))
  cases useH
  · have hSmall : (N:ℝ)*(24*α)≤1/2 :=
      remark38_tiny_observation_budget (Nat.cast_nonneg _) (by norm_num) hN hExp
        ((by norm_num : (2:ℝ)*24≤8192).trans hMargins.1)
    have hα24 := hα0.trans (div_le_div_of_nonneg_left (exp_nonneg _) (by norm_num) (by norm_num : (24:ℝ)≤64))
    have H1 := actual_ambient_tiny_TV_necessary A F offline fresh hd hδ hδ1 hα hα24 hSmall kind h.loss_bound
    have hB := remark38_tiny_TV_terms hdR ha hδ hδ1 hα he hExp ((le_max_right _ _).trans hMargins.2) H1.le
    exact ⟨hB.1,hB.2.trans (le_max_right _ _)⟩
  · have hSmall : (N:ℝ)*(4096*α^2)≤1/2 :=
      remark38_tiny_observation_budget (Nat.cast_nonneg _) (by norm_num) hN hExp
        ((by norm_num : (2:ℝ)*4096≤8192).trans hMargins.1)
    have hα1 := hαb.trans (min_le_right (exp (-64)/64) (1/4096))
    have H1 := actual_ambient_tiny_ordinary_H_necessary A F offline fresh hd hδ hδ1 hα hα0 hα1 hSmall kind
      h.loss_bound
    have hB := remark38_tiny_H_terms hdR ha hδ hδ1 hα he hExp hLarge
      ((le_max_left _ _).trans hMargins.2) H1.le
    exact ⟨hB.1,hB.2.trans (le_max_left _ _)⟩

theorem original_remark38_budget_margins {a c : ℝ} (ha : 0<a) (hc : c<a) :
    ∃ d₀ : ℕ, ∀ d≥d₀, 1≤d ∧ 2≤a*(d:ℝ) ∧
      8192≤exp ((a-c)*d) ∧ max 81920 (11520/exp (-64))≤exp (a*d/2) := by
  let B : ℝ := max 81920 (11520/exp (-64))
  let L := max 1 (max (2/a) (max (8192/(a-c)) (2*B/a)))
  have hD : 0<a-c := sub_pos.2 hc
  obtain ⟨n,hn⟩ := exists_nat_ge L
  refine ⟨n,?_⟩
  intro d hd
  have h : L≤(d:ℝ) := hn.trans (by exact_mod_cast hd)
  have h1 : (1:ℝ)≤d := (le_max_left _ _).trans h
  have h2 : 2≤a*(d:ℝ) := by
    have h2' : 2/a≤L := (le_max_left _ _).trans (le_max_right _ _)
    have H := (div_le_iff₀ ha).1 (h2'.trans h)
    linarith only [H]
  have h3 : 8192≤(a-c)*(d:ℝ) := by
    have h3' : 8192/(a-c)≤L := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have H := (div_le_iff₀ hD).1 (h3'.trans h)
    linarith only [H]
  have h4 : B≤a*d/2 := by
    have h4' : 2*B/a≤L := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have H := (div_le_iff₀ ha).1 (h4'.trans h)
    linarith only [H]
  exact ⟨by exact_mod_cast h1,h2,(by linarith only [h3,add_one_le_exp ((a-c)*d)]),
    (by linarith only [h4,add_one_le_exp (a*d/2)])⟩

end
end DiffusionLower.Revision20261203
