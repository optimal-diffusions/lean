import DiffusionLower.CurrentManuscript.GaussianPair

/-! A sharp constant necessary score tolerance from the actual shift-one pair. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace DiffusionLower.CurrentManuscript
open SqrtDiffusion.CurrentMatching.GaussianShift
set_option maxHeartbeats 1600000

theorem necessary_score_constant {d : ℕ} (hd : 1 ≤ d) {δ esc C : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : 0 ≤ esc) (hC : 1 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω]
    (A : Algorithm Ω (PositiveQuery d) (Euc d) (Euc d)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (S : Set (Input d d δ esc)) (hClass : allTimeBothScoresClass d d δ esc C ⊆ S)
    (hacc : positiveTVOn A μ S ≤ 1/10) : esc < 1/2 := by
  by_contra hn
  have _he := he
  let v : ℝ≥0 := ⟨δ/2,by positivity⟩
  have hv : 0 < v := by change 0 < δ/2; positivity
  have htime : 2*(v:ℝ)=δ := by change 2*(δ/2)=δ; ring
  have hmom : 2*(v:ℝ) ≤ d := by rw [htime]; exact hδ'.trans (by exact_mod_cast hd)
  obtain ⟨P,Q,hsame,hP,hQ,hPt,hQt⟩ := exists_current_gaussian_pair hd v hmom hδ (le_of_not_gt hn) hC
  exact gaussian_shift_one_uniform_obstruction hd v hv htime P Q hPt hQt hsame
    A μ S (hClass hP) (hClass hQ) hacc

end DiffusionLower.CurrentManuscript
