import SqrtDiffusion.Predictor.NovemberSelectedPredictorGood

/-! Simultaneous choice of the absolute predictor constants. This may
be imposed by narrowing the existing Picard paper step, not by changing
a candidate-dependent parameter or shrinking the physical horizon. -/

open SqrtDiffusion.Posterior
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins

private theorem exists_pos_le_list (xs : List ℝ)
    (hx : ∀ x ∈ xs, 0 < x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ xs, δ ≤ x := by
  induction xs with
  | nil => exact ⟨1,by norm_num,by simp⟩
  | cons a xs ih =>
    obtain ⟨δ,hδ,hδx⟩ := ih fun x hx' => hx x (List.mem_cons_of_mem _ hx')
    refine ⟨min a δ,lt_min (hx a (by simp)) hδ,?_⟩
    intro x hx'
    rcases List.mem_cons.mp hx' with rfl | hx'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hδx x hx')

/-- All absolute predictor margins can be chosen before dimension, mesh,
confidence level or candidate position. The step may be made smaller
than any previously chosen positive analytic/selector coefficient. -/
theorem exists_predictor_fixed_constants {a f c cStart k cap : ℝ}
    (ha : 0 ≤ a) (hf : 1 ≤ f) (hc : 0 < c) (hcStart : 0 < cStart)
    (_hk : 0 ≤ k) (hcap : 0 < cap) :
    let u := forwardMomentsExp cStart
    ∃ kt r₀ rL ch : ℝ, 1 ≤ kt ∧ 0 ≤ r₀ ∧ 0 ≤ rL ∧ 0 < ch ∧ ch ≤ cap ∧
      ch ≤ 1 ∧ forwardMomentsConst cStart*(k+2*a^2) ≤ kt ∧ kt ≤ r₀^2 ∧
      ch ≤ forwardMomentsTauStar cStart ∧
      r₀*ch ≤ min (Real.log 2) (eulerTiltCommonRadius u) ∧ ch^2 ≤ u ∧
      c*rL^2*ch ≤ 1/4 ∧ c*kt*ch ≤ u ∧
      kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 ∧
      8*((17+u)*kt)/(u/6) ≤ rL^2 ∧ 2*(a+1/256+3*f) ≤ rL ∧
      63*f*ch ≤ 1/2 ∧ 2*(ch/c)+2*(c*(a+1/256)^2*ch) ≤ 1 ∧
      2*(32*(1+1/(u/6))*(3*f+1)*Real.sqrt (c*ch)) ≤ 1/256 := by
  dsimp only
  let u := forwardMomentsExp cStart
  have hu : 0 < u := forwardMomentsExp_pos hcStart
  have hf₀ : 0 < f := by linarith
  let kt := max 1 (forwardMomentsConst cStart*(k+2*a^2))
  have hkt : 1 ≤ kt := le_max_left _ _
  have hkt' : 0 < kt := lt_of_lt_of_le zero_lt_one hkt
  let x := 2*(kt+max 0 (1+Real.log (4/u)))/u
  let r₀ := Real.sqrt (max kt x)
  have hR₀ : 0 < r₀ := Real.sqrt_pos.2 (hkt'.trans_le (le_max_left _ _))
  have hR₀sq : r₀^2 = max kt x := Real.sq_sqrt (le_of_lt (hkt'.trans_le (le_max_left _ _)))
  have hTail : kt+max 0 (1+Real.log (4/u)) ≤ u*r₀^2/2 := by
    have H := mul_le_mul_of_nonneg_left (le_max_right kt x) hu.le
    rw [←hR₀sq] at H
    have hx : u*x = 2*(kt+max 0 (1+Real.log (4/u))) := by dsimp [x]; field_simp
    linarith only [H,hx]
  let y := 8*((17+u)*kt)/(u/6)
  let anchor := 2*(a+1/256+3*f)
  let rL := max (Real.sqrt y) anchor
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hAnchor : 0 < anchor := by dsimp [anchor]; positivity
  have hRL : 0 < rL := hAnchor.trans_le (le_max_right _ _)
  have hCut : y ≤ rL^2 := by
    rw [← Real.sq_sqrt hy]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  let S := min (Real.log 2) (eulerTiltCommonRadius u)
  have hS : 0 < S := by
    dsimp [S,eulerTiltCommonRadius]
    exact lt_min (Real.log_pos (by norm_num)) (lt_min zero_lt_one (lt_min (by positivity) (by positivity)))
  let T := 2/c+2*c*(a+1/256)^2
  have hT : 0 < T := by dsimp [T]; positivity
  let M := 2*(32*(1+1/(u/6))*(3*f+1))
  have hM : 0 < M := by dsimp [M]; positivity
  let xs := [cap,1,forwardMomentsTauStar cStart,S/r₀,Real.sqrt u,(1/4)/(c*rL^2),
    u/(c*kt),(1/2)/(63*f),1/T,((1/256)/M)^2/c]
  have hx (z : ℝ) (hz : z ∈ xs) : 0 < z := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact forwardMomentsTauStar_pos hcStart | positivity
  obtain ⟨ch,hch,hchx⟩ := exists_pos_le_list xs hx
  refine ⟨kt,r₀,rL,ch,hkt,hR₀.le,hRL.le,hch,hchx _ (by simp [xs]),hchx _ (by simp [xs]),
    le_max_right _ _,?_,hchx _ (by simp [xs]),?_,?_,?_,?_,hTail,hCut,le_max_right _ _,?_,?_,?_⟩
  · rw [hR₀sq]; exact le_max_left _ _
  · have H := (le_div_iff₀ hR₀).1 (hchx (S/r₀) (by simp [xs]))
    simpa only [mul_comm] using H
  · have H := pow_le_pow_left₀ hch.le (hchx (Real.sqrt u) (by simp [xs])) 2
    rwa [Real.sq_sqrt hu.le] at H
  · have H := (le_div_iff₀ (show 0 < c*rL^2 by positivity)).1
      (hchx ((1/4)/(c*rL^2)) (by simp [xs]))
    simpa only [mul_comm] using H
  · have H := (le_div_iff₀ (show 0 < c*kt by positivity)).1
      (hchx (u/(c*kt)) (by simp [xs]))
    simpa only [mul_comm] using H
  · have H := (le_div_iff₀ (show 0 < 63*f by positivity)).1
      (hchx ((1/2)/(63*f)) (by simp [xs]))
    simpa only [mul_comm] using H
  · have H := (le_div_iff₀ hT).1 (hchx (1/T) (by simp [xs]))
    convert H using 1
    dsimp [T]
    ring
  · have H := (le_div_iff₀ hc).1 (hchx (((1/256)/M)^2/c) (by simp [xs]))
    have H' : Real.sqrt (c*ch) ≤ (1/256)/M := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt (by positivity : 0 ≤ c*ch),mul_comm c]
      exact H
    have H'' := (le_div_iff₀ hM).1 H'
    convert H'' using 1
    dsimp [M]
    ring

/-- The analytic Picard choice remains valid if the final common physical
step is reduced for the retained predictor/selector. -/
def paperScheduleWithSmallerStep {f w c k a b Csp : ℝ}
    (P : SelectedMargins.PaperSchedule f w c k a b Csp) (ch : ℝ)
    (hch : 0 < ch) (hle : ch ≤ P.step) (hCsp : 0 ≤ Csp) :
    SelectedMargins.PaperSchedule f w c k a b Csp :=
  { P with
    step := ch
    step_pos := hch
    step_bound := (mul_le_mul_of_nonneg_left hle (mul_nonneg P.amp_pos.le hCsp)).trans
      P.step_bound }

end SqrtDiffusion.Predictor.NovemberCausal.SelectedPredictorMargins
