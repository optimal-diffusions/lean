import SqrtDiffusion.Algorithm.V3CorrectorGuideIdentities

/-!
# `prop:remaining-drift` (v3): residual hypotheses and Step 5 for the stored coarse curve

The proposition assumes the residual bound `‖Ż^P(u) - m_u(Z^P(u))‖ ≤ ε_res` "for almost every `u`, and
for both one-sided derivatives at the endpoints of the interpolation subintervals".  For the stored
curve the one-sided derivatives are the selected derivative `coarseStoredDerivative` (right-hand at
interior joins) and the left-hand panel value at the right end of each panel
(`picardPiece i (t_{i+1})`), and the left value `e^{τ₀} m` at the end of the startup interval.
`PicardResidual` states the residual bound for all of them.  The jump of `Ḟ` at every join is then at
most `2ε` (the two residuals share the same `m_t(Z^P(t))`, by continuity of `Z^P`).
-/

noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Set MeasureTheory

universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ)

/-- The residual bound for the selected derivative at every point of `[s,s+h]` and for the other
one-sided derivative at every join of the coarse panel structure. -/
structure PicardResidual (prior : Measure E) [IsProbabilityMeasure prior] (z m : E)
    (stored : CoarseStored J ι) (ε : ℝ) : Prop where
  selected : ∀ u ∈ Icc s (s + h), ‖coarseStoredDerivative hJ s h m stored u -
    Channel.posteriorMean prior u (coarseStoredEval hJ s h z m stored u)‖ ≤ ε
  startLeft : ∀ values, stored = some values →
    ‖Real.exp (directCoarseStartup J h) • m - Channel.posteriorMean prior
      (s + directCoarseStartup J h)
      (coarseStoredEval hJ s h z m stored (s + directCoarseStartup J h))‖ ≤ ε
  panelRight : ∀ values, stored = some values → ∀ i : Fin J,
    ‖Real.exp (directCoarseEndpoint J s h i.succ - s) • m +
      picardPiece hJ s h values i (directCoarseEndpoint J s h i.succ) -
      Channel.posteriorMean prior (directCoarseEndpoint J s h i.succ)
        (coarseStoredEval hJ s h z m stored (directCoarseEndpoint J s h i.succ))‖ ≤ ε

variable {h}

section Jump

omit [Fintype ι] in
theorem directCoarseEndpoint_zero_castSucc :
    directCoarseEndpoint J s h (⟨0, by omega⟩ : Fin J).castSucc = s + directCoarseStartup J h := by
  simp [directCoarseEndpoint]

theorem coarseStoredDerivative_at_left_endpoint (hh : 0 < h) (m : E) (values : CoarseArray J ι)
    (j : Fin J) :
    coarseStoredDerivative hJ s h m (some values) (directCoarseEndpoint J s h j.castSucc) =
      Real.exp (directCoarseEndpoint J s h j.castSucc - s) • m +
        picardPiece hJ s h values j (directCoarseEndpoint J s h j.castSucc) := by
  rw [coarseStoredDerivative_eq_euler_add]
  congr 1
  exact coarseSelectedCorrection_of_active hJ s hh values (correctorPanelActive_left s hh j)

/-- The jump of `Ḟ` at an interior join is at most `2ε`. -/
theorem PicardResidual.jump (hh : 0 < h) {prior : Measure E} [IsProbabilityMeasure prior]
    {z m : E} {values : CoarseArray J ι} {ε : ℝ}
    (hres : PicardResidual hJ s h prior z m (some values) ε) {i j : Fin J}
    (hij : (j : ℕ) = (i : ℕ) + 1) :
    ‖picardPiece hJ s h values j (directCoarseEndpoint J s h j.castSucc) -
      picardPiece hJ s h values i (directCoarseEndpoint J s h i.succ)‖ ≤ 2 * ε := by
  have hjl : directCoarseEndpoint J s h j.castSucc = directCoarseEndpoint J s h i.succ :=
    (directCoarsePanel_shared_endpoint J s h hij).symm
  have hmem : directCoarseEndpoint J s h j.castSucc ∈ Icc s (s + h) := by
    refine ⟨?_, ?_⟩
    · have := (directCoarseEndpoint_strictMono J s hh).monotone (Fin.zero_le j.castSucc)
      rw [directCoarseEndpoint_zero] at this
      have := directCoarseStartup_pos J hh
      linarith [this]
    · have := (directCoarseEndpoint_strictMono J s hh).monotone (Fin.le_last j.castSucc)
      rwa [directCoarseEndpoint_last] at this
  have h1 := hres.selected _ hmem
  rw [coarseStoredDerivative_at_left_endpoint hJ s hh m values j] at h1
  have h2 := hres.panelRight _ rfl i
  rw [← hjl] at h2
  have := norm_sub_le_of_le h1 h2
  rw [hjl] at this ⊢
  refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
  congr 1
  abel_nf

/-- At the end of the startup interval the right value of `Ḟ` is at most `2ε`. -/
theorem PicardResidual.start (hh : 0 < h) {prior : Measure E} [IsProbabilityMeasure prior]
    {z m : E} {values : CoarseArray J ι} {ε : ℝ}
    (hres : PicardResidual hJ s h prior z m (some values) ε) :
    ‖picardPiece hJ s h values ⟨0, by omega⟩
      (directCoarseEndpoint J s h (⟨0, by omega⟩ : Fin J).castSucc)‖ ≤ 2 * ε := by
  have h0 := directCoarseEndpoint_zero_castSucc hJ s (h := h)
  have hmem : directCoarseEndpoint J s h (⟨0, by omega⟩ : Fin J).castSucc ∈ Icc s (s + h) := by
    rw [h0]
    have := directCoarseStartup_pos J hh
    have := directCoarseStartup_le_half hJ hh
    constructor <;> linarith
  have h1 := hres.selected _ hmem
  rw [coarseStoredDerivative_at_left_endpoint hJ s hh m values ⟨0, by omega⟩] at h1
  have h2 := hres.startLeft _ rfl
  rw [← h0] at h2
  have := norm_sub_le_of_le h1 h2
  rw [h0] at this ⊢
  refine le_trans (le_of_eq ?_) (this.trans_eq (by ring))
  congr 1
  abel_nf


end Jump

section Omega

/-- **Step 1 of `prop:remaining-drift`, pointwise form.** Under the starting moment bound and the cache
bound, every one-sided derivative `d` of the stored curve at `u ∈ [s,s+h]` with residual `ε` satisfies
`‖d - e^{u-s} m̂_s^cache‖ ≤ Ω₀ = ((3+C)ε + C√K₀) e^C ≲ √K₀ + ε`. -/
theorem picard_dot_le_omega (hh : 0 < h) (hh1 : h ≤ 1) {prior : Measure E} [IsProbabilityMeasure prior]
    {κ K0 ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) {z m : E} {stored : CoarseStored J ι}
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hsel : ∀ u ∈ Icc s (s + h), ‖coarseStoredDerivative hJ s h m stored u -
      Channel.posteriorMean prior u (coarseStoredEval hJ s h z m stored u)‖ ≤ ε) {u : ℝ} (hu : u ∈ Icc s (s + h)) (d : E)
    (hd : ‖d - Channel.posteriorMean prior u (coarseStoredEval hJ s h z m stored u)‖ ≤ ε) :
    ‖d - Real.exp (u - s) • m‖ ≤ picardOmega κ K0 ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hcache
  have G := coarseCorrection_gronwall hJ s prior hh hκ hK0 z m stored hm hcache hτ
    (fun x hx => hsel x ⟨hx.1, hx.2.le⟩)
  have hτ0 : 0 ≤ u - s := sub_nonneg.mpr hu.1
  have hτ' : u - s ≤ Posterior.forwardMomentsTauStar κ := by linarith [hu.2]
  have hx' : s + (u - s) = u := by ring
  have key := norm_sub_exp_smul_cache_le hJ s prior hκ hK0 z m stored hm hcache hτ0 hτ' d
    (by rw [hx']; exact hd)
  rw [hx'] at key
  have hF := G u hu
  have hC := (Posterior.forwardMomentsConst_pos κ).le
  have hfin := picard_gronwall_dot_le (κ := κ) (K0 := K0) hε (x := u - s)
    (by linarith [hu.2])
  have key' : ‖d - Real.exp (u - s) • m‖ ≤ picardA1 κ K0 ε +
      Posterior.forwardMomentsConst κ * ‖coarseCorrection hJ s h z m stored u‖ := key
  nlinarith [mul_le_mul_of_nonneg_left hF hC]

/-- Step 1: the selected derivative `Ḟ` is bounded by `Ω₀ ≲ √K₀ + ε` on `[s,s+h]`. -/
theorem picard_selected_le_omega (hh : 0 < h) (hh1 : h ≤ 1) {prior : Measure E} [IsProbabilityMeasure prior]
    {κ K0 ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) {z m : E} {stored : CoarseStored J ι}
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hsel : ∀ u ∈ Icc s (s + h), ‖coarseStoredDerivative hJ s h m stored u -
      Channel.posteriorMean prior u (coarseStoredEval hJ s h z m stored u)‖ ≤ ε) :
    ∀ u ∈ Icc s (s + h), ‖coarseCorrectionDerivative hJ s h stored u‖ ≤ picardOmega κ K0 ε := by
  intro u hu
  have := picard_dot_le_omega hJ s hh hh1 hκ hK0 hm hcache hτ hsel hu
    (coarseStoredDerivative hJ s h m stored u) (hsel u hu)
  rwa [coarseStoredDerivative_eq_euler_add, add_sub_cancel_left] at this

/-- Step 1: the Picard correction itself is bounded by `Ω₀ (u - s)`. -/
theorem picard_correction_le_omega (hh : 0 < h) (hh1 : h ≤ 1) {prior : Measure E}
    [IsProbabilityMeasure prior]
    {κ K0 ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) {z m : E} {stored : CoarseStored J ι}
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hsel : ∀ u ∈ Icc s (s + h), ‖coarseStoredDerivative hJ s h m stored u -
      Channel.posteriorMean prior u (coarseStoredEval hJ s h z m stored u)‖ ≤ ε) :
    ∀ u ∈ Icc s (s + h), ‖coarseCorrection hJ s h z m stored u‖ ≤ picardOmega κ K0 ε * (u - s) :=
  norm_coarseCorrection_le hJ s hh z m stored
    (fun u hu => picard_selected_le_omega hJ s hh hh1 hκ hK0 hm hcache hτ hsel u ⟨hu.1, hu.2.le⟩)

/-- Step 1 on the closed panels: the polynomial pieces `Ḟ|_{I_i}` (including their left-hand values at
the right end of the panel) are bounded by `Ω₀`. -/
theorem picard_panel_le_omega (hh : 0 < h) (hh1 : h ≤ 1) {prior : Measure E}
    [IsProbabilityMeasure prior]
    {κ K0 ε : ℝ} (hκ : 0 < κ) (hK0 : 0 ≤ K0) {z m : E} {values : CoarseArray J ι}
    (hm : Posterior.PosteriorExpMoment prior s z κ K0)
    (hcache : ‖m - Channel.posteriorMean prior s z‖ ≤ ε)
    (hτ : h ≤ Posterior.forwardMomentsTauStar κ)
    (hres : PicardResidual hJ s h prior z m (some values) ε) :
    ∀ (i : Fin J), ∀ y ∈ directCoarsePanel J s h i,
      ‖picardPiece hJ s h values i y‖ ≤ picardOmega κ K0 ε := by
  intro i y hy
  have hmono := (directCoarseEndpoint_strictMono J s hh).monotone
  have hyI : y ∈ Icc s (s + h) := by
    refine ⟨?_, ?_⟩
    · have := hmono (Fin.zero_le i.castSucc)
      rw [directCoarseEndpoint_zero] at this
      have := directCoarseStartup_pos J hh
      linarith [hy.1]
    · have := hmono (Fin.le_last i.succ)
      rw [directCoarseEndpoint_last] at this
      linarith [hy.2]
  by_cases hlt : y < directCoarseEndpoint J s h i.succ
  · have hact : correctorPanelActive J s h i y := ⟨hy.1, hlt⟩
    have hsel := hres.selected y hyI
    have e : coarseStoredDerivative hJ s h m (some values) y =
        Real.exp (y - s) • m + picardPiece hJ s h values i y := by
      rw [coarseStoredDerivative_eq_euler_add]
      congr 1
      exact coarseSelectedCorrection_of_active hJ s hh values hact
    rw [e] at hsel
    have := picard_dot_le_omega hJ s hh hh1 hκ hK0 hm hcache hτ hres.selected hyI _ hsel
    rwa [add_sub_cancel_left] at this
  · have heq : y = directCoarseEndpoint J s h i.succ := le_antisymm hy.2 (not_lt.mp hlt)
    have hsel := hres.panelRight _ rfl i
    rw [← heq] at hsel
    have := picard_dot_le_omega hJ s hh hh1 hκ hK0 hm hcache hτ hres.selected hyI _ hsel
    rwa [add_sub_cancel_left] at this


/-- **Step 5 for the stored curve.** `‖Ḟ(τ) - Ḟ((1-η)τ)‖ ≤ 4 κ_J η Ω + 2ε` (`κ_J = 4e J(J+1) ≲ J²`):
Markov's inequality on at most two consecutive panels and the jump bound `2ε` at the join. -/
theorem coarseCorrectionDerivative_lag_le (hh : 0 < h) {prior : Measure E}
    [IsProbabilityMeasure prior] {z m : E} {stored : CoarseStored J ι} {ε Ω : ℝ}
    (hres : PicardResidual hJ s h prior z m stored ε) (hε : 0 ≤ ε) (hΩ0 : 0 ≤ Ω)
    (hΩpanel : ∀ values, stored = some values → ∀ i : Fin J, ∀ y ∈ directCoarsePanel J s h i,
      ‖picardPiece hJ s h values i y‖ ≤ Ω)
    {η τ : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (hτ : 0 < τ) (hτh : τ ≤ h) :
    ‖coarseCorrectionDerivative hJ s h stored (s + τ) -
        coarseCorrectionDerivative hJ s h stored (s + (1 - η) * τ)‖ ≤
      4 * picardMarkovConst J * η * Ω + 2 * ε := by
  have hκ := picardMarkovConst_pos J hJ
  cases stored with
  | none =>
    simp only [coarseCorrectionDerivative, sub_self, norm_zero]
    positivity
  | some values =>
    have hlam : 0 < 1 - η := by linarith
    have hlag := coarseSelectedCorrection_lag_le hJ s hh values
      (Ω := Ω) (ε := ε) (hΩpanel values rfl)
      (fun i j hij => hres.jump hJ s hh hij) (hres.start hJ s hh)
      (u := s + (1 - η) * τ) (v := s + τ) (by nlinarith) (by nlinarith) (by linarith)
      (by nlinarith)
    simp only [coarseCorrectionDerivative]
    refine hlag.trans ?_
    have hden : 0 < s + (1 - η) * τ - s := by nlinarith
    have e1 : s + τ - (s + (1 - η) * τ) = η * τ := by ring
    have e2 : s + (1 - η) * τ - s = (1 - η) * τ := by ring
    rw [e1, e2]
    have : 2 * picardMarkovConst J * Ω * (η * τ) / ((1 - η) * τ) ≤
        4 * picardMarkovConst J * η * Ω := by
      rw [div_le_iff₀ (by positivity)]
      have h0 : 0 ≤ picardMarkovConst J * Ω * (η * τ) * (1 - 2 * η) :=
        mul_nonneg (by positivity) (by linarith)
      nlinarith
    linarith

end Omega

end SqrtDiffusion.Algorithm.Execution
