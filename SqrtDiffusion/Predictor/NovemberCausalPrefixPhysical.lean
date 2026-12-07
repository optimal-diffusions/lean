import SqrtDiffusion.Predictor.NovemberCausalPhysical
import SqrtDiffusion.Predictor.NovemberCausalPrefixIntegral

/-! Uniform stability of the actual November prefix, with explicit premises
for the exact flow, polynomial fit, and realized nodal residuals. -/

open MeasureTheory Set
noncomputable section
namespace SqrtDiffusion.Predictor.NovemberCausal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem glue_eq_cell_of_mem
    (clock : ℕ → ℝ) (cell : ℕ → ℝ → E) (initial : E)
    (hclock : Monotone clock) {N i : ℕ} (hi : i < N) {t : ℝ}
    (ht : t ∈ Ioc (clock i) (clock (i+1))) :
    glue clock cell initial N t = cell i t := by
  induction N with
  | zero => omega
  | succ n ih =>
    have hil : i ≤ n := by omega
    rcases eq_or_lt_of_le hil with he | hil
    · subst i
      simp [glue, not_le.mpr ht.1]
    · have hu : t ≤ clock n := ht.2.trans (hclock (by omega))
      simp only [glue, hu, ite_true]
      exact ih hil

theorem exists_cell_of_mem
    (clock : ℕ → ℝ) {N : ℕ} {t : ℝ}
    (ht : t ∈ Ioc (clock 0) (clock N)) :
    ∃ i < N, t ∈ Ioc (clock i) (clock (i+1)) := by
  induction N with
  | zero => exact (ht.1.not_ge ht.2).elim
  | succ i ih =>
    by_cases he : t ≤ clock i
    · obtain ⟨j, hj, hmem⟩ := ih ⟨ht.1, he⟩
      exact ⟨j, by omega, hmem⟩
    · exact ⟨i, by omega, lt_of_not_ge he, ht.2⟩

omit [NormedSpace ℝ E] in
/-- The pointwise cell bounds imply the correct two-region bound for the
whole chronological prefix, with no claim about derivatives at grid knots. -/
theorem glue_norm_sub_le_of_bounds
    (clock : ℕ → ℝ) (velocity : ℕ → ℝ → E) (init : E)
    (ref : ℝ → E) (hclock : Monotone clock) {N m : ℕ} {A B : ℝ}
    (hA : ∀ i < N, i < m → ∀ t ∈ Ioc (clock i) (clock (i+1)),
      ‖velocity i t - ref t‖ ≤ A)
    (hB : ∀ i < N, m ≤ i → ∀ t ∈ Ioc (clock i) (clock (i+1)),
      ‖velocity i t - ref t‖ ≤ B) :
    (∀ t ∈ Ioc (clock 0) (min (clock m) (clock N)),
      ‖glue clock velocity init N t-ref t‖ ≤ A) ∧
    (∀ t ∈ Ioc (clock m) (clock N), ‖glue clock velocity init N t-ref t‖ ≤ B) := by
  constructor
  · intro t ht
    obtain ⟨i, hi, hmem⟩ := exists_cell_of_mem clock ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    rw [glue_eq_cell_of_mem clock velocity init hclock hi hmem]
    apply hA i hi _ t hmem
    by_contra! hmi
    exact hmem.1.not_ge (ht.2.trans ((min_le_left _ _).trans (hclock hmi)))
  · intro t ht
    obtain ⟨i, hi, hmem⟩ := exists_cell_of_mem clock
      ⟨(hclock (Nat.zero_le m)).trans_lt ht.1, ht.2⟩
    rw [glue_eq_cell_of_mem clock velocity init hclock hi hmem]
    apply hB i hi _ t hmem
    by_contra! hmi
    exact ht.1.not_ge (hmem.2.trans (hclock (by omega)))

/-- Iterator form of the real predictor/exact-flow stability estimate. Both
positions are tied to their velocities by integral identities. In applying
this result to a new query at node N, only cells 0,…,N-1 are involved. -/
theorem physical_prefix_stability_from_cells [CompleteSpace E]
    {H : ℝ} (hH : 0 < H) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache : E) (oracle : ℕ → E → E) (exactPoint exactVelocity : ℝ → E)
    (N : ℕ) {t C L A ν err : ℝ}
    (ht0 : 0 ≤ t) (htN : t ≤ elapsedTime H m J N) (htH : t ≤ H)
    (hL : 0 ≤ L) (hC : 0 ≤ C) (hA : 0 ≤ A) (hν : 0 ≤ ν)
    (hshort : C*L*H ≤ 1/2)
    (hExact : ∀ x ∈ Icc 0 t, IntervalIntegrable exactVelocity volume 0 x ∧
      (∫ u in 0..x, exactVelocity u) = exactPoint x-z)
    (hErr : let M := squareMesh H m J r hm hr
      let W := squareWeights H m J r hm hr
      IsLUB ((fun x => ‖glue M.time (causalPoint M W z cache oracle) z N x-exactPoint x‖)
        '' Icc 0 t) err)
    (h₀ : let M := squareMesh H m J r hm hr
      let W := squareWeights H m J r hm hr
      ∀ i < N, i < m → ∀ u ∈ Ioc (M.time i) (M.time (i+1)),
        ‖causalVelocity M W z cache oracle i u-exactVelocity u‖ ≤ C*A)
    (h₁ : let M := squareMesh H m J r hm hr
      let W := squareWeights H m J r hm hr
      ∀ i < N, m ≤ i → ∀ u ∈ Ioc (M.time i) (M.time (i+1)),
        ‖causalVelocity M W z cache oracle i u-exactVelocity u‖ ≤ C*L*err+C*ν) :
    err ≤ 2*C*(min t (elapsedTime H m J m)*A+t*ν) := by
  let M := squareMesh H m J r hm hr
  let W := squareWeights H m J r hm hr
  let v := glue M.time (causalVelocity M W z cache oracle) 0 N
  let p := glue M.time (causalPoint M W z cache oracle) z N
  let g := fun u => v u-exactVelocity u
  let tStart := M.time m
  have hz : M.time 0 = 0 := elapsedTime_zero H m J
  have hclock := (strictMono_nat_of_lt_succ (elapsedTime_lt_succ hH hm J)).monotone
  have hs0 : 0 ≤ tStart := hz ▸ hclock (Nat.zero_le m)
  have hall (x : ℝ) (hx : x ∈ Icc 0 t) :
      IntervalIntegrable g volume 0 x ∧
      p x-exactPoint x = ∫ u in 0..x, g u := by
    have hp := physical_prefix_fundamental hH hm hr z cache oracle N x hx.1 (hx.2.trans htN)
    have he := hExact x hx
    refine ⟨hp.1.sub he.1, ?_⟩
    change p x-exactPoint x = ∫ u in 0..x, (v u-exactVelocity u)
    change IntervalIntegrable v volume 0 x ∧ (∫ u in 0..x, v u) = p x-z at hp
    rw [intervalIntegral.integral_sub hp.1 he.1, hp.2, he.2]
    abel
  have hbound := glue_norm_sub_le_of_bounds M.time
    (causalVelocity M W z cache oracle) 0 exactVelocity hclock h₀ h₁
  apply uniform_prefix_from_velocity (fun x => p x-exactPoint x) g
    ht0 htH hs0 hL hC hA hν hshort hErr (fun x hx => (hall x hx).2)
  · intro x hx
    apply (hall x hx).1.mono_set
    rw [uIcc_of_le (le_min hx.1 hs0), uIcc_of_le hx.1]
    exact Icc_subset_Icc_right (min_le_left _ _)
  · intro x hx
    apply (hall x hx).1.mono_set
    rw [uIcc_of_le (min_le_left _ _), uIcc_of_le hx.1]
    exact Icc_subset_Icc_left (le_min hx.1 hs0)
  · exact Filter.Eventually.of_forall fun u hu =>
      hbound.1 u ⟨hz.symm ▸ hu.1, le_min (hu.2.trans (min_le_right t tStart)) ((hu.2.trans (min_le_left t tStart)).trans htN)⟩
  · exact Filter.Eventually.of_forall fun u hu =>
      hbound.2 u ⟨hu.1, hu.2.trans htN⟩

/-- The actual error supremum exists for the physical prefix and an exact
flow supplied by its integral representation. No auxiliary boundedness
hypothesis on the putative error is needed. -/
theorem physical_prefix_error_isLUB [CompleteSpace E]
    {H : ℝ} (hH : 0 < H) {m J r : ℕ} (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (z cache : E) (oracle : ℕ → E → E) (exactPoint exactVelocity : ℝ → E)
    (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ elapsedTime H m J N)
    (hExact : ∀ x ∈ Icc 0 t, IntervalIntegrable exactVelocity volume 0 x ∧
      (∫ u in 0..x, exactVelocity u) = exactPoint x-z) :
    let M := squareMesh H m J r hm hr
    let W := squareWeights H m J r hm hr
    let errors := ((fun x => ‖glue M.time (causalPoint M W z cache oracle) z N x-exactPoint x‖)
        '' Icc 0 t)
    IsLUB errors (sSup errors) := by
  let M := squareMesh H m J r hm hr
  let W := squareWeights H m J r hm hr
  let v := glue M.time (causalVelocity M W z cache oracle) 0 N
  let p := glue M.time (causalPoint M W z cache oracle) z N
  let g := fun u => v u-exactVelocity u
  have hwhole : IntervalIntegrable g volume 0 t :=
    (physical_prefix_fundamental hH hm hr z cache oracle N t ht0 htN).1.sub
      (hExact t ⟨ht0,le_rfl⟩).1
  have hc : ContinuousOn (fun x => ∫ u in 0..x, g u) (Icc 0 t) := by
    rw [← uIcc_of_le ht0]
    exact intervalIntegral.continuousOn_primitive_interval' hwhole left_mem_uIcc
  have heq : ∀ x ∈ Icc 0 t, (∫ u in 0..x, g u) = p x-exactPoint x := by
    intro x hx
    have hp := physical_prefix_fundamental hH hm hr z cache oracle N x hx.1 (hx.2.trans htN)
    have he := hExact x hx
    change IntervalIntegrable v volume 0 x ∧ (∫ u in 0..x, v u) = p x-z at hp
    change (∫ u in 0..x, (v u-exactVelocity u)) = _
    rw [intervalIntegral.integral_sub hp.1 he.1, hp.2, he.2]
    abel
  have hnorm : ContinuousOn (fun x => ‖p x-exactPoint x‖) (Icc 0 t) :=
    (hc.congr (fun x hx => (heq x hx).symm)).norm
  change IsLUB ((fun x => ‖p x-exactPoint x‖) '' Icc 0 t) _
  exact isLUB_csSup ⟨_, 0, ⟨le_rfl,ht0⟩, rfl⟩ (isCompact_Icc.bddAbove_image hnorm)

end SqrtDiffusion.Predictor.NovemberCausal
