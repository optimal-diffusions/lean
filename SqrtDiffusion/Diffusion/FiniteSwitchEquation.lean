import SqrtDiffusion.Diffusion.FiniteSwitchPath

/-! # The global integral equation of the finite-switch reverse path

For cuts `cuts 0 ≤ ⋯ ≤ cuts n` (repeats allowed) and nonnegative strengths on the panels, the
path `finiteReversePath` solves the single global equation
`Z u = x + ∫_{cuts 0}^u reverseDrift (strengthAt v) v (Z v) dv + finiteForcing u`,
where the piecewise forcing is the step-function integral of `√(2 η) dW`, `W` the one global
driver. Values of the strength at the finitely many cuts are irrelevant. -/
set_option maxHeartbeats 800000
noncomputable section
namespace SqrtDiffusion.Diffusion
open Set MeasureTheory ProbabilityTheory Brownian
open scoped ENNReal

/-! ## The piecewise forcing and strength -/
section Forcing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
variable {cuts : Fin (n+1) → ℝ} {strength : Fin n → ℝ} {w : ℝ → E}

/-- Projection of `u` onto `[lo, hi]` (for `lo ≤ hi`). -/
def clampReal (lo hi u : ℝ) : ℝ := max lo (min hi u)

theorem clampReal_of_le {lo hi u : ℝ} (h : u ≤ lo) : clampReal lo hi u = lo :=
  max_eq_left ((min_le_right hi u).trans h)

theorem clampReal_of_ge {lo hi u : ℝ} (hlh : lo ≤ hi) (h : hi ≤ u) : clampReal lo hi u = hi := by
  rw [clampReal, min_eq_left h, max_eq_right hlh]

theorem clampReal_of_mem {lo hi u : ℝ} (h : u ∈ Icc lo hi) : clampReal lo hi u = u := by
  rw [clampReal, min_eq_right h.2, max_eq_right h.1]

theorem continuous_clampReal (lo hi : ℝ) : Continuous (clampReal lo hi) :=
  continuous_const.max (continuous_const.min continuous_id)

variable (cuts strength w) in
/-- The increment of `√(2 η_i) w` across panel `i`, clamped at the current time. -/
def forcingTerm (i : Fin n) (u : ℝ) : E :=
  Real.sqrt (2*strength i) • (w (clampReal (cuts i.castSucc) (cuts i.succ) u) - w (cuts i.castSucc))

variable (cuts strength w) in
/-- The step-function forcing `∑ᵢ √(2 ηᵢ) (w(clampᵢ u) - w(cutsᵢ))`. -/
def finiteForcing (u : ℝ) : E := ∑ i : Fin n, forcingTerm cuts strength w i u

theorem forcingTerm_of_le {i : Fin n} {u : ℝ} (hu : u ≤ cuts i.castSucc) :
    forcingTerm cuts strength w i u = 0 := by
  simp [forcingTerm, clampReal_of_le hu]

theorem forcingTerm_of_ge (hc : Monotone cuts) {i : Fin n} {u : ℝ} (hu : cuts i.succ ≤ u) :
    forcingTerm cuts strength w i u =
      Real.sqrt (2*strength i) • (w (cuts i.succ) - w (cuts i.castSucc)) := by
  simp only [forcingTerm, clampReal_of_ge (hc (Fin.castSucc_le_succ i)) hu]

theorem forcingTerm_of_mem {i : Fin n} {u : ℝ} (hu : u ∈ Icc (cuts i.castSucc) (cuts i.succ)) :
    forcingTerm cuts strength w i u =
      Real.sqrt (2*strength i) • (w u - w (cuts i.castSucc)) := by
  simp only [forcingTerm, clampReal_of_mem hu]

/-- Accumulated completed-panel increments plus the current increment. -/
theorem finiteForcing_of_mem_panel (hc : Monotone cuts) (j : Fin n) {u : ℝ}
    (hu : u ∈ Icc (cuts j.castSucc) (cuts j.succ)) :
    finiteForcing cuts strength w u =
      (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
        Real.sqrt (2*strength i) • (w (cuts i.succ) - w (cuts i.castSucc))) +
      Real.sqrt (2*strength j) • (w u - w (cuts j.castSucc)) := by
  unfold finiteForcing
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i < j)
    (fun i => forcingTerm cuts strength w i u)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have hij : i < j := (Finset.mem_filter.mp hi).2
    exact forcingTerm_of_ge hc ((hc (Fin.succ_le_castSucc_iff.mpr hij)).trans hu.1)
  · rw [Finset.sum_eq_single j]
    · exact forcingTerm_of_mem hu
    · intro i hi hij
      have hji : j < i := lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hi).2) (Ne.symm hij)
      exact forcingTerm_of_le (hu.2.trans (hc (Fin.succ_le_castSucc_iff.mpr hji)))
    · intro hj
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_irrefl j⟩) hj

/-- Within one panel only the current term moves. -/
theorem finiteForcing_sub_of_mem_panel (hc : Monotone cuts) (j : Fin n) {u v : ℝ}
    (hu : u ∈ Icc (cuts j.castSucc) (cuts j.succ)) (hv : v ∈ Icc (cuts j.castSucc) (cuts j.succ)) :
    finiteForcing cuts strength w u - finiteForcing cuts strength w v =
      Real.sqrt (2*strength j) • (w u - w v) := by
  rw [finiteForcing_of_mem_panel hc j hu, finiteForcing_of_mem_panel hc j hv]
  simp only [smul_sub]
  abel

theorem finiteForcing_cuts_zero (hc : Monotone cuts) :
    finiteForcing cuts strength w (cuts 0) = 0 := by
  unfold finiteForcing
  apply Finset.sum_eq_zero
  intro i _
  exact forcingTerm_of_le (hc (Fin.zero_le _))

theorem continuous_finiteForcing (hw : Continuous w) :
    Continuous (finiteForcing cuts strength w) := by
  unfold finiteForcing forcingTerm
  exact continuous_finsetSum _ fun i _ =>
    ((hw.comp (continuous_clampReal _ _)).sub continuous_const).const_smul _

theorem finiteForcing_zero_strength (u : ℝ) :
    finiteForcing cuts (fun _ : Fin n => (0:ℝ)) w u = 0 := by
  simp [finiteForcing, forcingTerm]

variable (cuts strength) in
/-- The piecewise strength: `strength i` on the open panel `(cuts i, cuts (i+1))`, and
the (irrelevant) value `0` at the finitely many cuts and outside `[cuts 0, cuts n]`. -/
def strengthAt (v : ℝ) : ℝ :=
  ∑ i : Fin n, if v ∈ Ioo (cuts i.castSucc) (cuts i.succ) then strength i else 0

variable (cuts strength) in
/-- Any real function with prescribed values on the open panels. -/
def IsPanelStrength (s : ℝ → ℝ) : Prop :=
  ∀ (j : Fin n), ∀ v ∈ Ioo (cuts j.castSucc) (cuts j.succ), s v = strength j

theorem strengthAt_of_mem (hc : Monotone cuts) {j : Fin n} {v : ℝ}
    (hv : v ∈ Ioo (cuts j.castSucc) (cuts j.succ)) : strengthAt cuts strength v = strength j := by
  unfold strengthAt
  rw [Finset.sum_eq_single j]
  · simp [hv]
  · intro i _ hij
    refine ite_eq_right_iff.mpr fun hi => ?_
    exfalso
    rcases lt_or_gt_of_ne hij with h | h
    · have := hc (Fin.succ_le_castSucc_iff.mpr h)
      linarith [hi.2, hv.1]
    · have := hc (Fin.succ_le_castSucc_iff.mpr h)
      linarith [hi.1, hv.2]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem isPanelStrength_strengthAt (hc : Monotone cuts) :
    IsPanelStrength cuts strength (strengthAt cuts strength) :=
  fun _ _ hv => strengthAt_of_mem hc hv

end Forcing

/-! ## Local pieces: one panel of a global equation -/
section Local
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem forcingIncrement_scaled_centered {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d)
    (eta : ℝ) (W : VectorPath a b ι) (t : Icc c d) :
    forcingIncrement hcd (Real.sqrt (2*eta) • vectorCenteredRestriction hac hdb hcd W) t =
      Real.sqrt (2*eta) •
        (W ⟨t,hac.trans t.2.1,t.2.2.trans hdb⟩ - W ⟨c,hac,hcd.trans hdb⟩) := by
  rw [forcingIncrement_apply,forcingExtension_of_mem hcd _ t.2,
    forcingExtension_of_mem hcd _ ⟨le_rfl,hcd⟩]
  simp [vectorCenteredRestriction, smul_sub]

/-- The all-time integral equation on one panel, for the centered restriction of the global
driver `W`, is the literal single-strength equation for the restriction of `Y`. -/
theorem isForcedReversePath_restriction_iff {a b a' b' c d : ℝ} (hab' : a' ≤ b')
    (hac' : a' ≤ c) (hdb' : d ≤ b') (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d)
    (eta : ℝ) (W : VectorPath a b ι) (Y : VectorPath a' b' ι) :
    IsForcedReversePath prior eta hcd (Y ⟨c,hac',hcd.trans hdb'⟩)
      (Real.sqrt (2*eta) • vectorCenteredRestriction hac hdb hcd W) (forcingRestriction hac' hdb' Y) ↔
    ∀ t : Icc c d, Y ⟨t,hac'.trans t.2.1,t.2.2.trans hdb'⟩ = Y ⟨c,hac',hcd.trans hdb'⟩ +
      Real.sqrt (2*eta) • (W ⟨t,hac.trans t.2.1,t.2.2.trans hdb⟩ - W ⟨c,hac,hcd.trans hdb⟩) +
      ∫ r in c..(t:ℝ), forcedDriftIntegrand prior eta hab' Y r := by
  have hint : ∀ t : Icc c d,
      (∫ r in c..(t:ℝ), forcedDriftIntegrand prior eta hcd (forcingRestriction hac' hdb' Y) r) =
        ∫ r in c..(t:ℝ), forcedDriftIntegrand prior eta hab' Y r := by
    intro t
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.2.1] at hr
    exact forcedDriftIntegrand_restriction prior hab' hac' hdb' hcd Y ⟨hr.1,hr.2.trans t.2.2⟩
  unfold IsForcedReversePath
  refine forall_congr' fun t => ?_
  rw [forcingRestriction_apply,forcingIncrement_scaled_centered hac hdb hcd,hint t]

/-- The drift integrand with a time-dependent strength `s`. -/
def switchDriftIntegrand (s : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (Y : ForcingPath a b (EuclideanSpace ℝ ι)) (r : ℝ) : EuclideanSpace ℝ ι :=
  reverseDrift prior (s r) r (forcingExtension hab Y r)

/-- Where the strength is constant the integrand is the single-strength one. -/
theorem switchDriftIntegrand_eqOn {s : ℝ → ℝ} {eta c d : ℝ} (hs : ∀ v ∈ Ioo c d, s v = eta)
    {a b : ℝ} (hab : a ≤ b) (Y : ForcingPath a b (EuclideanSpace ℝ ι)) :
    EqOn (switchDriftIntegrand prior s hab Y) (forcedDriftIntegrand prior eta hab Y) (Ioo c d) := by
  intro v hv
  simp only [switchDriftIntegrand, forcedDriftIntegrand, hs v hv]

end Local

/-! ## The global equation and its restriction to a panel -/
section Global
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {A B : ℝ}

/-- `Y` solves the global finite-switch equation with initial state `x`, global driver `W`,
and piecewise strength `s`:
`Y u = x + ∫_{cuts 0}^u reverseDrift (s v) v (Y v) dv + finiteForcing u`. -/
def IsFiniteSwitchSolution (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts)
    (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin n → ℝ) (s : ℝ → ℝ)
    (x : EuclideanSpace ℝ ι) (W : VectorPath A B ι)
    (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι) : Prop :=
  ∀ t : Icc (cuts 0) (cuts (Fin.last n)),
    Y t = x + finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) W) t +
      ∫ r in cuts 0..(t:ℝ), switchDriftIntegrand prior s (hc (Fin.zero_le (Fin.last n))) Y r

variable {n : ℕ} {cuts : Fin (n+1) → ℝ} (hc : Monotone cuts) {strength : Fin n → ℝ} {s : ℝ → ℝ}

include hc in
theorem mem_Icc_of_panel (j : Fin n) {t : ℝ} (ht : t ∈ Icc (cuts j.castSucc) (cuts j.succ)) :
    t ∈ Icc (cuts 0) (cuts (Fin.last n)) :=
  ⟨(hc (Fin.zero_le _)).trans ht.1, ht.2.trans (hc (Fin.le_last _))⟩

include hc in
/-- The integrand is integrable on `[cuts 0, cuts n]`: on each panel it agrees off the
right cut with the continuous single-strength integrand. -/
theorem switchDriftIntegrand_intervalIntegrable (hprior : MemLp id 2 prior)
    (hs : IsPanelStrength cuts strength s) (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι)
    {u v : ℝ} (hu : u ∈ Icc (cuts 0) (cuts (Fin.last n)))
    (hv : v ∈ Icc (cuts 0) (cuts (Fin.last n))) :
    IntervalIntegrable (switchDriftIntegrand prior s (hc (Fin.zero_le (Fin.last n))) Y)
      volume u v := by
  have hY := hc (Fin.zero_le (Fin.last n))
  have key : ∀ k : Fin (n+1), IntervalIntegrable (switchDriftIntegrand prior s hY Y) volume
      (cuts 0) (cuts k) := by
    intro k
    induction k using Fin.induction with
    | zero => exact IntervalIntegrable.refl
    | succ k ih =>
      refine ih.trans ?_
      have hcd := hc (Fin.castSucc_le_succ k)
      rw [intervalIntegrable_congr_uIoo (g := forcedDriftIntegrand prior (strength k) hY Y)]
      · exact forcedDriftIntegrand_intervalIntegrable prior hprior _ hY Y _ _
      · rw [uIoo_of_le hcd]
        exact switchDriftIntegrand_eqOn prior (hs k) hY Y
  exact (key (Fin.last n)).mono_set
    (uIcc_subset_uIcc (Icc_subset_uIcc hu) (Icc_subset_uIcc hv))

include hc in
/-- Values of the strength at the cuts are irrelevant to the integral over a panel. -/
theorem integral_switchDriftIntegrand_panel (hs : IsPanelStrength cuts strength s)
    (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι) (j : Fin n) {t : ℝ}
    (ht : t ∈ Icc (cuts j.castSucc) (cuts j.succ)) :
    ∫ r in (cuts j.castSucc)..t, switchDriftIntegrand prior s (hc (Fin.zero_le (Fin.last n))) Y r =
      ∫ r in (cuts j.castSucc)..t, forcedDriftIntegrand prior (strength j)
        (hc (Fin.zero_le (Fin.last n))) Y r := by
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le ht.1]
  exact (switchDriftIntegrand_eqOn prior (hs j) _ Y).mono (Ioo_subset_Ioo_right ht.2)

include hc in
/-- Panel `j` of the global equation, given the global equation at its left cut, is the
literal single-strength equation with the centered forcing of the same driver. -/
theorem finiteSwitch_global_iff_local (hprior : MemLp id 2 prior)
    (hs : IsPanelStrength cuts strength s) (x : EuclideanSpace ℝ ι)
    (hd : ∀ i, cuts i ∈ Icc A B) (W : VectorPath A B ι)
    (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι) (j : Fin n) {t : ℝ}
    (ht : t ∈ Icc (cuts j.castSucc) (cuts j.succ))
    (hj : forcingExtension (hc (Fin.zero_le (Fin.last n))) Y (cuts j.castSucc) =
      x + finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) W)
          (cuts j.castSucc) +
        ∫ r in cuts 0..(cuts j.castSucc),
          switchDriftIntegrand prior s (hc (Fin.zero_le (Fin.last n))) Y r) :
    (forcingExtension (hc (Fin.zero_le (Fin.last n))) Y t =
      x + finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) W) t +
        ∫ r in cuts 0..t, switchDriftIntegrand prior s (hc (Fin.zero_le (Fin.last n))) Y r) ↔
    (forcingExtension (hc (Fin.zero_le (Fin.last n))) Y t =
      forcingExtension (hc (Fin.zero_le (Fin.last n))) Y (cuts j.castSucc) +
        Real.sqrt (2*strength j) • (forcingExtension ((hd 0).1.trans (hd 0).2) W t -
          forcingExtension ((hd 0).1.trans (hd 0).2) W (cuts j.castSucc)) +
        ∫ r in (cuts j.castSucc)..t, forcedDriftIntegrand prior (strength j)
          (hc (Fin.zero_le (Fin.last n))) Y r) := by
  have hcd := hc (Fin.castSucc_le_succ j)
  have hpj : cuts j.castSucc ∈ Icc (cuts j.castSucc) (cuts j.succ) := ⟨le_rfl, hcd⟩
  have hF := finiteForcing_sub_of_mem_panel (strength := strength)
    (w := forcingExtension ((hd 0).1.trans (hd 0).2) W) hc j ht hpj
  have hY := hc (Fin.zero_le (Fin.last n))
  have h0 : cuts 0 ∈ Icc (cuts 0) (cuts (Fin.last n)) := ⟨le_rfl, hY⟩
  have hi1 := switchDriftIntegrand_intervalIntegrable prior hc hprior hs Y h0
    (mem_Icc_of_panel hc j hpj)
  have hi2 := switchDriftIntegrand_intervalIntegrable prior hc hprior hs Y
    (mem_Icc_of_panel hc j hpj) (mem_Icc_of_panel hc j ht)
  have hI := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hG := integral_switchDriftIntegrand_panel prior hc hs Y j ht
  have hFt : finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) W) t =
      finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) W)
          (cuts j.castSucc) +
        Real.sqrt (2*strength j) • (forcingExtension ((hd 0).1.trans (hd 0).2) W t -
          forcingExtension ((hd 0).1.trans (hd 0).2) W (cuts j.castSucc)) := by
    rw [← hF]; abel
  have e : x + finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) W) t +
        ∫ r in cuts 0..t, switchDriftIntegrand prior s hY Y r =
      forcingExtension hY Y (cuts j.castSucc) +
        Real.sqrt (2*strength j) • (forcingExtension ((hd 0).1.trans (hd 0).2) W t -
          forcingExtension ((hd 0).1.trans (hd 0).2) W (cuts j.castSucc)) +
        ∫ r in (cuts j.castSucc)..t, forcedDriftIntegrand prior (strength j) hY Y r := by
    rw [hFt, hI, hG, hj]
    abel
  rw [e]

include hc in
/-- Extension form of the local equation versus the literal single-strength equation of the
restriction of `Y` to panel `j`, with the centered restriction of the same driver `W`. -/
theorem finiteSwitch_local_iff_restriction (hd : ∀ i, cuts i ∈ Icc A B) (W : VectorPath A B ι)
    (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι) (j : Fin n) :
    (∀ t ∈ Icc (cuts j.castSucc) (cuts j.succ),
      forcingExtension (hc (Fin.zero_le (Fin.last n))) Y t =
        forcingExtension (hc (Fin.zero_le (Fin.last n))) Y (cuts j.castSucc) +
          Real.sqrt (2*strength j) • (forcingExtension ((hd 0).1.trans (hd 0).2) W t -
            forcingExtension ((hd 0).1.trans (hd 0).2) W (cuts j.castSucc)) +
          ∫ r in (cuts j.castSucc)..t, forcedDriftIntegrand prior (strength j)
            (hc (Fin.zero_le (Fin.last n))) Y r) ↔
    IsForcedReversePath prior (strength j) (hc (Fin.castSucc_le_succ j))
      (Y ⟨cuts j.castSucc, hc (Fin.zero_le _), hc (Fin.le_last _)⟩)
      (Real.sqrt (2*strength j) •
        vectorCenteredRestriction (hd j.castSucc).1 (hd j.succ).2 (hc (Fin.castSucc_le_succ j)) W)
      (forcingRestriction (hc (Fin.zero_le _)) (hc (Fin.le_last j.succ)) Y) := by
  have hY := hc (Fin.zero_le (Fin.last n))
  have hcd := hc (Fin.castSucc_le_succ j)
  have hpj : cuts j.castSucc ∈ Icc (cuts j.castSucc) (cuts j.succ) := ⟨le_rfl, hcd⟩
  rw [isForcedReversePath_restriction_iff prior hY (hc (Fin.zero_le _)) (hc (Fin.le_last j.succ))
    (hd j.castSucc).1 (hd j.succ).2 hcd (strength j) W Y]
  have hWc : forcingExtension ((hd 0).1.trans (hd 0).2) W (cuts j.castSucc) =
      W ⟨cuts j.castSucc, hd j.castSucc⟩ := forcingExtension_of_mem _ W (hd j.castSucc)
  have hYc : forcingExtension hY Y (cuts j.castSucc) =
      Y ⟨cuts j.castSucc, hc (Fin.zero_le _), hc (Fin.le_last _)⟩ :=
    forcingExtension_of_mem hY Y (mem_Icc_of_panel hc j hpj)
  refine ⟨fun h t => ?_, fun h t ht => ?_⟩
  · have := h t t.2
    rwa [forcingExtension_of_mem hY Y (mem_Icc_of_panel hc j t.2), hYc, hWc,
      forcingExtension_of_mem _ W ⟨(hd j.castSucc).1.trans t.2.1, t.2.2.trans (hd j.succ).2⟩] at this
  · have := h ⟨t, ht⟩
    rwa [← forcingExtension_of_mem hY Y (mem_Icc_of_panel hc j ht), ← hYc, ← hWc,
      ← forcingExtension_of_mem _ W ⟨(hd j.castSucc).1.trans ht.1, ht.2.trans (hd j.succ).2⟩]
      at this

include hc in
/-- Every panel of a global solution restricts to a solution of the single-strength equation
driven by the centered restriction of the same global driver. -/
theorem IsFiniteSwitchSolution.panel (hprior : MemLp id 2 prior)
    (hs : IsPanelStrength cuts strength s) (hd : ∀ i, cuts i ∈ Icc A B) {x : EuclideanSpace ℝ ι}
    {W : VectorPath A B ι} {Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι}
    (hY : IsFiniteSwitchSolution prior n cuts hc hd strength s x W Y) (j : Fin n) :
    IsForcedReversePath prior (strength j) (hc (Fin.castSucc_le_succ j))
      (Y ⟨cuts j.castSucc, hc (Fin.zero_le _), hc (Fin.le_last _)⟩)
      (Real.sqrt (2*strength j) •
        vectorCenteredRestriction (hd j.castSucc).1 (hd j.succ).2 (hc (Fin.castSucc_le_succ j)) W)
      (forcingRestriction (hc (Fin.zero_le _)) (hc (Fin.le_last j.succ)) Y) := by
  have hcd := hc (Fin.castSucc_le_succ j)
  have hpj : cuts j.castSucc ∈ Icc (cuts j.castSucc) (cuts j.succ) := ⟨le_rfl, hcd⟩
  have hext : ∀ t ∈ Icc (cuts j.castSucc) (cuts j.succ),
      forcingExtension (hc (Fin.zero_le (Fin.last n))) Y t =
        x + finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) W) t +
          ∫ r in cuts 0..t, switchDriftIntegrand prior s (hc (Fin.zero_le (Fin.last n))) Y r := by
    intro t ht
    rw [forcingExtension_of_mem _ Y (mem_Icc_of_panel hc j ht)]
    exact hY ⟨t, mem_Icc_of_panel hc j ht⟩
  rw [← finiteSwitch_local_iff_restriction prior hc hd W Y j]
  intro t ht
  exact (finiteSwitch_global_iff_local prior hc hprior hs x hd W Y j ht (hext _ hpj)).mp (hext t ht)

end Global

/-! ## Existence and uniqueness -/
section Solution
variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {D : ℝ} (hD : 0≤D)
variable (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal D)
variable {A B : ℝ}

/-- The constructed path solves the global equation for every strength function `s` with the
prescribed values on the open panels. -/
theorem finiteReversePath_isSolution_of_panelStrength (n : ℕ) (cuts : Fin (n+1) → ℝ)
    (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin n → ℝ)
    (he : ∀ i, 0≤strength i) {s : ℝ → ℝ} (hs : IsPanelStrength cuts strength s)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    IsFiniteSwitchSolution prior n cuts hc hd strength s p.1 p.2
      (finiteReversePath prior hD hm n cuts hc hd strength he p) := by
  have hprior := memLp_prior_of_nn_moment prior hm
  have hY := hc (Fin.zero_le (Fin.last n))
  suffices key : ∀ k : Fin (n+1), ∀ t : Icc (cuts 0) (cuts (Fin.last n)), (t:ℝ) ≤ cuts k →
      finiteReversePath prior hD hm n cuts hc hd strength he p t =
        p.1 + finiteForcing cuts strength (forcingExtension ((hd 0).1.trans (hd 0).2) p.2) t +
          ∫ r in cuts 0..(t:ℝ), switchDriftIntegrand prior s hY
            (finiteReversePath prior hD hm n cuts hc hd strength he p) r from
    fun t => key (Fin.last n) t t.2.2
  intro k
  induction k using Fin.induction with
  | zero =>
    intro t ht
    have ht0 : t = ⟨cuts 0, le_rfl, hY⟩ := Subtype.ext (le_antisymm ht t.2.1)
    subst ht0
    rw [finiteReversePath_initial prior hD hm n cuts hc hd strength he p]
    simp only [finiteForcing_cuts_zero hc, intervalIntegral.integral_same, add_zero]
  | succ k ih =>
    intro t ht
    by_cases htk : (t:ℝ) ≤ cuts k.castSucc
    · exact ih t htk
    · rw [not_le] at htk
      have hcd := hc (Fin.castSucc_le_succ k)
      have htp : (t:ℝ) ∈ Icc (cuts k.castSucc) (cuts k.succ) := ⟨htk.le, ht⟩
      have hpk : cuts k.castSucc ∈ Icc (cuts k.castSucc) (cuts k.succ) := ⟨le_rfl, hcd⟩
      have hck := mem_Icc_of_panel hc k hpk
      have hglob := ih ⟨cuts k.castSucc, hck⟩ le_rfl
      have hloc : IsForcedReversePath prior (strength k) hcd
          (finiteReversePath prior hD hm n cuts hc hd strength he p ⟨cuts k.castSucc, hck⟩)
          (Real.sqrt (2*strength k) • vectorCenteredRestriction (hd k.castSucc).1 (hd k.succ).2
            hcd p.2)
          (forcingRestriction (hc (Fin.zero_le _)) (hc (Fin.le_last k.succ))
            (finiteReversePath prior hD hm n cuts hc hd strength he p)) := by
        have hrest : forcingRestriction (hc (Fin.zero_le _)) (hc (Fin.le_last k.succ))
            (finiteReversePath prior hD hm n cuts hc hd strength he p) =
            reverseSolutionPath prior hD hm (he k) hcd
              (finiteReversePath prior hD hm n cuts hc hd strength he p ⟨cuts k.castSucc, hck⟩,
                vectorCenteredRestriction (hd k.castSucc).1 (hd k.succ).2 hcd p.2) :=
          ContinuousMap.ext fun u =>
            finiteReversePath_panel prior hD hm n cuts hc hd strength he p k u
        rw [hrest]
        exact reverseSolutionPath_isSolution prior hD hm (he k) hcd _
      have hlocal := (finiteSwitch_local_iff_restriction prior hc hd p.2
        (finiteReversePath prior hD hm n cuts hc hd strength he p) k).mpr hloc
      have hj : forcingExtension hY (finiteReversePath prior hD hm n cuts hc hd strength he p)
          (cuts k.castSucc) = p.1 + finiteForcing cuts strength
            (forcingExtension ((hd 0).1.trans (hd 0).2) p.2) (cuts k.castSucc) +
            ∫ r in cuts 0..(cuts k.castSucc), switchDriftIntegrand prior s hY
              (finiteReversePath prior hD hm n cuts hc hd strength he p) r := by
        rw [forcingExtension_of_mem hY _ hck]
        exact hglob
      have := (finiteSwitch_global_iff_local prior hc hprior hs p.1 hd p.2
        (finiteReversePath prior hD hm n cuts hc hd strength he p) k htp hj).mpr
        (hlocal _ htp)
      rwa [forcingExtension_of_mem hY _ (mem_Icc_of_panel hc k htp)] at this

/-- Deterministic uniqueness: every continuous solution of the global equation is the
constructed path. -/
theorem finiteReversePath_unique_of_panelStrength (n : ℕ) (cuts : Fin (n+1) → ℝ)
    (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin n → ℝ)
    (he : ∀ i, 0≤strength i) {s : ℝ → ℝ} (hs : IsPanelStrength cuts strength s)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι)
    {Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι}
    (hY : IsFiniteSwitchSolution prior n cuts hc hd strength s p.1 p.2 Y) :
    Y = finiteReversePath prior hD hm n cuts hc hd strength he p := by
  have hprior := memLp_prior_of_nn_moment prior hm
  have hY0 := hc (Fin.zero_le (Fin.last n))
  suffices key : ∀ k : Fin (n+1), ∀ t : Icc (cuts 0) (cuts (Fin.last n)), (t:ℝ) ≤ cuts k →
      Y t = finiteReversePath prior hD hm n cuts hc hd strength he p t from
    ContinuousMap.ext fun t => key (Fin.last n) t t.2.2
  intro k
  induction k using Fin.induction with
  | zero =>
    intro t ht
    have ht0 : t = ⟨cuts 0, le_rfl, hY0⟩ := Subtype.ext (le_antisymm ht t.2.1)
    subst ht0
    rw [finiteReversePath_initial prior hD hm n cuts hc hd strength he p]
    have h0 := hY ⟨cuts 0, le_rfl, hY0⟩
    simpa only [finiteForcing_cuts_zero hc, intervalIntegral.integral_same, add_zero] using h0
  | succ k ih =>
    intro t ht
    by_cases htk : (t:ℝ) ≤ cuts k.castSucc
    · exact ih t htk
    · rw [not_le] at htk
      have hcd := hc (Fin.castSucc_le_succ k)
      have htp : (t:ℝ) ∈ Icc (cuts k.castSucc) (cuts k.succ) := ⟨htk.le, ht⟩
      have hpk : cuts k.castSucc ∈ Icc (cuts k.castSucc) (cuts k.succ) := ⟨le_rfl, hcd⟩
      have hck := mem_Icc_of_panel hc k hpk
      have hstart := ih ⟨cuts k.castSucc, hck⟩ le_rfl
      have hz := hY.panel prior hc hprior hs hd k
      have h1 := reverseSolutionPath_eq_of_isSolution prior hD hm (he k) hcd
        (p := (Y ⟨cuts k.castSucc, hck⟩,
          vectorCenteredRestriction (hd k.castSucc).1 (hd k.succ).2 hcd p.2)) hz
      rw [hstart] at h1
      have h2 : forcingRestriction (hc (Fin.zero_le _)) (hc (Fin.le_last k.succ))
            (finiteReversePath prior hD hm n cuts hc hd strength he p) =
            reverseSolutionPath prior hD hm (he k) hcd
              (finiteReversePath prior hD hm n cuts hc hd strength he p ⟨cuts k.castSucc, hck⟩,
                vectorCenteredRestriction (hd k.castSucc).1 (hd k.succ).2 hcd p.2) :=
        ContinuousMap.ext fun u =>
          finiteReversePath_panel prior hD hm n cuts hc hd strength he p k u
      have h3 := congrArg (fun f => f ⟨t, htp⟩) (h1.symm.trans h2.symm)
      exact h3

/-- **Existence.** The finite-switch path solves the global integral equation with the
piecewise strength `strengthAt` (values at the cuts are immaterial: see
`finiteReversePath_isSolution_of_panelStrength`). -/
theorem finiteReversePath_isSolution (n : ℕ) (cuts : Fin (n+1) → ℝ)
    (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin n → ℝ)
    (he : ∀ i, 0≤strength i) (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    IsFiniteSwitchSolution prior n cuts hc hd strength (strengthAt cuts strength) p.1 p.2
      (finiteReversePath prior hD hm n cuts hc hd strength he p) :=
  finiteReversePath_isSolution_of_panelStrength prior hD hm n cuts hc hd strength he
    (isPanelStrength_strengthAt hc) p

/-- **Uniqueness.** Every continuous solution of the global equation is the finite-switch
path. -/
theorem finiteReversePath_unique (n : ℕ) (cuts : Fin (n+1) → ℝ)
    (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin n → ℝ)
    (he : ∀ i, 0≤strength i) (p : EuclideanSpace ℝ ι × VectorPath A B ι)
    {Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι}
    (hY : IsFiniteSwitchSolution prior n cuts hc hd strength (strengthAt cuts strength)
      p.1 p.2 Y) :
    Y = finiteReversePath prior hD hm n cuts hc hd strength he p :=
  finiteReversePath_unique_of_panelStrength prior hD hm n cuts hc hd strength he
    (isPanelStrength_strengthAt hc) p hY

include hD hm in
/-- Existence and uniqueness of the finite-switch solution of the global equation. -/
theorem exists_unique_finiteSolution (n : ℕ) (cuts : Fin (n+1) → ℝ)
    (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin n → ℝ)
    (he : ∀ i, 0≤strength i) (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    ∃! Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι,
      IsFiniteSwitchSolution prior n cuts hc hd strength (strengthAt cuts strength)
        p.1 p.2 Y :=
  ⟨finiteReversePath prior hD hm n cuts hc hd strength he p,
    finiteReversePath_isSolution prior hD hm n cuts hc hd strength he p,
    fun _ hY => finiteReversePath_unique prior hD hm n cuts hc hd strength he p hY⟩

include hD hm in
/-- The choice of the strength at the cuts is immaterial: any `s` with the right values on the
open panels gives the same solutions. -/
theorem isFiniteSwitchSolution_iff_of_panelStrength (n : ℕ) (cuts : Fin (n+1) → ℝ)
    (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin n → ℝ)
    (he : ∀ i, 0≤strength i) {s s' : ℝ → ℝ} (hs : IsPanelStrength cuts strength s)
    (hs' : IsPanelStrength cuts strength s') (p : EuclideanSpace ℝ ι × VectorPath A B ι)
    (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι) :
    IsFiniteSwitchSolution prior n cuts hc hd strength s p.1 p.2 Y ↔
      IsFiniteSwitchSolution prior n cuts hc hd strength s' p.1 p.2 Y := by
  constructor
  · intro hY
    rw [finiteReversePath_unique_of_panelStrength prior hD hm n cuts hc hd strength he hs p hY]
    exact finiteReversePath_isSolution_of_panelStrength prior hD hm n cuts hc hd strength he hs' p
  · intro hY
    rw [finiteReversePath_unique_of_panelStrength prior hD hm n cuts hc hd strength he hs' p hY]
    exact finiteReversePath_isSolution_of_panelStrength prior hD hm n cuts hc hd strength he hs p

/-! ## Regressions -/

include hD hm in
/-- `n = 0`: the solution on the singleton interval is the constant initial path. -/
theorem isFiniteSwitchSolution_zero_iff (cuts : Fin 1 → ℝ) (hc : Monotone cuts)
    (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin 0 → ℝ) (he : ∀ i, 0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) (Y : VectorPath (cuts 0) (cuts (Fin.last 0)) ι) :
    IsFiniteSwitchSolution prior 0 cuts hc hd strength (strengthAt cuts strength) p.1 p.2 Y ↔
      Y = ContinuousMap.const _ p.1 := by
  constructor
  · intro hY
    rw [finiteReversePath_unique prior hD hm 0 cuts hc hd strength he p hY]
    rfl
  · intro hY
    rw [hY]
    exact finiteReversePath_isSolution prior hD hm 0 cuts hc hd strength he p

/-- `n = 1`: the global equation characterizes the single-strength reverse solution driven by
the centered restriction of the driver (`finiteReversePath_one`). -/
theorem isFiniteSwitchSolution_one_iff (cuts : Fin 2 → ℝ) (hc : Monotone cuts)
    (hd : ∀ i, cuts i ∈ Icc A B) (strength : Fin 1 → ℝ) (he : ∀ i, 0≤strength i)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) (Y : VectorPath (cuts 0) (cuts (Fin.last 1)) ι) :
    IsFiniteSwitchSolution prior 1 cuts hc hd strength (strengthAt cuts strength) p.1 p.2 Y ↔
      Y = reverseSolutionPath prior hD hm (he 0) (hc (Fin.zero_le (Fin.last 1)))
        (p.1, vectorCenteredRestriction (hd 0).1 (hd (Fin.last 1)).2
          (hc (Fin.zero_le (Fin.last 1))) p.2) := by
  rw [← finiteReversePath_one prior hD hm cuts hc hd strength he p]
  constructor
  · exact finiteReversePath_unique prior hD hm 1 cuts hc hd strength he p
  · intro hY
    rw [hY]
    exact finiteReversePath_isSolution prior hD hm 1 cuts hc hd strength he p

/-- Zero strengths: the forcing vanishes identically and the equation is purely the drift
equation. -/
theorem isFiniteSwitchSolution_zero_strength_iff (n : ℕ) (cuts : Fin (n+1) → ℝ)
    (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B) (x : EuclideanSpace ℝ ι)
    (W : VectorPath A B ι) (s : ℝ → ℝ) (Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι) :
    IsFiniteSwitchSolution prior n cuts hc hd (fun _ : Fin n => (0:ℝ)) s x W Y ↔
      ∀ t : Icc (cuts 0) (cuts (Fin.last n)), Y t = x +
        ∫ r in cuts 0..(t:ℝ), switchDriftIntegrand prior s (hc (Fin.zero_le (Fin.last n))) Y r := by
  unfold IsFiniteSwitchSolution
  simp only [finiteForcing_zero_strength, add_zero]

include hD hm in
/-- Existence and uniqueness with all strengths zero (no strictness or positivity needed). -/
example (n : ℕ) (cuts : Fin (n+1) → ℝ) (hc : Monotone cuts) (hd : ∀ i, cuts i ∈ Icc A B)
    (p : EuclideanSpace ℝ ι × VectorPath A B ι) :
    ∃! Y : VectorPath (cuts 0) (cuts (Fin.last n)) ι,
      IsFiniteSwitchSolution prior n cuts hc hd (fun _ : Fin n => (0:ℝ))
        (strengthAt cuts (fun _ : Fin n => (0:ℝ))) p.1 p.2 Y :=
  exists_unique_finiteSolution prior hD hm n cuts hc hd _ (fun _ => le_rfl) p

include hD hm in
/-- Repeated cuts (a zero-length first panel) need no strictness hypothesis. -/
example (hd : ∀ i, (![0,0,1] : Fin 3 → ℝ) i ∈ Icc (0:ℝ) 1)
    (p : EuclideanSpace ℝ ι × VectorPath 0 1 ι) :
    ∃! Y : VectorPath ((![0,0,1] : Fin 3 → ℝ) 0) ((![0,0,1] : Fin 3 → ℝ) (Fin.last 2)) ι,
      IsFiniteSwitchSolution prior 2 ![0,0,1]
        (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]) hd ![1,2]
        (strengthAt ![0,0,1] ![1,2]) p.1 p.2 Y :=
  exists_unique_finiteSolution prior hD hm 2 ![0,0,1] _ hd ![1,2]
    (by intro i; fin_cases i <;> norm_num) p

end Solution

end SqrtDiffusion.Diffusion
