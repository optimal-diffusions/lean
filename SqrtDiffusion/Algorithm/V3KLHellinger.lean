import SqrtDiffusion.Algorithm.V3KLRun
import SqrtDiffusion.Probability.HellingerContraction
import SqrtDiffusion.Probability.EventTransfer

/-! # Hellinger accuracy and expected count under a cap
(`top_down_proof.tex`, Section 8.2, `prop:hellinger-cap`)

`docs/implementation/V3-kl.md`.

Fix a cap `M` with `W₀ < M ≤ W`.  The proof of `prop:hellinger-cap` applies the comparison lemma
`lem:hybrid-comparison` to the comparison process `P = 𝐏_comp` and the implementation `Q = 𝐏`
(both with cap `M`) with the flag "first exception or budget exhaustion", and uses the switched law `R`
(the comparison kernels before the flag, the implementation kernels afterwards).

`CapComparison` records exactly the facts of the proof, as hypotheses about laws of recorded
histories on an abstract measurable space `Ξ`, with the output `out` and the query count `cnt` functions of
the history:

* `lem:comparison-exact`: the output of the comparison process has law `π_δ`;
* `lem:hybrid-comparison` and its proof: `H²(P,Q) ≤ 4 P(flag) + 14 ε₂` and `H²(R,Q) ≤ 7 ε₂`
  (the conclusions `eq:hybrid-comparison` and the sequential Hellinger inequality `eq:hellinger-chain`);
* Claim `claim:exceptions`: the first exception `Exc` has `P`-probability at most `ε_exc`;
* Claim `claim:count`: the random variable `𝒬_good` with `E(𝒬_good - W₀)² ≤ V₀`; the flag is contained in
  the first exception or `{M < 𝒬_good}` (budget exhaustion), and in the first exception when `M = W`;
* the budget rule: the implementation never exceeds the cap, `cnt ≤ M`;
* the coupling of `P` and `R` identically until the flag: a probability law `Π` on `Ξ × Ξ` with
  marginals `P`, `R` such that, `Π`-almost surely, the count of the second coordinate is at most
  `𝒬_good` of the first coordinate, plus `M` on the first exception (the count never exceeds `M`).

`hellingerCap_of_comparison` proves both conclusions of `prop:hellinger-cap` (with explicit
constants `4, 14, 2, 14`).
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

/-- The hypotheses of the proof of `prop:hellinger-cap` for one cap `M` (see the module docstring). -/
structure CapComparison {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    (π : Measure Ω) (M W : ℕ) (W0 V0 εexc ε2 : ℝ) where
  out : Ξ → Ω
  cnt : Ξ → ℕ
  P : Measure Ξ
  Q : Measure Ξ
  R : Measure Ξ
  Pi : Measure (Ξ × Ξ)
  Qgood : Ξ → ℝ
  Exc : Set Ξ
  Fl : Set Ξ
  isProb_P : IsProbabilityMeasure P
  isProb_Q : IsProbabilityMeasure Q
  isProb_R : IsProbabilityMeasure R
  isProb_Pi : IsProbabilityMeasure Pi
  measurable_out : Measurable out
  measurable_cnt : Measurable cnt
  measurable_Qgood : Measurable Qgood
  measurableSet_Exc : MeasurableSet Exc
  measurableSet_Fl : MeasurableSet Fl
  /-- `lem:comparison-exact`: the comparison process has output law `π_δ`. -/
  output_comp : P.map out = π
  /-- `lem:hybrid-comparison`, `H²(P,Q) ≤ 4 P(flag) + 14 ε₂`. -/
  hellinger_PQ : @squaredHellinger _ _ P Q isProb_P isProb_Q ≤ 4 * P.real Fl + 14 * ε2
  /-- the sequential Hellinger inequality for the switched law, `H²(R,Q) ≤ 7 ε₂`. -/
  hellinger_RQ : @squaredHellinger _ _ R Q isProb_R isProb_Q ≤ 7 * ε2
  /-- Claim `claim:exceptions`: probability of the first exception. -/
  prob_exc : P.real Exc ≤ εexc
  /-- Claim `claim:count`: `E_comp (𝒬_good - W₀)² ≤ V₀`. -/
  integrable_good : Integrable (fun x => (Qgood x - W0) ^ 2) P
  moment_good : ∫ x, (Qgood x - W0) ^ 2 ∂P ≤ V0
  /-- The flag is the first exception or the exhaustion of the budget, `𝒬_good > M`. -/
  flag_subset : Fl ⊆ Exc ∪ {x | (M : ℝ) < Qgood x}
  /-- At `M = W` there is no exhaustion. -/
  flag_subset_of_full : M = W → Fl ⊆ Exc
  /-- The budget rule: the implementation never exceeds the cap. -/
  cap_impl : ∀ᵐ x ∂Q, cnt x ≤ M
  /-- The coupling of the comparison process and the switched law until the flag. -/
  coupling_fst : Pi.map Prod.fst = P
  coupling_snd : Pi.map Prod.snd = R
  coupling_count : ∀ᵐ z ∂Pi, (cnt z.2 : ℝ) ≤ Qgood z.1 + M * Exc.indicator (fun _ => (1 : ℝ)) z.1

attribute [instance] CapComparison.isProb_P CapComparison.isProb_Q CapComparison.isProb_R
  CapComparison.isProb_Pi

namespace CapComparison

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] {π : Measure Ω} {M W : ℕ}
  {W0 V0 εexc ε2 : ℝ}

/-- The run law of the implementation: the joint law of the output and the query count. -/
def runLaw (c : CapComparison (Ξ := Ξ) π M W W0 V0 εexc ε2) : Measure (Ω × ℕ) :=
  c.Q.map fun x => (c.out x, c.cnt x)

theorem measurable_run (c : CapComparison (Ξ := Ξ) π M W W0 V0 εexc ε2) :
    Measurable fun x => (c.out x, c.cnt x) :=
  c.measurable_out.prodMk c.measurable_cnt

instance isProbability_runLaw (c : CapComparison (Ξ := Ξ) π M W W0 V0 εexc ε2) :
    IsProbabilityMeasure c.runLaw := by
  unfold runLaw
  infer_instance

theorem output_runLaw (c : CapComparison (Ξ := Ξ) π M W W0 V0 εexc ε2) :
    output c.runLaw = c.Q.map c.out := by
  unfold output runLaw
  rw [Measure.map_map measurable_fst c.measurable_run]
  rfl

theorem expectedCount_runLaw (c : CapComparison (Ξ := Ξ) π M W W0 V0 εexc ε2) :
    expectedCount c.runLaw = ∫⁻ x, (c.cnt x : ℝ≥0∞) ∂c.Q := by
  unfold expectedCount runLaw
  rw [lintegral_map (by fun_prop) c.measurable_run]

/-- Chebyshev's inequality for the budget exhaustion: `P(𝒬_good > M) ≤ V₀/(M - W₀)²`. -/
theorem prob_exhaustion_le {P : Measure Ξ} [IsProbabilityMeasure P] {g : Ξ → ℝ} {W0 V0 M : ℝ}
    (hint : Integrable (fun x => (g x - W0) ^ 2) P) (hmom : ∫ x, (g x - W0) ^ 2 ∂P ≤ V0)
    (hM : W0 < M) : P.real {x | M < g x} ≤ V0 / (M - W0) ^ 2 := by
  have hpos : 0 < (M - W0) ^ 2 := by nlinarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => sq_nonneg (g x - W0)) hint ((M - W0) ^ 2)
  have hsub : {x | M < g x} ⊆ {x | (M - W0) ^ 2 ≤ (g x - W0) ^ 2} := by
    intro x hx
    change M < g x at hx
    change (M - W0) ^ 2 ≤ (g x - W0) ^ 2
    nlinarith
  have hmono : P.real {x | M < g x} ≤ P.real {x | (M - W0) ^ 2 ≤ (g x - W0) ^ 2} :=
    measureReal_mono hsub
  rw [le_div_iff₀ hpos]
  nlinarith

theorem squaredHellinger_congr {P P' Q Q' : Measure Ξ} [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (hP : P = P') (hQ : Q = Q') : squaredHellinger P Q = squaredHellinger P' Q' := by
  subst hP hQ
  rfl

variable [IsProbabilityMeasure π]

/-- The Hellinger accuracy of `prop:hellinger-cap`, `eq:hellinger-cap`:
`H²(π_δ, π̂_M) ≤ 4 (ε_exc + V₀/(M - W₀)²) + 14 ε₂`, the last term of the first bracket being absent at `M = W`. -/
theorem hellinger_le (c : CapComparison (Ξ := Ξ) π M W W0 V0 εexc ε2) (hlt : W0 < M) :
    squaredHellinger π (c.Q.map c.out) ≤
      4 * (εexc + (if M = W then 0 else V0 / ((M : ℝ) - W0) ^ 2)) + 14 * ε2 := by
  have hfl : c.P.real c.Fl ≤ εexc + (if M = W then 0 else V0 / ((M : ℝ) - W0) ^ 2) := by
    split_ifs with hMW
    · have h1 : c.P.real c.Fl ≤ c.P.real c.Exc := measureReal_mono (c.flag_subset_of_full hMW)
      linarith [c.prob_exc]
    · have h1 : c.P.real c.Fl ≤ c.P.real (c.Exc ∪ {x | (M : ℝ) < c.Qgood x}) :=
        measureReal_mono c.flag_subset
      have h2 := measureReal_union_le (μ := c.P) c.Exc {x | (M : ℝ) < c.Qgood x}
      have h3 := prob_exhaustion_le c.integrable_good c.moment_good hlt
      linarith [c.prob_exc]
  have hproc : squaredHellinger (c.P.map c.out) (c.Q.map c.out) ≤ squaredHellinger c.P c.Q :=
    squaredHellinger_map_le c.P c.Q c.out c.measurable_out
  have hπ : squaredHellinger π (c.Q.map c.out) =
      squaredHellinger (c.P.map c.out) (c.Q.map c.out) :=
    squaredHellinger_congr c.output_comp.symm rfl
  rw [hπ]
  linarith [c.hellinger_PQ]

/-- The count as a sum of the indicators of `{k < n}`, `k < M`. -/
theorem sum_ite_lt (n M : ℕ) :
    ∑ k ∈ Finset.range M, (if k < n then (1 : ℝ≥0∞) else 0) = ((min n M : ℕ) : ℝ≥0∞) := by
  rw [Finset.sum_boole]
  have : (Finset.range M).filter (· < n) = Finset.range (min n M) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]

theorem lintegral_cnt_eq_sum {Q : Measure Ξ} {cnt : Ξ → ℕ} (hcnt : Measurable cnt) {M : ℕ}
    (hcap : ∀ᵐ x ∂Q, cnt x ≤ M) :
    ∫⁻ x, (cnt x : ℝ≥0∞) ∂Q = ∑ k ∈ Finset.range M, Q {x | k < cnt x} := by
  have hmeas : ∀ k : ℕ, MeasurableSet {x | k < cnt x} := fun k =>
    measurableSet_lt measurable_const hcnt
  calc ∫⁻ x, (cnt x : ℝ≥0∞) ∂Q
      = ∫⁻ x, ∑ k ∈ Finset.range M, {x | k < cnt x}.indicator (1 : Ξ → ℝ≥0∞) x ∂Q := by
        apply lintegral_congr_ae
        filter_upwards [hcap] with x hx
        have := sum_ite_lt (cnt x) M
        rw [min_eq_left hx] at this
        rw [← this]
        apply Finset.sum_congr rfl
        intro k _
        simp [Set.indicator_apply]
    _ = ∑ k ∈ Finset.range M, ∫⁻ x, {x | k < cnt x}.indicator (1 : Ξ → ℝ≥0∞) x ∂Q := by
        rw [lintegral_finsetSum]
        intro k _
        exact (measurable_const.indicator (hmeas k))
    _ = ∑ k ∈ Finset.range M, Q {x | k < cnt x} := by
        apply Finset.sum_congr rfl
        intro k _
        rw [lintegral_indicator_one (hmeas k)]

theorem sum_le_lintegral_cnt {R : Measure Ξ} {cnt : Ξ → ℕ} (hcnt : Measurable cnt) (M : ℕ) :
    ∑ k ∈ Finset.range M, R {x | k < cnt x} ≤ ∫⁻ x, (cnt x : ℝ≥0∞) ∂R := by
  have hmeas : ∀ k : ℕ, MeasurableSet {x | k < cnt x} := fun k =>
    measurableSet_lt measurable_const hcnt
  calc ∑ k ∈ Finset.range M, R {x | k < cnt x}
      = ∫⁻ x, ∑ k ∈ Finset.range M, {x | k < cnt x}.indicator (1 : Ξ → ℝ≥0∞) x ∂R := by
        rw [lintegral_finsetSum]
        · apply Finset.sum_congr rfl
          intro k _
          rw [lintegral_indicator_one (hmeas k)]
        · intro k _
          exact (measurable_const.indicator (hmeas k))
    _ ≤ ∫⁻ x, (cnt x : ℝ≥0∞) ∂R := by
        apply lintegral_mono
        intro x
        show (∑ k ∈ Finset.range M, {x | k < cnt x}.indicator (1 : Ξ → ℝ≥0∞) x) ≤ (cnt x : ℝ≥0∞)
        have := sum_ite_lt (cnt x) M
        have h2 : ∑ k ∈ Finset.range M, {x | k < cnt x}.indicator (1 : Ξ → ℝ≥0∞) x =
            ((min (cnt x) M : ℕ) : ℝ≥0∞) := by
          rw [← this]
          apply Finset.sum_congr rfl
          intro k _
          simp [Set.indicator_apply]
        rw [h2]
        exact_mod_cast min_le_left _ _

/-- `E_comp 𝒬_good ≤ W₀ + √V₀` from `E(𝒬_good - W₀)² ≤ V₀` (the inequality
`|t| ≤ t²/(2s) + s/2`, `s = √V₀`), with the contribution `M ε_exc` of the first exception. -/
theorem lintegral_good_le {P : Measure Ξ} [IsProbabilityMeasure P] {g : Ξ → ℝ} {W0 V0 Mr εexc : ℝ}
    {Exc : Set Ξ} (hExc : MeasurableSet Exc) (hW0 : 0 ≤ W0) (hV0 : 0 < V0) (hM : 0 ≤ Mr)
    (hint : Integrable (fun x => (g x - W0) ^ 2) P) (hmom : ∫ x, (g x - W0) ^ 2 ∂P ≤ V0)
    (hexc : P.real Exc ≤ εexc) :
    ∫⁻ x, ENNReal.ofReal (g x + Mr * Exc.indicator (1 : Ξ → ℝ) x) ∂P ≤
      ENNReal.ofReal (W0 + Real.sqrt V0 + Mr * εexc) := by
  set s := Real.sqrt V0 with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hV0
  have hss : s ^ 2 = V0 := Real.sq_sqrt hV0.le
  set h : Ξ → ℝ := fun x => W0 + s / 2 + (g x - W0) ^ 2 / (2 * s) + Mr * Exc.indicator 1 x with hh
  have hind : Integrable (Exc.indicator (1 : Ξ → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hExc
  have hh_int : Integrable h P :=
    (((integrable_const _).add (hint.div_const (2 * s))).add (hind.const_mul Mr))
  have hh_nn : 0 ≤ᵐ[P] h := Filter.Eventually.of_forall fun x => by
    have : 0 ≤ Exc.indicator (1 : Ξ → ℝ) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
    simp only [hh]
    positivity
  have hpoint : ∀ x, g x + Mr * Exc.indicator (1 : Ξ → ℝ) x ≤ h x := by
    intro x
    have h1 : g x - W0 ≤ s / 2 + (g x - W0) ^ 2 / (2 * s) := by
      rw [← sub_nonneg]
      have : s / 2 + (g x - W0) ^ 2 / (2 * s) - (g x - W0) = (s - (g x - W0)) ^ 2 / (2 * s) := by
        field_simp
        ring
      rw [this]
      positivity
    simp only [hh]
    linarith
  have hlint : ENNReal.ofReal (∫ x, h x ∂P) = ∫⁻ x, ENNReal.ofReal (h x) ∂P :=
    ofReal_integral_eq_lintegral_ofReal hh_int hh_nn
  have hint_h : ∫ x, h x ∂P = W0 + s / 2 + (∫ x, (g x - W0) ^ 2 ∂P) / (2 * s) +
      Mr * P.real Exc := by
    have e1 := integral_add (μ := P)
      (f := fun x => W0 + s / 2 + (g x - W0) ^ 2 / (2 * s)) (g := fun x => Mr * Exc.indicator 1 x)
      ((integrable_const _).add (hint.div_const (2 * s))) (hind.const_mul Mr)
    have e2 := integral_add (μ := P) (f := fun _ => W0 + s / 2)
      (g := fun x => (g x - W0) ^ 2 / (2 * s)) (integrable_const _) (hint.div_const (2 * s))
    have e3 : ∫ x, Exc.indicator (1 : Ξ → ℝ) x ∂P = P.real Exc := integral_indicator_one hExc
    simp only [hh]
    rw [e1, e2, integral_const_mul, integral_div, e3]
    simp
  have hbound : ∫ x, h x ∂P ≤ W0 + s + Mr * εexc := by
    rw [hint_h]
    have : (∫ x, (g x - W0) ^ 2 ∂P) / (2 * s) ≤ s / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  calc ∫⁻ x, ENNReal.ofReal (g x + Mr * Exc.indicator (1 : Ξ → ℝ) x) ∂P
      ≤ ∫⁻ x, ENNReal.ofReal (h x) ∂P :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpoint x)
    _ = ENNReal.ofReal (∫ x, h x ∂P) := hlint.symm
    _ ≤ ENNReal.ofReal (W0 + s + Mr * εexc) := ENNReal.ofReal_le_ofReal hbound

theorem measure_le_two_mul_add {P Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (t : Set Ξ) :
    Q t ≤ 2 * P t + ENNReal.ofReal (2 * squaredHellinger P Q) := by
  have h := measureReal_le_two_mul_add_two_mul_squaredHellinger P Q t
  have hH := squaredHellinger_nonneg P Q
  calc Q t = ENNReal.ofReal (Q.real t) := (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (2 * P.real t + 2 * squaredHellinger P Q) := ENNReal.ofReal_le_ofReal h
    _ = 2 * P t + ENNReal.ofReal (2 * squaredHellinger P Q) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        simp

omit [IsProbabilityMeasure π] in
/-- The expected count of `prop:hellinger-cap`, `eq:expected-count-cap`:
`E 𝒬_M ≤ 2 (W₀ + √V₀ + M ε_exc) + 14 M ε₂`. -/
theorem expectedCount_le (c : CapComparison (Ξ := Ξ) π M W W0 V0 εexc ε2) (hW0 : 0 ≤ W0)
    (hV0 : 0 < V0) (hε2 : 0 ≤ ε2) :
    expectedCount c.runLaw ≤
      ENNReal.ofReal (2 * (W0 + Real.sqrt V0 + M * εexc) + 14 * M * ε2) := by
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  -- the switched law
  have hcn : Measurable fun x => (c.cnt x : ℝ≥0∞) :=
    (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp c.measurable_cnt
  have hmeasG : Measurable fun x => c.Qgood x +
      (M : ℝ) * c.Exc.indicator (1 : Ξ → ℝ) x :=
    c.measurable_Qgood.add ((measurable_const (a := (M : ℝ))).mul
      ((measurable_one : Measurable (1 : Ξ → ℝ)).indicator c.measurableSet_Exc))
  have hR : ∫⁻ x, (c.cnt x : ℝ≥0∞) ∂c.R ≤ ENNReal.ofReal (W0 + Real.sqrt V0 + M * εexc) := by
    rw [← c.coupling_snd, lintegral_map hcn measurable_snd]
    calc ∫⁻ z, (c.cnt z.2 : ℝ≥0∞) ∂c.Pi
        ≤ ∫⁻ z, ENNReal.ofReal (c.Qgood z.1 +
            (M : ℝ) * c.Exc.indicator (1 : Ξ → ℝ) z.1) ∂c.Pi := by
          apply lintegral_mono_ae
          filter_upwards [c.coupling_count] with z hz
          have : (c.cnt z.2 : ℝ≥0∞) = ENNReal.ofReal (c.cnt z.2 : ℝ) := by simp
          rw [this]
          exact ENNReal.ofReal_le_ofReal hz
      _ = ∫⁻ x, ENNReal.ofReal (c.Qgood x + (M : ℝ) * c.Exc.indicator (1 : Ξ → ℝ) x) ∂c.P := by
          rw [← c.coupling_fst, lintegral_map (f := fun x => ENNReal.ofReal (c.Qgood x +
            (M : ℝ) * c.Exc.indicator (1 : Ξ → ℝ) x))
            (ENNReal.measurable_ofReal.comp hmeasG) measurable_fst]
      _ ≤ _ := lintegral_good_le c.measurableSet_Exc hW0 hV0 hM0 c.integrable_good
            c.moment_good c.prob_exc
  -- from the switched law to the implementation
  have hQR : ∫⁻ x, (c.cnt x : ℝ≥0∞) ∂c.Q ≤
      2 * ∫⁻ x, (c.cnt x : ℝ≥0∞) ∂c.R + (M : ℝ≥0∞) * ENNReal.ofReal (14 * ε2) := by
    rw [lintegral_cnt_eq_sum c.measurable_cnt c.cap_impl]
    have hev : ∀ k : ℕ, c.Q {x | k < c.cnt x} ≤
        2 * c.R {x | k < c.cnt x} + ENNReal.ofReal (14 * ε2) := fun k =>
      (measure_le_two_mul_add (P := c.R) (Q := c.Q) _).trans
        (add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by linarith [c.hellinger_RQ])))
    calc ∑ k ∈ Finset.range M, c.Q {x | k < c.cnt x}
        ≤ ∑ k ∈ Finset.range M, (2 * c.R {x | k < c.cnt x} + ENNReal.ofReal (14 * ε2)) :=
          Finset.sum_le_sum fun k _ => hev k
      _ = 2 * ∑ k ∈ Finset.range M, c.R {x | k < c.cnt x} + (M : ℝ≥0∞) * ENNReal.ofReal (14 * ε2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp
      _ ≤ 2 * ∫⁻ x, (c.cnt x : ℝ≥0∞) ∂c.R + (M : ℝ≥0∞) * ENNReal.ofReal (14 * ε2) := by
          gcongr
          exact sum_le_lintegral_cnt c.measurable_cnt M
  rw [expectedCount_runLaw]
  calc ∫⁻ x, (c.cnt x : ℝ≥0∞) ∂c.Q
      ≤ 2 * ENNReal.ofReal (W0 + Real.sqrt V0 + M * εexc) +
        (M : ℝ≥0∞) * ENNReal.ofReal (14 * ε2) := by
        refine hQR.trans ?_
        gcongr
    _ = ENNReal.ofReal (2 * (W0 + Real.sqrt V0 + M * εexc) + 14 * M * ε2) := by
        have hexc0 : 0 ≤ εexc := le_trans measureReal_nonneg c.prob_exc
        have hnn : 0 ≤ W0 + Real.sqrt V0 + M * εexc := by positivity
        have e1 : 2 * ENNReal.ofReal (W0 + Real.sqrt V0 + M * εexc) =
            ENNReal.ofReal (2 * (W0 + Real.sqrt V0 + M * εexc)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp
        have e2 : (M : ℝ≥0∞) * ENNReal.ofReal (14 * ε2) = ENNReal.ofReal (M * (14 * ε2)) := by
          rw [ENNReal.ofReal_mul hM0]
          simp
        rw [e1, e2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end CapComparison

end SqrtDiffusion.Algorithm.V3KL
