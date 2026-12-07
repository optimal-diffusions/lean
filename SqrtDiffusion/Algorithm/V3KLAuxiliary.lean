import SqrtDiffusion.Algorithm.V3KLChain
import SqrtDiffusion.Algorithm.V3KLAuxiliaryArith
import SqrtDiffusion.Algorithm.V3KLRun
import SqrtDiffusion.Probability.FiniteHistoryRenyi
import SqrtDiffusion.Simulation.NestedOneCoinPrescribedBudget

/-! # The auxiliary sampler (`top_down_proof.tex`, Section 8.3, `prop:auxiliary-kl`)

`docs/implementation/V3-kl.md`.

The auxiliary sampler runs the reverse diffusion with strength one on a fixed partition of
`[u_min, u_max]` into `M_aux` intervals, started at `N(0, I_d)`.  On every interval it evaluates the
cached estimate and simulates `eq:auxiliary-diffusion` by the bounded-drift simulation of
Theorem `thm:bounded-drift` with `α = η = 1` and accuracy `ε/(4 M_aux)`.

**Proved here.**

* `auxiliary_klDiv_le` (the error analysis of the proof, after the drift comparison): for the law `P`
  of the exact diffusion on the grid, the law `S₀` of exact simulation of `eq:auxiliary-diffusion` on each
  interval and the law `S_num` of the numerical simulation, all as laws of finite recorded histories,
  `KL(P‖S₀) ≤ κ`, and the conditional `D₂` bound `∫(dκ_i/dη_i)² dη_i ≤ e^{ε_i}` of every interval
  give `KL(P_out‖S_num,out) ≤ 2κ + Σ ε_i`.  The composition of the conditional `D₂` bounds is
  `Simulation.OneCoin.finiteHistory_likelihoodSquare_le` (restricted to the intervals of the
  partition by `finiteHistory_likelihoodSquare_le_of_lt`), and the final inequality is
  `klDiv_le_two_mul_add_of_rnSquare_le` (`V3KLChain`).
* `auxiliary_kl_of_inputs`: the closing arithmetic of `eq:auxiliary-kl`:
  `KL(π_δ‖S) ≤ 60 (ε + L_u ε_sc²)`, from the drift comparison bound
  `KL(P‖S₀) ≤ KL(q_{u_min}‖N(0,I)) + ¼ ∫ E_P|f_exact - f_clipped|² du` and the pointwise energy bound
  of `V3KLAuxiliaryArith.drift_energy_le`.
* `iterate_count_le`, `auxInterval_count_le`, `auxSampler_count_le`: the number of score evaluations on
  every execution of the sampler, as a `ScoreProgram`: `M_aux` intervals, each with one cached
  evaluation and the prescribed subdivision `prescribedSubdivisionOracle` of the bounded-drift
  simulation (`source_prescribed_calls_bound`), is `≤ auxCountBound` (`eq:auxiliary-count`).

**Not proved here** (hypotheses of `auxiliary_kl_of_inputs`, see the documentation): the drift
comparison `lem:drift-comparison` with the chain rule (the bound on `KL(P‖S₀)`), the pointwise
energy bound (the intrinsic moment bound and the filtering representation `eq:auxiliary-filtering`),
and the conditional `D₂` bound of the bounded-drift simulation for the auxiliary drift (`α = η = 1`;
the existing Lean theorem is for the corrector instance).
-/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.V3KL

section Histories

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace.CountablyGenerated (X n)]

/-- The composition of conditional squared likelihood ratio bounds, restricted to the first `n`
kernels (the kernels with index `≥ n` do not occur in the history law at time `n`). -/
theorem finiteHistory_likelihoodSquare_le_of_lt
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (C : ℕ → ℝ≥0∞) (n : ℕ)
    (hAC : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i, κ i a ≪ η i a)
    (hlocal : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i,
      (∫⁻ b, ((κ i a).rnDeriv (η i a) b) ^ 2 ∂η i a) ≤ C i) :
    finiteHistoryLaw μ κ n ≪ finiteHistoryLaw μ η n ∧
    (∫⁻ a, ((finiteHistoryLaw μ κ n).rnDeriv (finiteHistoryLaw μ η n) a) ^ 2
      ∂finiteHistoryLaw μ η n) ≤ ∏ i ∈ Finset.range n, C i := by
  induction n with
  | zero =>
    simp only [finiteHistoryLaw_zero, Finset.range_zero, Finset.prod_empty]
    refine ⟨Measure.AbsolutelyContinuous.rfl, ?_⟩
    calc
      _ = ∫⁻ _ : (Π i : Finset.Iic 0, X i), (1 : ℝ≥0∞) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [μ.rnDeriv_self] with a ha
        simp only [ha, one_pow]
      _ ≤ 1 := by simp
  | succ n ih =>
    have ih' := ih (fun i hi => hAC i (Nat.lt_succ_of_lt hi))
      (fun i hi => hlocal i (Nat.lt_succ_of_lt hi))
    let e := MeasurableEquiv.piSingleton (X := X) n
    let j := MeasurableEquiv.IicProdIoc (X := X) n.le_succ
    let : MeasurableSpace.CountablyGenerated (Π i : Finset.Ioc n (n + 1), X i) :=
      e.symm.measurableEmbedding.comap_eq ▸ MeasurableSpace.CountablyGenerated.comap e.symm
    let : IsMarkovKernel ((κ n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
    let : IsMarkovKernel ((η n).map e) := Kernel.IsMarkovKernel.map _ e.measurable
    have ha : ∀ᵐ a ∂finiteHistoryLaw μ κ n, ((κ n).map e) a ≪ ((η n).map e) a := by
      filter_upwards [hAC n (Nat.lt_succ_self n)] with a ha
      simp only [Kernel.map_apply _ e.measurable]
      exact e.measurableEmbedding.absolutelyContinuous_map ha
    have hl : ∀ᵐ a ∂finiteHistoryLaw μ κ n,
        (∫⁻ b, ((((κ n).map e) a).rnDeriv (((η n).map e) a) b) ^ 2 ∂((η n).map e) a) ≤ C n := by
      filter_upwards [hlocal n (Nat.lt_succ_self n)] with a ha
      simp only [Kernel.map_apply _ e.measurable]
      rw [Simulation.OneCoin.likelihoodSquare_map_eq (κ n a) (η n a) e e.measurableEmbedding]
      exact ha
    have hs := Simulation.OneCoin.likelihoodSquare_compProd_le (finiteHistoryLaw μ κ n)
      (finiteHistoryLaw μ η n) ((κ n).map e) ((η n).map e) ih'.1 ha (C n) hl
    rw [finiteHistoryLaw_succ, finiteHistoryLaw_succ]
    refine ⟨j.measurableEmbedding.absolutelyContinuous_map hs.1, ?_⟩
    rw [Simulation.OneCoin.likelihoodSquare_map_eq _ _ j j.measurableEmbedding]
    calc
      _ ≤ C n * (∏ i ∈ Finset.range n, C i) :=
          hs.2.trans (by simpa only [mul_comm] using mul_le_mul_left ih'.2 (C n))
      _ = ∏ i ∈ Finset.range (n + 1), C i := by rw [Finset.prod_range_succ, mul_comm]

/-- Error analysis of the auxiliary sampler (proof of `prop:auxiliary-kl`, after the drift comparison):
`KL(P‖S_num) ≤ 2 KL(P‖S₀) + D₂(S₀‖S_num)` for the laws of the recorded histories, and data processing
for the output.  `μ` is the initial law `N(0, I_d)`, `κ_i` are the kernels of exact simulation of
`eq:auxiliary-diffusion` and `η_i` the kernels of the numerical simulation. -/
theorem auxiliary_klDiv_le
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (out : (Π i : Finset.Iic n, X i) → Ω) (hout : Measurable out)
    (P : Measure (Π i : Finset.Iic n, X i)) [IsProbabilityMeasure P]
    {κ0 : ℝ} (hP : klDiv P (finiteHistoryLaw μ κ n) ≠ ∞)
    (hκ0 : (klDiv P (finiteHistoryLaw μ κ n)).toReal ≤ κ0)
    (εl : ℕ → ℝ)
    (hAC : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i, κ i a ≪ η i a)
    (hlocal : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i,
      (∫⁻ b, ((κ i a).rnDeriv (η i a) b) ^ 2 ∂η i a) ≤ ENNReal.ofReal (Real.exp (εl i)))
    {ε : ℝ} (hε : ∑ i ∈ Finset.range n, εl i ≤ ε) :
    klDiv (P.map out) ((finiteHistoryLaw μ η n).map out) ≤ ENNReal.ofReal (2 * κ0 + ε) := by
  obtain ⟨hac, hD2⟩ := finiteHistory_likelihoodSquare_le_of_lt μ κ η
    (fun i => ENNReal.ofReal (Real.exp (εl i))) n hAC hlocal
  have hprod : ∏ i ∈ Finset.range n, ENNReal.ofReal (Real.exp (εl i)) ≤
      ENNReal.ofReal (Real.exp ε) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Real.exp_sum]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hε)
  have hchain := klDiv_le_two_mul_add_of_rnSquare_le P (finiteHistoryLaw μ κ n)
    (finiteHistoryLaw μ η n) κ0 ε hP hκ0 hac (hD2.trans hprod)
  exact (klDiv_map_le P (finiteHistoryLaw μ η n) hout).trans hchain

theorem exp_two_le_eight : Real.exp 2 ≤ 8 := by
  have h := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]
  nlinarith [Real.exp_pos 1]

/-- The closing arithmetic of `eq:auxiliary-kl`.  The hypotheses are the document's inputs:

* `hdrift`: the drift comparison `lem:drift-comparison` with the chain rule,
  `KL(P‖S₀) ≤ KL(q_{u_min}‖N(0,I)) + ¼ ∫ E_P|f_exact - f_clipped|² du`, where
  `E u = E_P|f_exact - f_clipped|²` at time `u`;
* `hinit`: `KL(q_{u_min}‖N(0,I)) ≤ ε`;
* `hτ`, `hE`: the clipping tail `eq:auxiliary-clipping-tail` and the pointwise energy bound
  (see `drift_energy_le`);
* `hlocal`, `hAC`, `hε`: the conditional `D₂` bounds of the bounded-drift simulation on the `n = M_aux`
  intervals, with `Σ ε_i ≤ ε` (accuracy `ε/(4 M_aux)` per interval gives `ε_i = (ε/(4M_aux))²`).

The conclusion is `KL(π_δ‖S) ≤ 60 (ε + L_u ε_sc²)`, where `S` is the output law of the numerical
simulation and `π_δ = P_out`. -/
theorem auxiliary_kl_of_inputs
    (μ : Measure (Π i : Finset.Iic 0, X i)) [IsProbabilityMeasure μ]
    (κ η : (n : ℕ) → Kernel (Π i : Finset.Iic n, X i) (X (n + 1)))
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (out : (Π i : Finset.Iic n, X i) → Ω) (hout : Measurable out) (π : Measure Ω)
    (P : Measure (Π i : Finset.Iic n, X i)) [IsProbabilityMeasure P] (hPout : P.map out = π)
    (Einit : ℝ) (E : ℝ → ℝ) {umin umax τ εsc ε C : ℝ} (hu : umin ≤ umax)
    (hint : IntervalIntegrable E MeasureTheory.volume umin umax) (hC : 1 ≤ C) (hε0 : 0 ≤ ε)
    (hinit : Einit ≤ ε)
    (hdrift : klDiv P (finiteHistoryLaw μ κ n) ≤
      ENNReal.ofReal (Einit + (1 / 4) * ∫ u in umin..umax, E u))
    (hτ : τ ≤ ε / (C * (1 + (umax - umin))))
    (hE : ∀ u ∈ Icc umin umax, E u ≤ 3 * (τ + 4 * Real.exp 2 * εsc ^ 2 + 4 * εsc ^ 2))
    (εl : ℕ → ℝ)
    (hAC : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i, κ i a ≪ η i a)
    (hlocal : ∀ i < n, ∀ᵐ a ∂finiteHistoryLaw μ κ i,
      (∫⁻ b, ((κ i a).rnDeriv (η i a) b) ^ 2 ∂η i a) ≤ ENNReal.ofReal (Real.exp (εl i)))
    (hε : ∑ i ∈ Finset.range n, εl i ≤ ε) :
    klDiv π ((finiteHistoryLaw μ η n).map out) ≤
      ENNReal.ofReal (60 * (ε + (umax - umin) * εsc ^ 2)) := by
  have hLu0 : 0 ≤ umax - umin := by linarith
  have henergy := drift_energy_le E hu hint hC hε0 hτ hE
  set κ0 : ℝ := 2 * ε + 3 * (Real.exp 2 + 1) * (umax - umin) * εsc ^ 2 with hκ0def
  have hκ0nn : 0 ≤ κ0 := by
    have := Real.exp_pos 2
    positivity
  have hdrift' : klDiv P (finiteHistoryLaw μ κ n) ≤ ENNReal.ofReal κ0 :=
    hdrift.trans (ENNReal.ofReal_le_ofReal (by rw [hκ0def]; linarith))
  have hne : klDiv P (finiteHistoryLaw μ κ n) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdrift'
  have htoReal : (klDiv P (finiteHistoryLaw μ κ n)).toReal ≤ κ0 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdrift'
    rwa [ENNReal.toReal_ofReal hκ0nn] at this
  have h := auxiliary_klDiv_le μ κ η n out hout P hne htoReal εl hAC hlocal hε
  rw [hPout] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h8 := exp_two_le_eight
  have hq : 0 ≤ (umax - umin) * εsc ^ 2 := by positivity
  rw [hκ0def]
  nlinarith [mul_nonneg hq (sub_nonneg.2 h8)]

end Histories

section Program

open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.ScoreProgram
open SqrtDiffusion.Simulation.OneCoin

variable {d : ℕ}

/-- One interval of the auxiliary sampler, as a score program: the cached evaluation at the
starting point `z` (`cache z`), then the prescribed subdivision of the bounded-drift simulation
with the drift program `drift z m` (one score evaluation per drift evaluation), started at `x0` with
the seeds `q`; `finish` returns the next starting point. -/
def auxInterval (cache : E d → ScoreProgram (Fin d) (E d))
    (drift : E d → E d → ℝ → E d → ScoreProgram (Fin d) (E d))
    (finish : E d → E d → SubdivisionResult d → E d) (C R H ε : ℝ) (x0 : E d)
    (q : PrescribedSeeds d C R 1 H (sourceMomentOrder C R 1 H ε)) (z : E d) :
    ScoreProgram (Fin d) (E d) :=
  (cache z).bind fun m =>
    (prescribedSubdivisionOracle d (drift z m) C R 1 H (sourceMomentOrder C R 1 H ε) x0 q).map
      (finish z m)

/-- The cached evaluation is one score evaluation and the prescribed subdivision uses at most
`(C+1) p + C (C+1) R² H p²`: one interval costs at most `1 + (C+1) p + C(C+1) R² H p²`. -/
theorem auxInterval_count_le (cache : E d → ScoreProgram (Fin d) (E d))
    (drift : E d → E d → ℝ → E d → ScoreProgram (Fin d) (E d))
    (finish : E d → E d → SubdivisionResult d → E d) {C R H ε : ℝ} (x0 : E d)
    (hcache : ∀ z, ExactCalls 1 (cache z))
    (hdrift : ∀ z m, ∀ σ ∈ Icc (0 : ℝ) H, ∀ y, ExactCalls 1 (drift z m σ y))
    (hC : 512 ≤ C) (hH : 0 < H) (hε : 0 < ε) (hεhi : ε < 1 / 4)
    (q : PrescribedSeeds d C R 1 H (sourceMomentOrder C R 1 H ε))
    (score : ℝ → E d → E d) (z : E d) :
    ((run score (auxInterval cache drift finish C R H ε x0 q z)).2.length : ℝ) ≤
      1 + (C + 1) * sourceMomentOrder C R 1 H ε +
        C * (C + 1) * (R ^ 2 * H) * (sourceMomentOrder C R 1 H ε) ^ 2 := by
  unfold auxInterval
  rw [run_bind]
  simp only [run_map, List.length_append]
  have h1 : (run score (cache z)).2.length = 1 := (hcache z).run_length score
  have h2 := source_prescribed_calls_bound d (drift z (run score (cache z)).1) score C R 1 H ε x0 q
    hC one_pos hH hε hεhi (hdrift z _)
  simp only [h1, Nat.cast_add, Nat.cast_one]
  have : R ^ 2 * H / 1 = R ^ 2 * H := div_one _
  rw [this] at h2
  linarith

/-- The `k`-fold iteration of one step of a sampler. -/
def iterateProgram (step : ℕ → E d → ScoreProgram (Fin d) (E d)) : ℕ → E d → ScoreProgram (Fin d) (E d)
  | 0, z => .done z
  | k + 1, z => (step k z).bind (iterateProgram step k)

theorem iterateProgram_count_le (step : ℕ → E d → ScoreProgram (Fin d) (E d)) {b : ℝ}
    (score : ℝ → E d → E d) (hstep : ∀ j z, ((run score (step j z)).2.length : ℝ) ≤ b) :
    ∀ k z, ((run score (iterateProgram step k z)).2.length : ℝ) ≤ k * b := by
  intro k
  induction k with
  | zero => intro z; simp [iterateProgram, run]
  | succ k ih =>
    intro z
    simp only [iterateProgram, run_bind, List.length_append, Nat.cast_add, Nat.cast_succ]
    have := hstep k z
    have := ih (run score (step k z)).1
    nlinarith

/-- The number of score evaluations on every execution of the auxiliary sampler, with
`M_aux = max {1, ⌈L_u⌉}` intervals of length `h_aux = L_u/M_aux` (`eq:auxiliary-parameters`):
at most `auxCountBound C R L_u ε` (`eq:auxiliary-count`).  The score program is
`iterateProgram` of `auxInterval`, whatever the initial point, the seeds and the score. -/
theorem auxSampler_count_le (cache : E d → ScoreProgram (Fin d) (E d))
    (drift : E d → E d → ℝ → E d → ScoreProgram (Fin d) (E d))
    (finish : E d → E d → SubdivisionResult d → E d) {C R Lu ε : ℝ} (x0 : E d)
    (hcache : ∀ z, ExactCalls 1 (cache z))
    (hdrift : ∀ z m, ∀ σ ∈ Icc (0 : ℝ) (Lu / auxM Lu), ∀ y, ExactCalls 1 (drift z m σ y))
    (hC : 512 ≤ C) (hLu : 0 < Lu) (hε : 0 < ε) (hε1 : ε < 1)
    (qs : ℕ → PrescribedSeeds d C R 1 (Lu / auxM Lu)
      (sourceMomentOrder C R 1 (Lu / auxM Lu) (ε / (4 * auxM Lu))))
    (score : ℝ → E d → E d) (z0 : E d) :
    ((run score (iterateProgram (fun j => auxInterval cache drift finish C R (Lu / auxM Lu)
      (ε / (4 * auxM Lu)) x0 (qs j)) (max 1 ⌈Lu⌉₊) z0)).2.length : ℝ) ≤
      auxCountBound C R Lu ε := by
  have hM1 := one_le_auxM Lu
  have hM0 := auxM_pos Lu
  have hH : 0 < Lu / auxM Lu := div_pos hLu hM0
  have hε' : 0 < ε / (4 * auxM Lu) := by positivity
  have hεhi : ε / (4 * auxM Lu) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hstep := fun j z => auxInterval_count_le cache drift finish (C := C) (R := R)
    (H := Lu / auxM Lu) (ε := ε / (4 * auxM Lu)) x0 hcache hdrift hC hH hε' hεhi (qs j) score z
  have hit := iterateProgram_count_le
    (fun j => auxInterval cache drift finish C R (Lu / auxM Lu) (ε / (4 * auxM Lu)) x0 (qs j))
    score hstep (max 1 ⌈Lu⌉₊) z0
  have hcast : (((max 1 ⌈Lu⌉₊ : ℕ)) : ℝ) = auxM Lu := rfl
  rw [hcast] at hit
  unfold auxCountBound auxP
  exact hit

end Program

end SqrtDiffusion.Algorithm.V3KL
