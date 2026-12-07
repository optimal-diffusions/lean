import SqrtDiffusion.Complexity.V3Count.Gamma
import SqrtDiffusion.Complexity.V3Count.Markov

/-! # `lem:auxiliary-failures` (`top_down_proof.tex`, l. 2061--2073)

`docs/implementation/V3-count.md`.

Let `S` be a schedule, `h_f ≤ h ≤ h_c` a coarse step size, `u = s + 3h`, and `Γ_k` the set `virtualGamma S prior h cv s k` of
starting points at which the virtual certificates preceding an auxiliary point of the row `k` hold.  For an auxiliary point
`x₁ = Z^E(u) + Δ(z)` of the virtual construction (formed with `ρ_* = 26/25`), `x_θ = Z^E(u) + θΔ(z)`:

* `bad_cases` (pointwise): on `Γ_k`, `|A*_{u,x₁}|_F > c_v L_h` forces either a large covariance `|C_u(x₁)|_F > c_v L_h/2`, or a
  large segment integral `∫₀¹ tr 𝒮_h(C_u(x_θ)) dθ ≥ r/(4hδ)` (`r = √(c_v L_h)`), through the identity
  `hC = hC(I+hC)⁻¹ + h²𝒮_h(C)` and `D m_u = C_u` (`ofReal_norm_posteriorMean_sub_le`), the Euler mean offset
  `|ζ|² ≤ 8 c_v² L_h/𝔏₂` (`virtual_euler_moment`) and the displacement `|Δ| ≤ δ` of the prefix induction.
* `auxiliary_failures`: the probability of the second case is bounded by Markov's inequality, the segment domination
  `(x_θ)_#(1_{Γ_k} q_s) ≤ e^{3/2} q_u` (`prop:exact-domination` at `ρ_*`,
  `RhoStar.ExpG.coarseAuxiliarySegment_kept_outputLaw_le`) and `E_{q_u} tr 𝒮_h(C_u) ≤ Δ_h(u)/h`; the first case by the
  domination at `θ = 1` and the covariance tail of `mmse_increment`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open InformationTheory

namespace SqrtDiffusion.Complexity.V3Count

open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Parameters
open SqrtDiffusion.Algorithm.DirectApprox SqrtDiffusion.Complexity.V3Mmse

variable {S : DirApproxSchedData}
variable {prior : Measure (EuclideanSpace ℝ (Fin S.data.d))} [IsProbabilityMeasure prior]

/-- `δ = A C_* J⁴ h √(L_h/𝔏₂)`, the displacement bound `h|β_g|` of an auxiliary point
(`coarseTrajectoryDelta`, `prop:geometry`(d)). -/
abbrev auxDelta (S : DirApproxSchedData) (h : ℝ) : ℝ :=
  coarseTrajectoryDelta S.J S.L2 h (S.tol h) S.X.Cstar

theorem auxDelta_pos {h : ℝ} (hh : 0 < h) : 0 < auxDelta S h := by
  unfold auxDelta coarseTrajectoryDelta
  have hA := coarseTrajectoryA_pos
  have hC : 0 < S.X.Cstar := lt_of_lt_of_le (by norm_num) S.X.Cstar_ge
  have hJ : (0 : ℝ) < S.J := by
    have := S.sched.common.J_pos
    exact_mod_cast this
  have hL := S.tol_pos h
  have hb := S.L2_pos
  have : 0 < Real.sqrt (S.tol h / S.L2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- **The pointwise dichotomy of `lem:auxiliary-failures`.**  For a starting point `z` of `Γ_k` (the certificates (V1)--(V3) of the
step and the Euler look-ahead point), an auxiliary point `x₁ = Z^E(u) + Δ` with `|Δ| ≤ δ ≤ h r/4`, `r = √(c_v L_h)`, a second moment
`|A*_{u,x₁}|_F > c_v L_h` forces a large covariance at `x₁` or a large segment integral. -/
theorem bad_cases {h : ℝ} (hh : 0 < h) (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000)
    (hprior : MemLp id 2 prior) {s : ℝ} {z : EuclideanSpace ℝ (Fin S.data.d)}
    (hz : z ∈ virtualGamma S prior h cv s 0) (Δ : EuclideanSpace ℝ (Fin S.data.d)) {δ : ℝ} (hδ0 : 0 < δ)
    (hΔ : ‖Δ‖ ≤ δ) (hδ : δ ≤ h * Real.sqrt (cv * S.tol h) / 4)
    (hbad : cv * S.tol h < Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
      (eulerMap prior s (3 * h) z + Δ)))) :
    cv * S.tol h / 2 < Real.sqrt (frobeniusSq (channelCovMat prior (s + 3 * h) (eulerMap prior s (3 * h) z + Δ))) ∨
    ENNReal.ofReal (Real.sqrt (cv * S.tol h) / (4 * h * δ)) ≤
      ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal (Matrix.trace (Smat h
        (channelCovMat prior (s + 3 * h) (eulerMap prior s (3 * h) z + θ • Δ)))) := by
  set L := S.tol h with hL
  set xE := eulerMap prior s (3 * h) z with hxE
  set v := Real.exp (3 * h) with hv
  have hLpos : 0 < L := S.tol_pos h
  have hv1 : 1 ≤ v := Real.one_le_exp (by linarith)
  have hvinv : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
  have hv0 : 0 < v := Real.exp_pos _
  set r := Real.sqrt (cv * L) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr2 : r ^ 2 = cv * L := Real.sq_sqrt (by positivity)
  by_cases hcase : cv * L / 2 < Real.sqrt (frobeniusSq (channelCovMat prior (s + 3 * h) (xE + Δ)))
  · exact Or.inl hcase
  right
  have hcase := not_lt.mp hcase
  set x1 := xE + Δ with hx1
  -- (iii) of the certificates
  have hcert := (Tests.testedSecondMomentMatrix_certificates prior s v z x1).2.2
  have hbase : Real.sqrt (frobeniusSq (Tests.testedBaseCovariance prior s v x1)) ≤
      Real.sqrt (frobeniusSq (channelCovMat prior (s + 3 * h) x1)) := by
    rw [Tests.frobenius_testedBaseCovariance, hv, Real.log_exp]
    have hi : v⁻¹ ^ 2 ≤ 1 := by
      have h0 : 0 ≤ v⁻¹ := by positivity
      nlinarith
    calc v⁻¹ ^ 2 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) x1))
        ≤ 1 * Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (s + 3 * h) x1)) :=
          mul_le_mul_of_nonneg_right hi (Real.sqrt_nonneg _)
      _ = _ := one_mul _
  have ha2 : cv * L / 2 < ‖Tests.testedMeanOffset prior s v z x1‖ ^ 2 := by linarith
  -- the Euler mean offset
  have hKLr : (klDiv (Channel.posterior prior s z)
      (Channel.posterior prior (s + 3 * h) (coarseTrajectoryEuler prior s h z))).toReal ≤ cv / S.L2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hz.2.2.2.1
    rwa [ENNReal.toReal_ofReal (by have := S.L2_pos; positivity)] at this
  have hbig := S.L2_ge_big
  have hL2 := S.L2_pos
  have hη0 : 0 ≤ cv / S.L2 := by positivity
  have hη2 : cv / S.L2 ≤ 1 / 2 := by
    rw [div_le_iff₀ hL2]; nlinarith
  obtain ⟨hoff, -⟩ := RhoStar.ExpG.virtual_euler_moment prior s h hh.le z (by positivity) hη0 hη2 hz.2.1
    hz.2.2.1 hKLr
  have hEu : coarseTrajectoryEuler prior s h z = xE := by
    rw [hxE]; exact coarseTrajectoryEuler_eq_eulerMap prior s h z
  rw [hEu] at hoff
  have hb2 : ‖Tests.testedMeanOffset prior s v z xE‖ ^ 2 ≤ r ^ 2 / 100 := by
    refine hoff.trans ?_
    rw [hr2]
    have h1 : 8 * (cv / S.L2) * (cv * L) ≤ cv * L / 100 := by
      have : 8 * (cv / S.L2) ≤ 1 / 100 := by
        rw [div_eq_mul_inv]
        have hinv : (S.L2)⁻¹ ≤ 1 / 147460 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) hbig
        nlinarith
      nlinarith [mul_pos hcv0 hLpos]
    linarith
  -- the offsets differ by `v⁻¹ (m_u(x₁) - m_u(xE))`
  have hdiff : Tests.testedMeanOffset prior s v z x1 - Tests.testedMeanOffset prior s v z xE =
      v⁻¹ • (Channel.posteriorMean prior (s + 3 * h) x1 - Channel.posteriorMean prior (s + 3 * h) xE) := by
    unfold Tests.testedMeanOffset Tests.testedBaseMean
    rw [hv, Real.log_exp, smul_sub]
    abel
  set a := ‖Tests.testedMeanOffset prior s v z x1‖ with ha
  set b := ‖Tests.testedMeanOffset prior s v z xE‖ with hb
  have hab : r / 2 ≤ a - b := by
    by_contra hcon
    have hcon := not_le.mp hcon
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have : b ≤ r / 10 := by
      have : b ^ 2 ≤ (r / 10) ^ 2 := by nlinarith
      exact (abs_le_of_sq_le_sq' this (by positivity)).2
    have h2 : a < r / 2 + r / 10 := by linarith
    have : a ^ 2 < (r / 2 + r / 10) ^ 2 := by nlinarith
    nlinarith
  have hΔm : r / 2 ≤ ‖Channel.posteriorMean prior (s + 3 * h) x1 - Channel.posteriorMean prior (s + 3 * h) xE‖ := by
    have h1 : a - b ≤ ‖Tests.testedMeanOffset prior s v z x1 - Tests.testedMeanOffset prior s v z xE‖ :=
      norm_sub_norm_le _ _
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    have h2 : v⁻¹ * ‖Channel.posteriorMean prior (s + 3 * h) x1 - Channel.posteriorMean prior (s + 3 * h) xE‖ ≤
        ‖Channel.posteriorMean prior (s + 3 * h) x1 - Channel.posteriorMean prior (s + 3 * h) xE‖ := by
      nlinarith [norm_nonneg (Channel.posteriorMean prior (s + 3 * h) x1 - Channel.posteriorMean prior (s + 3 * h) xE)]
    linarith
  -- the segment inequality
  have hftc := ofReal_norm_posteriorMean_sub_le prior hprior (s + 3 * h) xE Δ hh
  set Φ := ∫⁻ θ in Ioc (0 : ℝ) 1, ENNReal.ofReal (Matrix.trace (Smat h
    (channelCovMat prior (s + 3 * h) (xE + θ • Δ)))) with hΦ
  have h3 : ENNReal.ofReal (r / 2) ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (h * δ) * Φ := by
    refine (ENNReal.ofReal_le_ofReal hΔm).trans (hftc.trans ?_)
    refine add_le_add (ENNReal.ofReal_le_ofReal ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    · rw [div_le_iff₀ hh]
      nlinarith [norm_nonneg Δ]
    · exact mul_le_mul_of_nonneg_left hΔ hh.le
  have h4 : ENNReal.ofReal (r / 4) ≤ ENNReal.ofReal (h * δ) * Φ := by
    have h5 : ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) ≤
        ENNReal.ofReal (r / 4) + ENNReal.ofReal (h * δ) * Φ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), show r / 4 + r / 4 = r / 2 by ring]
      exact h3
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp h5
  have hhδ : 0 < h * δ := by positivity
  have h6 : ENNReal.ofReal (h * δ) * ENNReal.ofReal (r / (4 * h * δ)) =
      ENNReal.ofReal (r / 4) := by
    rw [← ENNReal.ofReal_mul hhδ.le]
    congr 1
    field_simp
  rw [← h6] at h4
  have hne : ENNReal.ofReal (h * δ) ≠ 0 := by simpa using hhδ
  exact (ENNReal.mul_le_mul_iff_right hne ENNReal.ofReal_ne_top).mp h4 |> fun h => by simpa using h


/-- **`lem:auxiliary-failures`** (`eq:auxiliary-failure`).  Let `s` be a starting time, `u = s + 3h`, `Γ_k` the set of starting points
at which the virtual certificates preceding the auxiliary points of the row `k` hold, and `x₁ = Z^E(u) + Δ(z)` an auxiliary point
of the row `k` of the virtual construction (`ρ_* = 26/25`).  If the displacement `δ = A C_* J⁴ h √(L_h/𝔏₂)` of an auxiliary point
satisfies `δ ≤ h √(c_v L_h)/4` (the schedule fact `|β_g| ≪ √L_h`), then, with `L'' = c_v L_h/2`,

  `q_s{z ∈ Γ_k : |A*_{u,x₁}|_F > c_v L_h} ≤ e^{3/2} ((1+hL'')/(hL''²) + 4δ/√(c_v L_h)) Δ_h(u)`.

In the notation of the document the coefficient is `(1+hL_h)/(hL_h²) + h/√𝔏₂` up to powers of `𝔏₁` (`4δ/√(c_v L_h) =
4 A C_* J⁴ h/√(c_v 𝔏₂)`). -/
theorem auxiliary_failures (hprior : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior ≠ ∞) {h : ℝ} (hlo : S.hF ≤ h)
    (hhi : h ≤ S.hC) {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv ≤ 1 / 32000) (s : ℝ) (k : Fin S.J)
    (a : Posterior.HullIndex S.J) (hδ : auxDelta S h ≤ h * Real.sqrt (cv * S.tol h) / 4) :
    (Channel.outputLaw prior s).real {z | z ∈ virtualGamma S prior h cv s k.val ∧
        cv * S.tol h < Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s (Real.exp (3 * h)) z
          (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z
            (k, a))))} ≤
      (Real.exp (3 / 2) * ((1 + h * (cv * S.tol h / 2)) / (h * (cv * S.tol h / 2) ^ 2)) +
        Real.exp (3 / 2) * (4 * auxDelta S h / Real.sqrt (cv * S.tol h))) * mmseDecrement prior h (s + 3 * h) := by
  have hh : 0 < h := S.sched.hF_pos.trans_le hlo
  have hL2 := S.L2_pos
  have hLpos := S.tol_pos h
  have hp : MemLp id 2 prior := memLp_id_two_of_lintegral_norm_sq_ne_top prior hprior
  have hJ := S.sched.common.two_le_J
  set Γ := virtualGamma S prior h cv s k.val with hΓdef
  have hΓ : MeasurableSet Γ := measurableSet_virtualGamma h cv s k.val
  have pp := RhoJ.ExpG.CoarseTrajectoryScale.mk' (S.scale hlo hhi) RhoJ.ExpG.lastExp_range.1
    RhoJ.ExpG.lastExp_range.2
  have h3 := S.three_h_le_log_two hlo hhi
  have hC := S.X.Cstar_ge
  have heps : 0 < 1 / S.L2 ^ 2 := by positivity
  have hepsL : 1 / S.L2 ^ 2 ≤ S.tol h := by
    have h1 : (1 : ℝ) ≤ S.tol h := S.sched.retainedCal_one_le_tolerance hhi
    have h3 : 1 / S.L2 ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := S.L2_ge_big
      nlinarith
    linarith
  have hg : ∀ z ∈ Γ, RhoStar.ExpG.RhoGood RhoJ.ExpG.lastExp ((S.J : ℝ) / 25) prior hJ s h S.X.Cstar
      (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z k.val :=
    fun z hz => virtual_rhoStarGood_prefix hlo hhi hcv0.le hcv1 s k.isLt.le hz
  have hdom : ∀ θ ∈ Icc (0 : ℝ) 1, ((Channel.outputLaw prior s).restrict Γ).map
      (RhoStar.coarseAuxiliarySegment ((S.J : ℝ) / 25) prior hJ s h S.X.Cstar (k, a) θ) ≤
      ENNReal.ofReal (Real.exp (3 / 2)) • Channel.outputLaw prior (s + 3 * h) := fun θ hθ =>
    RhoStar.ExpG.coarseAuxiliarySegment_kept_outputLaw_le ((S.J : ℝ) / 25) prior hprior hJ s h S.X.Cstar
      (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 pp h3 hC heps hepsL k.val k.isLt.le Γ hΓ hg k le_rfl a θ hθ
  set xE : EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d) := eulerMap prior s (3 * h) with hxE
  set Δ : EuclideanSpace ℝ (Fin S.data.d) → EuclideanSpace ℝ (Fin S.data.d) :=
    RhoStar.coarseAuxPerturbation ((S.J : ℝ) / 25) prior hJ s h S.X.Cstar (k, a) with hΔdef
  have hxEm : Measurable xE := (continuous_eulerMap prior hp s (3 * h)).measurable
  have hΔm : Measurable Δ :=
    (RhoStar.continuous_coarseAuxPerturbation ((S.J : ℝ) / 25) prior hJ s h S.X.Cstar hp (k, a)).measurable
  have hdom' : ∀ θ ∈ Icc (0 : ℝ) 1, ((Channel.outputLaw prior s).restrict Γ).map (fun z => xE z + θ • Δ z) ≤
      ENNReal.ofReal (Real.exp (3 / 2)) • Channel.outputLaw prior (s + 3 * h) := fun θ hθ => hdom θ hθ
  set δ := auxDelta S h with hδdef
  have hδ0 : 0 < δ := auxDelta_pos hh
  set r := Real.sqrt (cv * S.tol h) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set L'' := cv * S.tol h / 2 with hL''
  have hL''0 : 0 < L'' := by positivity
  set T := r / (4 * h * δ) with hT
  have hT0 : 0 < T := by positivity
  set ν := Channel.outputLaw prior s with hν
  set Q := Channel.outputLaw prior (s + 3 * h) with hQ
  set c := Real.exp (3 / 2) with hc
  have hc0 : 0 ≤ c := (Real.exp_pos _).le
  set S1 : Set (EuclideanSpace ℝ (Fin S.data.d)) := {z | z ∈ Γ ∧ L'' < Real.sqrt (frobeniusSq
    (channelCovMat prior (s + 3 * h) (xE z + Δ z)))} with hS1
  set S2 : Set (EuclideanSpace ℝ (Fin S.data.d)) := {z | z ∈ Γ ∧ ENNReal.ofReal T ≤
    segmentTrace prior (s + 3 * h) h xE Δ z} with hS2
  have hsub : {z | z ∈ Γ ∧ cv * S.tol h < Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s
      (Real.exp (3 * h)) z (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h
        S.X.Cstar z (k, a))))} ⊆ S1 ∪ S2 := by
    intro z ⟨hzΓ, hbad⟩
    have hz0 : z ∈ virtualGamma S prior h cv s 0 := virtualGamma_anti (Nat.zero_le _) hzΓ
    have hpt : RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h S.X.Cstar z
        (k, a) = xE z + Δ z := RhoStar.coarsePotentialPoint_eq_euler_add _ prior hJ s h S.X.Cstar (k, a) z
    rw [hpt] at hbad
    have hΔz : ‖Δ z‖ ≤ δ :=
      RhoStar.ExpG.coarseAuxPerturbation_prefix_norm ((S.J : ℝ) / 25) prior hJ s h S.X.Cstar
        (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z k.val (hg z hzΓ) pp h3 hC heps hepsL k.isLt.le k le_rfl a
    rcases bad_cases hh hhi hcv0 hcv1 hp hz0 (Δ z) hδ0 hΔz hδ hbad with h1 | h1
    · exact Or.inl ⟨hzΓ, h1⟩
    · exact Or.inr ⟨hzΓ, h1⟩
  -- the second case: Markov
  have hm2 : ν S2 ≤ ENNReal.ofReal (c * (mmseDecrement prior h (s + 3 * h) / h) / T) :=
    segment_markov prior hΓ hxEm hΔm (s + 3 * h) h c hh hc0 hdom' hT0
  -- the first case: domination at θ = 1 and the covariance tail
  have hx1m : Measurable (fun z => xE z + Δ z) := hxEm.add hΔm
  have hdom1 : ((Channel.outputLaw prior s).restrict Γ).map (fun z => xE z + Δ z) ≤
      ENNReal.ofReal c • Q := by
    have := hdom' 1 ⟨zero_le_one, le_rfl⟩
    simpa using this
  set B : Set (EuclideanSpace ℝ (Fin S.data.d)) := {x | L'' < Real.sqrt (frobeniusSq
    (channelCovMat prior (s + 3 * h) x))} with hB
  have hBm : MeasurableSet B :=
    measurableSet_lt measurable_const (RetainedComparison.approxAsm_measurable_covFrob prior (s + 3 * h)
      measurable_id)
  have hm1 : ν S1 ≤ ENNReal.ofReal c * Q B := by
    have e : S1 = (fun z => xE z + Δ z) ⁻¹' B ∩ Γ := by
      ext z; simp [hS1, hB, and_comm]
    have h1 : ν S1 = (ν.restrict Γ) ((fun z => xE z + Δ z) ⁻¹' B) := by
      rw [e, Measure.restrict_apply' hΓ]
    have h2 : ((ν.restrict Γ).map (fun z => xE z + Δ z)) B =
        (ν.restrict Γ) ((fun z => xE z + Δ z) ⁻¹' B) := Measure.map_apply hx1m hBm
    rw [h1, ← h2]
    refine (hdom1 B).trans ?_
    rw [Measure.smul_apply, smul_eq_mul]
  have hΔh := (mmse_increment prior (s + 3 * h) hh).1
  have hQB : Q.real B ≤ (1 + h * L'') / (h * L'' ^ 2) * mmseDecrement prior h (s + 3 * h) :=
    (mmse_increment prior (s + 3 * h) hh).2.2 L'' hL''0
  have hr1 : ν.real S1 ≤ c * Q.real B := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q B)) hm1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] at this
    exact this
  have hr2 : ν.real S2 ≤ c * (mmseDecrement prior h (s + 3 * h) / h) / T := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm2
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  calc ν.real {z | z ∈ Γ ∧ cv * S.tol h < Real.sqrt (frobeniusSq (Tests.testedSecondMomentMatrix prior s
        (Real.exp (3 * h)) z (RhoStar.coarsePotentialPoint ((S.J : ℝ) / 25) S.sched.common.two_le_J prior s h
          S.X.Cstar z (k, a))))}
      ≤ ν.real (S1 ∪ S2) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ν.real S1 + ν.real S2 := measureReal_union_le _ _
    _ ≤ c * ((1 + h * L'') / (h * L'' ^ 2) * mmseDecrement prior h (s + 3 * h)) +
        c * (mmseDecrement prior h (s + 3 * h) / h) / T := by
      refine add_le_add (hr1.trans (mul_le_mul_of_nonneg_left hQB hc0)) hr2
    _ = (c * ((1 + h * L'') / (h * L'' ^ 2)) + c * (4 * δ / r)) * mmseDecrement prior h (s + 3 * h) := by
      rw [hT]
      field_simp

end SqrtDiffusion.Complexity.V3Count
