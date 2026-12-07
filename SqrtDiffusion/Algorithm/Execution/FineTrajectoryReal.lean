import SqrtDiffusion.Algorithm.Execution.FineTrajectoryInduction
import SqrtDiffusion.Predictor.ActualPicardFrobeniusLog
import SqrtDiffusion.Predictor.PicardInjectivity

/-! # Real-time consequences of the fine induction: the actual posterior along the canonical iterates

At real `t ∈ [s, s+h]` the complex bounds of `FineTrajectoryInduction` (at `u = (t : ℂ)`, which lies
in `E_ρ([s,s+h])`) restrict to the genuine canonical iterate `canonicalFinePicard` (by
`fineIterateComplex_real`), so the actual real posterior along the real iterate obeys

* displacement `‖Z^{[k]}_t - Z^E(t)‖ ≤ K (t-s)² d₁^{3/2}`,
* mean offset `‖m_t(Z^{[k]}_t) - e^{t-s} m_s(z)‖ ≤ 2A (t-s) d₁^{3/2}`,
* covariance `|C_t(Z^{[k]}_t)|_F ≤ D d₁`,
* the exponential moment bound at `ν_{t, Z^{[k]}_t}` with constants `(c/72, (18+c)C)`.

From these, the real Jacobian recurrence of the library (`hs_picardJacobian_sub_euler_le` with the
Lebesgue constant `lebesgueLog N = 6 + 2 log N`) gives
`|D_z Z^{[k]}_u - I|_F ≤ 7 Λ (u-s) D d₁` (`eq:single-panel-fine-density`, first line). -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution
open MeasureTheory Set
open Predictor Posterior
variable {ι : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

section RealBounds
variable {c C d1 h : ℝ} (hJ : 2 ≤ J) (s : ℝ) (z : EuclideanSpace ℝ ι)

/-- The real ellipse parameter `ρ = 26/25 = ρ_*` used for the real restriction. -/
theorem fineTrajectory_real_displacement (reg : FineRegime c C d1 h J)
    (hm : LocalMoments prior s z c C d1) (k : ℕ) {t : ℝ} (ht : t ∈ Icc s (s + h)) :
    ‖finePicardPerturbation prior hJ s h k t z‖ ≤
      fineDisplacementConstant c C J * (t - s) ^ 2 * (d1 * Real.sqrt d1) := by
  have hρ1 : (1.04 : ℝ) ≤ 26 / 25 := by norm_num
  have hρ2 : (26 / 25 : ℝ) ≤ 21 / 20 := by norm_num
  have hu : (t : ℂ) ∈ panelEllipse s (s + h) (26 / 25) :=
    ofReal_mem_panelEllipse (by linarith [reg.h_pos]) (by norm_num) ht
  have hb := (fineTrajectory_ellipse_bounds prior hJ s z reg hm hρ1 hρ2 k hu).1
  have hdiff : fineIterateComplex prior hJ s h z k (t : ℂ) -
      complexEulerCurve s (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z)) (t : ℂ) =
      realEuclideanComplexification (finePicardPerturbation prior hJ s h k t z) := by
    have hE' : complexEulerCurve s (realEuclideanComplexification z)
        (realEuclideanComplexification (Channel.posteriorMean prior s z)) (t : ℂ) =
        realEuclideanComplexification (directEulerCurve s z (Channel.posteriorMean prior s z) t) :=
      complexEulerCurve_ofReal (realEmbedding (ι := ι)) s z (Channel.posteriorMean prior s z) t
    rw [fineIterateComplex_real prior hJ s h z reg.h_pos k t, hE', ← map_sub]
    rfl
  rw [hdiff, LinearIsometry.norm_map] at hb
  have hn : ‖(t : ℂ) - (s : ℂ)‖ = t - s := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
  rw [hn] at hb
  exact hb

/-- **Real bounds along the canonical iterates**: displacement, mean offset, covariance and
exponential moment at `ν_{t, Z^{[k]}_t}`. -/
theorem fineTrajectory_real_bounds (reg : FineRegime c C d1 h J)
    (hm : LocalMoments prior s z c C d1) (k : ℕ) {t : ℝ} (ht : t ∈ Icc s (s + h)) :
    ‖finePicardPerturbation prior hJ s h k t z‖ ≤
      fineDisplacementConstant c C J * (t - s) ^ 2 * (d1 * Real.sqrt d1) ∧
    ‖channelMeanOffset prior s t (canonicalFinePicard prior hJ s h k t) z‖ ≤
      2 * fineLocalMeanTimeConstant c C * (t - s) * (d1 * Real.sqrt d1) ∧
    Real.sqrt (frobeniusSq (channelCovarianceMatrix prior t
      (canonicalFinePicard prior hJ s h k t z))) ≤ fineLocalCovConstant c C * d1 ∧
    LocalMoments prior t (canonicalFinePicard prior hJ s h k t z) (c / 72) ((18 + c) * C) d1 := by
  have hdisp := fineTrajectory_real_displacement prior hJ s z reg hm k ht
  have hd0 : 0 < d1 := by linarith [reg.d1_one]
  have hτ0 : 0 ≤ t - s := by linarith [ht.1]
  have hτh : t - s ≤ h := by linarith [ht.2]
  have hτ : |t - s| ≤ fineLocalRadius c C / d1 := by
    rw [abs_of_nonneg hτ0, le_div_iff₀ hd0]
    nlinarith [reg.margin, reg.h_pos]
  have hΔ : ‖finePicardPerturbation prior hJ s h k t z‖ ≤ fineLocalRadius c C / Real.sqrt d1 :=
    fine_radius_of_disp reg hτ0 (by linarith [reg.h_pos]) hdisp
  have hpt : channelEulerPoint prior s (t - s) z (finePicardPerturbation prior hJ s h k t z) =
      canonicalFinePicard prior hJ s h k t z := by
    unfold channelEulerPoint finePicardPerturbation eulerMap
    abel
  obtain ⟨h1, h2⟩ := fineLocal_real_bounds prior s (t - s) z
    (finePicardPerturbation prior hJ s h k t z) reg.c_pos reg.C_one reg.d1_one hm hτ hΔ
  have hmo := fineLocal_real_time_moment prior s (t - s) z
    (finePicardPerturbation prior hJ s h k t z) reg.c_pos reg.C_one reg.d1_one hm hτ hΔ
  rw [show s + (t - s) = t by ring, hpt] at h1 h2 hmo
  refine ⟨hdisp, ?_, h2, hmo⟩
  have hm' := fine_mean_of_disp reg hτ0 (by linarith [reg.h_pos]) hdisp
  rw [abs_of_nonneg hτ0] at h1
  exact (h1.trans hm' : _)

end RealBounds

section Jacobian
variable [DecidableEq ι] {c C d1 h : ℝ} {N : ℕ} (hJ : 2 ≤ N + 1) (s : ℝ) (z : EuclideanSpace ℝ ι)

/-- **Real Jacobian bound** (`eq:single-panel-fine-density`, first line, with explicit constants).
Under the real covariance bound along the iterates (supplied by `fineTrajectory_real_bounds`) and
`Λ h D d₁ ≤ 1/4`, `h ≤ 1/2`, `Λ = lebesgueLog N = 6 + 2 log N`:
`|D_z Z^{[k]}_u - D_z Z^E(u)|_F ≤ 5 Λ (u-s) D d₁` and `|D_z Z^{[k]}_u - I|_F ≤ 7 Λ (u-s) D d₁`
for every `u ∈ [s, s+h]`.  (In the manuscript `Λ ≍ log(J+1)`.) -/
theorem fineTrajectory_jacobian (hp : MemLp id 2 prior) (hN : 0 < N)
    (reg : FineRegime c C d1 h (N + 1)) (hm : LocalMoments prior s z c C d1)
    (hh2 : h ≤ 1 / 2)
    (hκ : lebesgueLog N * h * (fineLocalCovConstant c C * d1) ≤ 1 / 4)
    (k : ℕ) {u : ℝ} (hu : u ∈ Icc s (s + h)) :
    Real.sqrt (clmFrobeniusSq (canonicalFineJacobian prior hJ s h k u z -
      eulerJacobian prior s (u - s) z)) ≤
      5 * lebesgueLog N * (u - s) * (fineLocalCovConstant c C * d1) ∧
    Real.sqrt (clmFrobeniusSq (canonicalFineJacobian prior hJ s h k u z -
      ContinuousLinearMap.id ℝ _)) ≤
      7 * lebesgueLog N * (u - s) * (fineLocalCovConstant c C * d1) := by
  set Lc := fineLocalCovConstant c C * d1 with hLc
  have hD := fineLocalCovConstant_nonneg reg.c_pos reg.C_one
  have hLc0 : 0 ≤ Lc := mul_nonneg hD (by linarith [reg.d1_one])
  have hΛ1 := one_le_lebesgueLog N
  have hΛ0 := lebesgueLog_nonneg N
  -- covariance certificates along the real iterates
  have hcov : ∀ (t : ℝ), t ∈ Icc s (s + h) → ∀ r : ℕ,
      Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior t
        (canonicalFinePicard prior hJ s h r t z))) ≤ Lc := by
    intro t ht r
    have := (fineTrajectory_real_bounds prior hJ s z reg hm r ht).2.2.1
    rw [clmFrobeniusSq_posteriorCovariance]
    exact this
  have hcovop : ∀ (t : ℝ), t ∈ Icc s (s + h) → ∀ r : ℕ,
      ‖Channel.posteriorCovariance prior t (canonicalFinePicard prior hJ s h r t z)‖ ≤ Lc :=
    fun t ht r => (norm_le_sqrt_clmFrobeniusSq _).trans (hcov t ht r)
  have hs0 : s ∈ Icc s (s + h) := ⟨le_rfl, by linarith [reg.h_pos]⟩
  have hstart : canonicalFinePicard prior hJ s h 0 s z = z := by
    simp [canonicalFinePicard_zero, eulerMap]
  have hCsF : Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z)) ≤ Lc := by
    have := hcov s hs0 0
    rwa [hstart] at this
  have hCsop : ‖Channel.posteriorCovariance prior s z‖ ≤ Lc := by
    have := hcovop s hs0 0
    rwa [hstart] at this
  have hκ' : lebesgueLog N * h * Lc < 1 := by linarith
  have hb := (finePicardPerturbation_hasFDerivAt_frobenius_bound hJ prior hp s h z k
    reg.h_pos hΛ0 hΛ0 hLc0 hLc0
    (directFine_operator_bound_log hN s reg.h_pos)
    (directFine_frobenius_bound_log hN s reg.h_pos) hCsop hCsF
    (fun r _ p => hcovop _ (directFineNode_mem hJ s reg.h_pos p) r)
    (fun r _ p => hcov _ (directFineNode_mem hJ s reg.h_pos p) r) hκ' k le_rfl u hu).2
  have hτ0 : 0 ≤ u - s := by linarith [hu.1]
  have hτh : u - s ≤ h := by linarith [hu.2]
  have hhLc : h * Lc ≤ 1 / 4 := by
    have : h * Lc ≤ lebesgueLog N * h * Lc := by
      have h0 : 0 ≤ h * Lc := mul_nonneg reg.h_pos.le hLc0
      nlinarith
    linarith
  have hDfac := picard_operator_constant_le_simple reg.h_pos.le hh2 hΛ0 hLc0 hκ
  have hexp := exp_le_one_add_two_mul reg.h_pos.le hh2
  have hfac : 1 + ((Real.exp h - 1) * Lc + lebesgueLog N * h * Lc * (1 + Real.exp h)) /
      (1 - lebesgueLog N * h * Lc) + Real.exp h ≤ 5 := by
    have : 0 ≤ lebesgueLog N * h * Lc := mul_nonneg (mul_nonneg hΛ0 reg.h_pos.le) hLc0
    nlinarith
  have hE : canonicalFineJacobian prior hJ s h k u z - eulerJacobian prior s (u - s) z =
      picardJacobian (directFineNode hJ s h) (directFineCoeff hJ s h) s z
        (Channel.posteriorMean prior) (Channel.posteriorCovariance prior) k u -
        (1 + (Real.exp (u - s) - 1) • Channel.posteriorCovariance prior s z) := rfl
  have h1 : Real.sqrt (clmFrobeniusSq (canonicalFineJacobian prior hJ s h k u z -
      eulerJacobian prior s (u - s) z)) ≤
      5 * lebesgueLog N * (u - s) * Lc := by
    rw [hE]
    refine hb.trans ?_
    have hP : 0 ≤ lebesgueLog N * (u - s) * Lc := by positivity
    calc lebesgueLog N * (u - s) * Lc * _ ≤ lebesgueLog N * (u - s) * Lc * 5 :=
          mul_le_mul_of_nonneg_left hfac hP
      _ = 5 * lebesgueLog N * (u - s) * Lc := by ring
  refine ⟨h1, ?_⟩
  have e2 : ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι) - eulerJacobian prior s (u - s) z =
      (1 - Real.exp (u - s)) • Channel.posteriorCovariance prior s z := by
    unfold eulerJacobian
    module
  have e3 : canonicalFineJacobian prior hJ s h k u z - ContinuousLinearMap.id ℝ _ =
      (canonicalFineJacobian prior hJ s h k u z - eulerJacobian prior s (u - s) z) -
        (ContinuousLinearMap.id ℝ _ - eulerJacobian prior s (u - s) z) := by abel
  rw [e3]
  refine (sqrt_clmFrobeniusSq_sub_le _ _).trans ?_
  rw [e2, sqrt_clmFrobeniusSq_smul]
  have hexp' : Real.exp (u - s) ≤ 1 + 2 * (u - s) := exp_le_one_add_two_mul hτ0 (by linarith)
  have hexp1 : 1 ≤ Real.exp (u - s) := Real.one_le_exp hτ0
  rw [abs_of_nonpos (by linarith)]
  have h4 : (-(1 - Real.exp (u - s))) * Real.sqrt (clmFrobeniusSq
      (Channel.posteriorCovariance prior s z)) ≤ 2 * (u - s) * Lc := by
    have : -(1 - Real.exp (u - s)) ≤ 2 * (u - s) := by linarith
    calc _ ≤ (2 * (u - s)) * Real.sqrt (clmFrobeniusSq (Channel.posteriorCovariance prior s z)) :=
          mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
      _ ≤ 2 * (u - s) * Lc := mul_le_mul_of_nonneg_left hCsF (by positivity)
  have hP : 0 ≤ (u - s) * Lc := by positivity
  nlinarith

end Jacobian

end SqrtDiffusion.Algorithm.Execution
