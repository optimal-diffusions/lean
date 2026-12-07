import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLCertTransfer

/-!
# Level-generic instance of the v3 KL certificate transfer (exponent `1/32` preserved)

Context (coordinator message of the moment-constants review): the posterior at a later Euler-type point is a tilt of `ν_{s,z}` with
a Gaussian *damping* term, so the exponent `1/32` is plausibly *preserved* by forward propagation, at the cost of the **level**
(`(1/32, K₀)` at the start gives `(1/32, C_l K₀ + C_a)` at the later point), provided `|Δ|² ≲ η τ`.
**WARNING (independent review): this statement is FALSE in general** (the committed `Posterior/ForwardMomentsPreserving` proves a
different statement, with a smaller exponent `c₀/(v²(1+e)²)`, because exact exponent preservation fails: rigorous counterexample in
`docs/implementation/T5-forward-preserving.md`; for priors with a rare atom, the level needed grows like `τ|r|²`).  Here it is only an
UNPROVEN hypothesis `ForwardMomentsPreserving`, satisfiable on a restricted class (Dirac priors, bounded-support priors with small
`τ·radius`), and the theorems below that use it are conditionals whose hypothesis is NOT discharged for the sampler's general prior.

Under it the chain needs a generic **level** only.  Which literals are levels, which exponents:

* levels: `16 * d1` (the argument `D` of `PositiveTrajectoryTested`, `retainedTrajCCBudget`, `RhoGoodConsts.K`, `dirRes*`,
  `DirectComputedHull/{Guards,Package}`, `sideLevelD`).  In every consumer the level enters through the scale `p : CoarseTrajectoryScale J b d1 h L C_*`
  (`d1` is *only* the level divided by `16`, the bound `L ≤ b d1`, and the step bound `h² d1 ≤ 1/b⁵`);
* exponents: `1/32` (`PositiveTrajectoryTested`, `RhoGood`), `1/80` (`common_exp`), `1/2880` (nodes).  These stay.

Hence a level `K = c·𝔡₁` costs **no re-proof of the consumers**: apply them to the rescaled scale `d1' = μ d1` with `16 d1' = K`
(`CoarseTrajectoryScale.rescale_level`; the only new obligation is the step bound `h²·μ d1 ≤ 1/b⁵`, which has a large slack in the schedule).
Consequently:

* `dirKL_nominal_moments_preserving`: moment `(1/32, C_l K₀ + C_a)` and anchor accuracy at a computed nominal point;
* `dirKL_positiveTested_of_preserving`: `PositiveTrajectoryTested` (exponent `1/32`, level `16 d1`) for the exact posteriors at the
  computed auxiliary points from the starting moment alone.
-/

set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters

/-! ### Rescaling the level -/

/-- **A level `μ·𝔡₁` costs only the step bound.**  `CoarseTrajectoryScale` at `d1` and `1 ≤ μ`, with `h²·μd1 ≤ 1/b⁵`, gives the scale at
`μ d1`; the consumers then run at the level `16 μ d1`. -/
theorem CoarseTrajectoryScale.rescale_level {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    {μ : ℝ} (hμ : 1 ≤ μ) (hstep : h ^ 2 * (μ * d1) ≤ 1 / b ^ 5) :
    CoarseTrajectoryScale J b (μ * d1) h L Cstar :=
  { nodes := p.nodes, large := p.large
    intrinsic := by nlinarith [p.intrinsic]
    step_pos := p.step_pos, tolerance_pos := p.tolerance_pos, auxiliary_nonneg := p.auxiliary_nonneg
    product := p.product, step_square := hstep
    tolerance_upper := p.tolerance_upper.trans (by
      have := mul_nonneg (mul_nonneg (by linarith [p.large] : (0 : ℝ) ≤ b) (by linarith [p.intrinsic] : (0 : ℝ) ≤ d1))
        (sub_nonneg.2 hμ)
      nlinarith [this])
    tolerance_lower := p.tolerance_lower, budget := p.budget }

/-! ### The hypothesis: forward moments preserving the exponent -/

section Preserving

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`forwardMomentsPreserving`** (UNPROVEN, false in general, see the module header; taken as a hypothesis): from the starting moment
`(1/32, K₀)` at `ν_{s,z}`, at every later Euler-type point `x = z + (e^τ − 1)m_s(z) + Δ` with `0 ≤ τ ≤ τ_max` and
`|Δ|² ≤ η_Δ τ`, the moment `(1/32, C_l K₀ + C_a)` holds. -/
def ForwardMomentsPreserving (Cl Ca ηΔ τmax : ℝ) : Prop :=
  ∀ (s τ : ℝ) (z Δ : EuclideanSpace ℝ ι) (K0 : ℝ), 0 ≤ K0 → PosteriorExpMoment prior s z (1 / 32) K0 →
    0 ≤ τ → τ ≤ τmax → ‖Δ‖ ^ 2 ≤ ηΔ * τ →
    PosteriorExpMoment prior (s + τ) (channelEulerPoint prior s τ z Δ) (1 / 32) (Cl * K0 + Ca)

variable {prior}

/-- **Moment (exponent `1/32` preserved) and anchor accuracy at a computed nominal point** `x` at time `u ∈ [s, s+τ_max]`
with pair displacement `Δ_x`, `|Δ_x|² ≤ η_Δ (u − s)` and `|Δ_x| ≤ 1`.  The anchor accuracy `|m_u(x) − e^{u−s} m̂| ≤ C √(K₀ + |Δ_x|²) + 2E_c`
is the mean bound of `forwardPosteriorMoments` at `κ = 1/32` (it needs `u − s ≤ τ_*(1/32)`). -/
theorem dirKL_nominal_moments_preserving {Cl Ca ηΔ τmax : ℝ} (hpres : ForwardMomentsPreserving prior Cl Ca ηΔ τmax)
    (s u : ℝ) (z x cache : EuclideanSpace ℝ ι) {K0 Ec : ℝ} (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z (1 / 32) K0) (hu0 : s ≤ u) (huτ : u - s ≤ τmax)
    (huτ' : u - s ≤ forwardMomentsTauStar (1 / 32))
    (hΔ : ‖channelPosteriorPairDisplacement prior s u z x‖ ^ 2 ≤ ηΔ * (u - s))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec) :
    PosteriorExpMoment prior u x (1 / 32) (Cl * K0 + Ca) ∧
      ‖Channel.posteriorMean prior u x - Real.exp (u - s) • cache‖ ≤
        forwardMomentsConst (1 / 32) * Real.sqrt (K0 + ‖channelPosteriorPairDisplacement prior s u z x‖ ^ 2) +
          2 * Ec := by
  have hpt := dirKL_channelEulerPoint_pairDisplacement prior s u z x
  refine ⟨?_, ?_⟩
  · have := hpres s (u - s) z (channelPosteriorPairDisplacement prior s u z x) K0 hK0 hm (by linarith) huτ hΔ
    rw [hpt, show s + (u - s) = u by ring] at this
    exact this
  · have hmean := (forwardPosteriorMoments prior s (u - s) z (channelPosteriorPairDisplacement prior s u z x)
      (κ := 1 / 32) (K₀ := K0) (by norm_num) hK0 hm (by linarith) huτ').1
    rw [hpt, show s + (u - s) = u by ring] at hmean
    have hv2 : Real.exp (u - s) ≤ 2 := by
      have := exp_le_of_le_forwardMomentsTauStar (κ := 1 / 32) (τ := u - s) (by norm_num) huτ'
      have h2 : min ((1 / 32 : ℝ) / 2) 1 ≤ 1 := min_le_right _ _
      linarith
    have hsplit : Channel.posteriorMean prior u x - Real.exp (u - s) • cache =
        (Channel.posteriorMean prior u x - Real.exp (u - s) • Channel.posteriorMean prior s z) +
        Real.exp (u - s) • (Channel.posteriorMean prior s z - cache) := by
      module
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add hmean ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_sub_rev]
    have hE : 0 ≤ Ec := (norm_nonneg _).trans hcache
    nlinarith [norm_nonneg (cache - Channel.posteriorMean prior s z)]

/-- **Moment and anchor accuracy at a computed auxiliary point** (`u = s + 3h`), from the displacement bound
`(e^{3h}−1)E_c + r` of `dirCert_aux_displacement_le`. -/
theorem dirKL_aux_moment_preserving {Cl Ca ηΔ τmax : ℝ} (hpres : ForwardMomentsPreserving prior Cl Ca ηΔ τmax)
    (s h Cstar ρ : ℝ) {J : ℕ} (z cache : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (k : HullIndex J) (hh : 0 ≤ h) {K0 Ec r : ℝ} (hK0 : 0 ≤ K0)
    (hm : PosteriorExpMoment prior s z (1 / 32) K0) (h3 : 3 * h ≤ τmax)
    (h3' : 3 * h ≤ forwardMomentsTauStar (1 / 32))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hshift : ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r)
    (hδη : ((Real.exp (3 * h) - 1) * Ec + r) ^ 2 ≤ ηΔ * (3 * h)) :
    PosteriorExpMoment prior (s + 3 * h) (directComputedAuxPoint J h Cstar ρ z cache d k) (1 / 32)
      (Cl * K0 + Ca) ∧
    ‖Channel.posteriorMean prior (s + 3 * h) (directComputedAuxPoint J h Cstar ρ z cache d k) -
      Real.exp (3 * h) • cache‖ ≤
      forwardMomentsConst (1 / 32) * Real.sqrt (K0 + ((Real.exp (3 * h) - 1) * Ec + r) ^ 2) + 2 * Ec := by
  have hdisp := dirCert_aux_displacement_le prior s J h Cstar ρ z cache d k hh Ec r hcache hshift
  have hd0 := norm_nonneg (channelPosteriorPairDisplacement prior s (s + 3 * h) z
    (directComputedAuxPoint J h Cstar ρ z cache d k))
  have hsq : ‖channelPosteriorPairDisplacement prior s (s + 3 * h) z
      (directComputedAuxPoint J h Cstar ρ z cache d k)‖ ^ 2 ≤ ((Real.exp (3 * h) - 1) * Ec + r) ^ 2 :=
    pow_le_pow_left₀ hd0 hdisp 2
  have e : s + 3 * h - s = 3 * h := by ring
  have := dirKL_nominal_moments_preserving hpres s (s + 3 * h) z
    (directComputedAuxPoint J h Cstar ρ z cache d k) cache hK0 hm (by linarith) (by rw [e]; exact h3)
    (by rw [e]; exact h3') (by rw [e]; exact hsq.trans hδη) hcache
  rw [e] at this
  refine ⟨this.1, this.2.trans ?_⟩
  have hC := (forwardMomentsConst_pos (1 / 32)).le
  have := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : K0 + ‖channelPosteriorPairDisplacement prior s
    (s + 3 * h) z (directComputedAuxPoint J h Cstar ρ z cache d k)‖ ^ 2 ≤ K0 + ((Real.exp (3 * h) - 1) * Ec + r) ^ 2)) hC
  linarith

/-- **The transfer at the exponent `1/32` and level `16 𝔡₁`, from the starting moment alone.**  The hypotheses of
`dirKL_positiveTested_of_scale_tested` at `θ = 1/32` are discharged by `ForwardMomentsPreserving`: the starting moment
`(1/32, K₀)` with `K₀ ≤ 16 d1` and the level `C_l K₀ + C_a ≤ 16 d1` at the auxiliary points (take `d1` of the scale large enough,
`CoarseTrajectoryScale.rescale_level`).  The displacement must satisfy `((e^{3h}−1)E_c + r)² ≤ η_Δ·3h`. -/
theorem dirKL_positiveTested_of_preserving {J : ℕ} {b d1 h L Cstar : ℝ} (p : CoarseTrajectoryScale J b d1 h L Cstar)
    {Cl Ca ηΔ τmax : ℝ} (hpres : ForwardMomentsPreserving prior Cl Ca ηΔ τmax)
    (s ρ : ℝ) (z cache : EuclideanSpace ℝ ι) (d : Fin J → Fin J → EuclideanSpace ℝ ι)
    (κ Ec k0 r K0 : ℝ) (h3 : 3 * h ≤ Real.log 2) (hκ : κ ≤ 3 / 11)
    (hK0 : 0 ≤ K0) (hm : PosteriorExpMoment prior s z (1 / 32) K0) (hK0d : K0 ≤ 16 * d1)
    (hlevel : Cl * K0 + Ca ≤ 16 * d1) (h3τ : 3 * h ≤ τmax) (hτ : 3 * h ≤ forwardMomentsTauStar (1 / 32))
    (hstart : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ 3 * (κ * L))
    (hcache : ‖cache - Channel.posteriorMean prior s z‖ ≤ Ec)
    (hEulerA : Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))) ≤ 11 * (κ * L))
    (hAuxA : ∀ k : HullIndex J, Tests.approxMomTarget prior s (Real.exp (3 * h)) cache
      (directComputedAuxPoint J h Cstar ρ z cache d k) ≤ 11 * (κ * L))
    (hKL : (klDiv (Channel.posterior prior s z) (Channel.posterior prior (s + 3 * h)
      (Tests.cachedEulerPoint z cache (Real.exp (3 * h))))).toReal ≤ k0)
    (hshift : ∀ k : HullIndex J, ‖dirCertAuxShift J h Cstar ρ d k‖ ≤ r) (hr : 0 ≤ r)
    (hδη : ((Real.exp (3 * h) - 1) * Ec + r) ^ 2 ≤ ηΔ * (3 * h))
    (hδ : (Real.exp (3 * h) - 1) * Ec + r ≤ coarseTrajectoryDelta J b h L Cstar)
    (hrate : k0 + 6 * r * Real.sqrt (11 * (κ * L)) + 2 * r * Ec ≤ 4 / b) :
    PositiveTrajectoryTested prior s z (hullTestedTime s h)
      (directComputedAuxPoint J h Cstar ρ z cache d) (12 * L) (16 * d1)
      (coarseTrajectoryQ J b) (coarseTrajectoryDelta J b h L Cstar) := by
  have hh := p.step_pos.le
  refine dirKL_positiveTested_of_scale_tested prior p (1 / 32) s ρ le_rfl z cache d κ Ec k0 r h3 hκ hstart hcache
    hEulerA hAuxA hKL (hm.mono_budget hK0d) (fun k => ?_) hshift hr hδ hrate
  exact ((dirKL_aux_moment_preserving hpres s h Cstar ρ z cache d k hh hK0 hm h3τ hτ hcache (hshift k) hδη).1).mono_budget
    hlevel

end Preserving

end SqrtDiffusion.Algorithm.DirectApprox
