import SqrtDiffusion.Predictor.EndpointChordInjectivity
import SqrtDiffusion.Posterior.RetainedTrajectory.AuxPerturbation

/-!
# Injectivity of the auxiliary map from pair secants (Track A2)

`injOn_posteriorPicard_of_endpoint_certificates` (`Predictor/EndpointChordInjectivity.lean`) proves
injectivity of the candidate map `z ↦ Z^{[k]}_{s+τ}(z)` from certificates supplied only for a
hypothetically colliding pair of starting points.  The auxiliary points of the retained construction
(`app:scaled-coefficients-injectivity`) have the form

`z ↦ Z^E(u₊)(z) + a Φ(f^{[k]}(z))`,

with `a = σ ω_{u₊}` (or `θ σ ω_{u₊}` on the θ-segment) and `Φ` a **real-linear functional of the
centered nodal data** `f^{[k]}(z) = m_{u_p}(Z_{u_p}^{[k]}(z)) − e^{u_p−s} m_s(z)` with
`‖Φ f‖ ≤ c_Φ ‖f‖_nodes` (the scaled Chebyshev coefficient `𝒱_{ι,r}^{(ρ_J)}` has
`c_Φ = 8 C_* e^{c_ρ} J`, using `ρ_J^r ≤ e^{c_ρ}`).  For a collision
`Z^E(z) + aΦ f(z) = Z^E(z') + aΦ f(z')`, monotonicity of the posterior mean gives
`|z − z'| ≤ |Z^E(z) − Z^E(z')| = |a| |Φ(f(z') − f(z))|`, and the pair secants bound
`‖f(z') − f(z)‖_nodes ≤ C (Q + e^h) |z − z'|` (`Q = twoStartFactor`); if
`|a| c_Φ C (Q + e^h) < 1` the starting points coincide.  Only rows `j ≤ k` are used.

* `retainedCmpGenericAuxMap`, `retainedCmp_eq_of_auxMap_eq_of_pair_secants`,
  `retainedCmp_injOn_auxMap_of_collision_pair_secants`: the generic argument on a `NodalOperator`.
* `retainedCmp_injOn_auxMap_of_endpoint_certificates`: the same from own-start Hellinger budgets and
  endpoint covariance bounds (the Hellinger budget of the starting laws is derived from the collision).
* Retained instances at `ρ_J` with the log-free constants (`retainedCmp_injOn_retainedAuxMap_…`).
-/

noncomputable section

open MeasureTheory Set

namespace SqrtDiffusion.RetainedComparison

open SqrtDiffusion.Predictor SqrtDiffusion.Posterior

section Generic

variable {P d : Type*} [Fintype P] [Fintype d]
variable {s h Λ : ℝ} (N : NodalOperator P (EuclideanSpace ℝ d) s h Λ)
variable (prior : Measure (EuclideanSpace ℝ d)) [IsProbabilityMeasure prior]

/-- The centered nodal data of the exact-score iterate `k` started at `z`:
`f(u_p) = m_{u_p}(Z^{[k]}_{u_p}(z)) − e^{u_p−s} m_s(z)`. -/
def retainedCmpGenericNodalField (k : ℕ) (z : EuclideanSpace ℝ d) : P → EuclideanSpace ℝ d :=
  fun p => directCenteredField (Channel.posteriorMean prior) s (Channel.posteriorMean prior s z)
    (N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k) (N.node p)

/-- The generic auxiliary map `z ↦ Z^E(s+τ)(z) + a Φ(f^{[k]}(z))`, `Φ` a real-linear functional of
the centered nodal data. -/
def retainedCmpGenericAuxMap (Φ : (P → EuclideanSpace ℝ d) →ₗ[ℝ] EuclideanSpace ℝ d) (τ a : ℝ)
    (k : ℕ) (z : EuclideanSpace ℝ d) : EuclideanSpace ℝ d :=
  eulerMap prior s τ z + a • Φ (retainedCmpGenericNodalField N prior k z)

variable {N}

/-- **A2, collision form.**  Two starting points with the same auxiliary image coincide, provided the
mean secants (start and paired nodes of the rows `j < K`, `k < K`) hold for this pair, and
`|a| c_Φ C (Q + e^h) < 1`, `Q = twoStartFactor Λ h C`. -/
theorem retainedCmp_eq_of_auxMap_eq_of_pair_secants
    (Φ : (P → EuclideanSpace ℝ d) →ₗ[ℝ] EuclideanSpace ℝ d) {cΦ : ℝ} (hcΦ : 0 ≤ cΦ)
    (hΦ : ∀ v, ‖Φ v‖ ≤ cΦ * ‖v‖) (hprior : MemLp id 2 prior) (x y : EuclideanSpace ℝ d)
    {C τ a : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (K k : ℕ) (hk : k < K)
    (hstart : ‖Channel.posteriorMean prior s y - Channel.posteriorMean prior s x‖ ≤ C * ‖y - x‖)
    (hnode : ∀ j < K, ∀ p,
      ‖Channel.posteriorMean prior (N.node p)
          (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p)) -
        Channel.posteriorMean prior (N.node p)
          (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p))‖ ≤
      C * ‖N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p) -
        N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p)‖)
    (hκ : Λ * h * C < 1)
    (hq : |a| * cΦ * (C * (twoStartFactor Λ h C + Real.exp h)) < 1)
    (hcollision : retainedCmpGenericAuxMap N prior Φ τ a k x =
      retainedCmpGenericAuxMap N prior Φ τ a k y) : x = y := by
  set Q := twoStartFactor Λ h C with hQ
  have hQ0 : 0 ≤ Q := twoStartFactor_nonneg N.lam_nonneg hh hC hκ
  have hrow := N.norm_picard_pair_sub_le_finite (Channel.posteriorMean prior) x y hh hC k hstart
    (fun j hj p => hnode j (lt_trans hj hk) p) hκ k le_rfl
  have hdata : ∀ p, ‖retainedCmpGenericNodalField N prior k y p -
      retainedCmpGenericNodalField N prior k x p‖ ≤ C * (Q + Real.exp h) * ‖y - x‖ := fun p =>
    N.norm_centered_pair_sub_le (Channel.posteriorMean prior) x y hC k hstart (hnode k hk)
      (fun p => hrow (N.node p) (N.node_mem p)) p
  have hB0 : 0 ≤ C * (Q + Real.exp h) * ‖y - x‖ := by positivity
  have hpi : ‖retainedCmpGenericNodalField N prior k y - retainedCmpGenericNodalField N prior k x‖ ≤
      C * (Q + Real.exp h) * ‖y - x‖ :=
    (pi_norm_le_iff_of_nonneg hB0).mpr hdata
  have hΦd : ‖Φ (retainedCmpGenericNodalField N prior k y) -
      Φ (retainedCmpGenericNodalField N prior k x)‖ ≤ cΦ * (C * (Q + Real.exp h) * ‖y - x‖) := by
    rw [← map_sub]
    exact (hΦ _).trans (mul_le_mul_of_nonneg_left hpi hcΦ)
  have hcol : eulerMap prior s τ y - eulerMap prior s τ x =
      a • Φ (retainedCmpGenericNodalField N prior k x) -
        a • Φ (retainedCmpGenericNodalField N prior k y) := by
    have h0 : eulerMap prior s τ x + a • Φ (retainedCmpGenericNodalField N prior k x) =
        eulerMap prior s τ y + a • Φ (retainedCmpGenericNodalField N prior k y) := hcollision
    have h1 : eulerMap prior s τ y - eulerMap prior s τ x =
        ((eulerMap prior s τ y + a • Φ (retainedCmpGenericNodalField N prior k y)) -
          (eulerMap prior s τ x + a • Φ (retainedCmpGenericNodalField N prior k x))) +
        (a • Φ (retainedCmpGenericNodalField N prior k x) -
          a • Φ (retainedCmpGenericNodalField N prior k y)) := by abel
    rw [h1, sub_eq_zero.mpr h0.symm, zero_add]
  have hnorm : ‖eulerMap prior s τ y - eulerMap prior s τ x‖ ≤
      |a| * (cΦ * (C * (Q + Real.exp h) * ‖y - x‖)) := by
    rw [hcol, ← smul_sub, norm_smul, Real.norm_eq_abs, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hΦd (abs_nonneg _)
  have hexp := norm_sub_le_norm_eulerMap_sub prior hprior s τ hτ y x
  have hfinal : ‖y - x‖ ≤ (|a| * cΦ * (C * (Q + Real.exp h))) * ‖y - x‖ := by
    calc ‖y - x‖ ≤ _ := hexp
      _ ≤ _ := hnorm
      _ = _ := by ring
  have hz : ‖y - x‖ = 0 := by
    have hn := norm_nonneg (y - x)
    nlinarith
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

/-- **A2, injectivity from collision pair secants** (analogue of
`injOn_posteriorPicard_of_collision_pair_secants` for the auxiliary map): the secant hypotheses are
required only for pairs of starting points of `S` with the same auxiliary image. -/
theorem retainedCmp_injOn_auxMap_of_collision_pair_secants
    (Φ : (P → EuclideanSpace ℝ d) →ₗ[ℝ] EuclideanSpace ℝ d) {cΦ : ℝ} (hcΦ : 0 ≤ cΦ)
    (hΦ : ∀ v, ‖Φ v‖ ≤ cΦ * ‖v‖) (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ d)}
    {C τ a : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (K k : ℕ) (hk : k < K)
    (hκ : Λ * h * C < 1)
    (hq : |a| * cΦ * (C * (twoStartFactor Λ h C + Real.exp h)) < 1)
    (hsecants : ∀ x ∈ S, ∀ y ∈ S,
      retainedCmpGenericAuxMap N prior Φ τ a k x = retainedCmpGenericAuxMap N prior Φ τ a k y →
      (‖Channel.posteriorMean prior s y - Channel.posteriorMean prior s x‖ ≤ C * ‖y - x‖) ∧
      (∀ j < K, ∀ p,
        ‖Channel.posteriorMean prior (N.node p)
            (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j
              (N.node p)) -
          Channel.posteriorMean prior (N.node p)
            (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j
              (N.node p))‖ ≤
        C * ‖N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j
              (N.node p) -
          N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j
            (N.node p)‖)) :
    Set.InjOn (retainedCmpGenericAuxMap N prior Φ τ a k) S := by
  intro x hx y hy hcollision
  obtain ⟨hstart, hnode⟩ := hsecants x hx y hy hcollision
  exact retainedCmp_eq_of_auxMap_eq_of_pair_secants prior Φ hcΦ hΦ hprior x y hh hC hτ K k hk
    hstart hnode hκ hq hcollision

/-- **A2, endpoint-certificate form** (analogue of `injOn_posteriorPicard_of_endpoint_certificates`
for the auxiliary map).  The hypotheses are the covariance bounds `|C|_F ≤ L` at the starting point and
at the nodes of rows `j < K`, the own-start Hellinger budgets `η` of the posteriors at those nodes, and
the size bound `‖aΦ f^{[k]}(z)‖ ≤ B_τ` of the aux perturbation (`a = σ ω_{u₊}` or `θ σ ω_{u₊}`).  The
Hellinger budget of the two starting laws is derived from a collision. -/
theorem retainedCmp_injOn_auxMap_of_endpoint_certificates
    (Φ : (P → EuclideanSpace ℝ d) →ₗ[ℝ] EuclideanSpace ℝ d) {cΦ : ℝ} (hcΦ : 0 ≤ cΦ)
    (hΦ : ∀ v, ‖Φ v‖ ≤ cΦ * ‖v‖) (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ d)}
    (K k : ℕ) (hk : k < K) {L η Bτ τ a : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hτ : 0 < τ)
    (hstartCov : ∀ z ∈ S,
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior s z)) ≤ L)
    (hnodeCov : ∀ z ∈ S, ∀ j < K, ∀ p,
      Real.sqrt (Posterior.frobeniusSq (Posterior.channelCovarianceMatrix prior (N.node p)
        (N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j
          (N.node p)))) ≤ L)
    (hownStart : ∀ z ∈ S, ∀ j < K, ∀ p,
      squaredHellinger (Channel.posterior prior s z)
        (Channel.posterior prior (N.node p)
          (N.picard z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) j
            (N.node p))) ≤ η)
    (hperturb : ∀ z ∈ S, ‖a • Φ (retainedCmpGenericNodalField N prior k z)‖ ≤ Bτ)
    (hguard : 2 * Real.sqrt η + Real.sqrt (Bτ ^ 2 / (Real.exp τ - 1)) ≤ 1 / 4)
    (hκ : Λ * h * (2 * L) < 1)
    (hq : |a| * cΦ * ((2 * L) * (twoStartFactor Λ h (2 * L) + Real.exp h)) < 1) :
    Set.InjOn (retainedCmpGenericAuxMap N prior Φ τ a k) S := by
  apply retainedCmp_injOn_auxMap_of_collision_pair_secants prior Φ hcΦ hΦ hprior hh
    (mul_nonneg (by norm_num) hL) hτ.le K k hk hκ hq
  intro x hx y hy hcollision
  have hcol : eulerMap prior s τ x + a • Φ (retainedCmpGenericNodalField N prior k x) =
      eulerMap prior s τ y + a • Φ (retainedCmpGenericNodalField N prior k y) := hcollision
  have hstart := posterior_squaredHellinger_le_of_euler_collision prior s τ hτ x y
    (a • Φ (retainedCmpGenericNodalField N prior k x))
    (a • Φ (retainedCmpGenericNodalField N prior k y)) Bτ (hperturb x hx) (hperturb y hy) hcol
  have hstartSmall := squaredHellinger_start_le_one_sixteenth_of_guard
    (Channel.posterior prior s x) (Channel.posterior prior s y) hstart hguard
  have hnodeSmall := posterior_picard_pair_squaredHellinger_le_one_sixteenth
    N prior x y K hstart (hownStart x hx) (hownStart y hy) hguard
  constructor
  · exact posterior_mean_secant_le_two prior hprior s x y hL
      (hstartCov x hx) (hstartCov y hy) hstartSmall
  · intro j hj p
    exact posterior_mean_secant_le_two prior hprior (N.node p)
      (N.picard x (Channel.posteriorMean prior s x) (Channel.posteriorMean prior) j (N.node p))
      (N.picard y (Channel.posteriorMean prior s y) (Channel.posteriorMean prior) j (N.node p))
      hL (hnodeCov x hx j hj p) (hnodeCov y hy j hj p) (hnodeSmall j hj p)

end Generic

/-! ### The retained instance at `ρ_J` -/

section Retained

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {hN : 0 < N} {s h : ℝ} {x : Fin (M + 1) → ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- The retained auxiliary map is the generic auxiliary map of the log-free retained nodal operator
with the linear functional `Φ = 𝒱_{ι,r}^{(ρ)}`. -/
theorem retainedCmpGenericAuxMap_eq_retainedCmpAuxMap (τ a Cstar ρ : ℝ) (k : ℕ) (i : Fin M)
    (r : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    retainedCmpGenericAuxMap (retainedCmpNodalOperator (hN := hN) hm) prior
        (retainedCmpScaledForm hN s x Cstar ρ i r) τ a k z =
      retainedCmpAuxMap prior hN s x τ a Cstar ρ k i r z := by
  unfold retainedCmpGenericAuxMap retainedCmpAuxMap retainedCmpAuxCoefficient
  rw [retainedCmpScaledForm_apply]
  rfl

/-- **A2 for the retained auxiliary points at `ρ_J`, collision form** (explicit constants).
`c_Φ = 8 C_* e^{c_ρ} J` (`ρ_J^r ≤ e^{c_ρ}`, log-free), `Λ = Λ_lf = 4 Λ_N e^h`.  The secant hypotheses
are required only for a pair of starting points of `S` with the same auxiliary point
`Z^E(u₊) + a β_g`. -/
theorem retainedCmp_injOn_retainedAuxMap_rhoJ_of_collision_pair_secants
    (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ ι)} {Cstar cρ C τ a : ℝ}
    (hCs : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hh : 0 ≤ h) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (K k : ℕ) (hk : k < K)
    (i : Fin M) (r : Fin (N + 1))
    (hκ : retainedOperatorConstantLogFree N h * h * C < 1)
    (hq : |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) *
      (C * (twoStartFactor (retainedOperatorConstantLogFree N h) h C + Real.exp h)) < 1)
    (hsecants : ∀ y ∈ S, ∀ z ∈ S,
      retainedCmpAuxMap prior hN s x τ a Cstar (rhoJ cρ (N + 1)) k i r y =
        retainedCmpAuxMap prior hN s x τ a Cstar (rhoJ cρ (N + 1)) k i r z →
      (‖Channel.posteriorMean prior s z - Channel.posteriorMean prior s y‖ ≤ C * ‖z - y‖) ∧
      (∀ j < K, ∀ p : Fin M × Fin (N + 1),
        ‖Channel.posteriorMean prior (retainedNode hN x p.1 p.2)
            (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z) -
          Channel.posteriorMean prior (retainedNode hN x p.1 p.2)
            (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) y)‖ ≤
        C * ‖retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z -
          retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) y‖)) :
    Set.InjOn (retainedCmpAuxMap prior hN s x τ a Cstar (rhoJ cρ (N + 1)) k i r) S := by
  have hfun : retainedCmpGenericAuxMap (retainedCmpNodalOperator (hN := hN) hm) prior
      (retainedCmpScaledForm hN s x Cstar (rhoJ cρ (N + 1)) i r) τ a k =
      retainedCmpAuxMap prior hN s x τ a Cstar (rhoJ cρ (N + 1)) k i r :=
    funext fun z => retainedCmpGenericAuxMap_eq_retainedCmpAuxMap prior hm τ a Cstar _ k i r z
  rw [← hfun]
  refine retainedCmp_injOn_auxMap_of_collision_pair_secants
    (N := retainedCmpNodalOperator (hN := hN) hm)
    prior (retainedCmpScaledForm hN s x Cstar (rhoJ cρ (N + 1)) i r)
    (by positivity) (norm_retainedCmpScaledForm_rhoJ_le hm Cstar cρ i r hCs hc)
    hprior hh hC hτ K k hk hκ hq ?_
  intro y hy z hz hyz
  rw [hfun] at hyz
  exact hsecants y hy z hz hyz

/-- **A2 for the retained auxiliary points at `ρ_J`, endpoint-certificate form.**  The aux
perturbation size is controlled by a bound `B` on the nodal field `ζ^{[k]}(z)` at the nodes of all
subintervals `ι' ≤ ι`: `‖aβ_g‖ ≤ |a| · 8 C_* e^{c_ρ} J B =: B_τ`. -/
theorem retainedCmp_injOn_retainedAuxMap_rhoJ_of_endpoint_certificates
    (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ ι)} {Cstar cρ L η B τ a : ℝ}
    (hCs : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hh : 0 ≤ h) (hL : 0 ≤ L) (hτ : 0 < τ) (K k : ℕ) (hk : k < K)
    (i : Fin M) (r : Fin (N + 1))
    (hstartCov : ∀ z ∈ S,
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L)
    (hnodeCov : ∀ z ∈ S, ∀ j < K, ∀ p : Fin M × Fin (N + 1),
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (retainedNode hN x p.1 p.2)
        (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z))) ≤ L)
    (hownStart : ∀ z ∈ S, ∀ j < K, ∀ p : Fin M × Fin (N + 1),
      squaredHellinger (Channel.posterior prior s z)
        (Channel.posterior prior (retainedNode hN x p.1 p.2)
          (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z)) ≤ η)
    (hfield : ∀ z ∈ S, ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      ‖retainedCmpField prior hN s x k (retainedNode hN x k' j) z‖ ≤ B)
    (hguard : 2 * Real.sqrt η +
      Real.sqrt ((|a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B)) ^ 2 /
        (Real.exp τ - 1)) ≤ 1 / 4)
    (hκ : retainedOperatorConstantLogFree N h * h * (2 * L) < 1)
    (hq : |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) *
      ((2 * L) * (twoStartFactor (retainedOperatorConstantLogFree N h) h (2 * L) +
        Real.exp h)) < 1) :
    Set.InjOn (retainedCmpAuxMap prior hN s x τ a Cstar (rhoJ cρ (N + 1)) k i r) S := by
  have hfun : retainedCmpGenericAuxMap (retainedCmpNodalOperator (hN := hN) hm) prior
      (retainedCmpScaledForm hN s x Cstar (rhoJ cρ (N + 1)) i r) τ a k =
      retainedCmpAuxMap prior hN s x τ a Cstar (rhoJ cρ (N + 1)) k i r :=
    funext fun z => retainedCmpGenericAuxMap_eq_retainedCmpAuxMap prior hm τ a Cstar _ k i r z
  rw [← hfun]
  refine retainedCmp_injOn_auxMap_of_endpoint_certificates
    (N := retainedCmpNodalOperator (hN := hN) hm)
    prior (retainedCmpScaledForm hN s x Cstar (rhoJ cρ (N + 1)) i r)
    (by positivity) (norm_retainedCmpScaledForm_rhoJ_le hm Cstar cρ i r hCs hc)
    hprior K k hk hh hL hτ hstartCov hnodeCov hownStart ?_ hguard hκ hq
  intro z hz
  have := norm_retainedCmpAuxPerturbation_rhoJ_le prior hN s x hm a Cstar cρ k i r z hCs hc
    (hfield z hz)
  rw [retainedCmpAuxPerturbation] at this
  convert this using 3
  rw [retainedCmpScaledForm_apply]
  rfl

/-- **θ-segment version** (segment of an equal-time test from `Z^E(u₊)` to the auxiliary point,
`a = θ σ ω_{u₊}`, `0 ≤ θ ≤ 1`, `|σ| ≤ 1`): the margin only needs `|ω_{u₊}|`, uniformly in `θ`. -/
theorem retainedCmp_injOn_retainedAuxSegment_rhoJ_of_collision_pair_secants
    (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ ι)} {Cstar cρ C τ σ ωp θ : ℝ}
    (hCs : 0 ≤ Cstar) (hc : 0 ≤ cρ) (hh : 0 ≤ h) (hC : 0 ≤ C) (hτ : 0 ≤ τ) (K k : ℕ) (hk : k < K)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hσ : |σ| ≤ 1) (i : Fin M) (r : Fin (N + 1))
    (hκ : retainedOperatorConstantLogFree N h * h * C < 1)
    (hq : |ωp| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) *
      (C * (twoStartFactor (retainedOperatorConstantLogFree N h) h C + Real.exp h)) < 1)
    (hsecants : ∀ y ∈ S, ∀ z ∈ S,
      retainedCmpAuxSegment prior hN s x τ σ ωp θ Cstar (rhoJ cρ (N + 1)) k i r y =
        retainedCmpAuxSegment prior hN s x τ σ ωp θ Cstar (rhoJ cρ (N + 1)) k i r z →
      (‖Channel.posteriorMean prior s z - Channel.posteriorMean prior s y‖ ≤ C * ‖z - y‖) ∧
      (∀ j < K, ∀ p : Fin M × Fin (N + 1),
        ‖Channel.posteriorMean prior (retainedNode hN x p.1 p.2)
            (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z) -
          Channel.posteriorMean prior (retainedNode hN x p.1 p.2)
            (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) y)‖ ≤
        C * ‖retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z -
          retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) y‖)) :
    Set.InjOn (retainedCmpAuxSegment prior hN s x τ σ ωp θ Cstar (rhoJ cρ (N + 1)) k i r) S := by
  have hcΦ : 0 ≤ 8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) := by positivity
  have hQ0 : 0 ≤ C * (twoStartFactor (retainedOperatorConstantLogFree N h) h C + Real.exp h) :=
    mul_nonneg hC (add_nonneg (twoStartFactor_nonneg (retainedOperatorConstantLogFree_nonneg N h) hh
      hC hκ) (Real.exp_pos _).le)
  have ha : |θ * (σ * ωp)| ≤ |ωp| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hθ.1]
    have h0 := abs_nonneg ωp
    have h1 : |σ| * |ωp| ≤ 1 * |ωp| := mul_le_mul_of_nonneg_right hσ h0
    calc θ * (|σ| * |ωp|) ≤ 1 * (1 * |ωp|) :=
          mul_le_mul hθ.2 h1 (mul_nonneg (abs_nonneg σ) h0) zero_le_one
      _ = |ωp| := by ring
  refine retainedCmp_injOn_retainedAuxMap_rhoJ_of_collision_pair_secants prior hm hprior hCs hc hh
    hC hτ K k hk i r hκ ?_ hsecants
  calc |θ * (σ * ωp)| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) *
        (C * (twoStartFactor (retainedOperatorConstantLogFree N h) h C + Real.exp h))
      ≤ |ωp| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ)) *
        (C * (twoStartFactor (retainedOperatorConstantLogFree N h) h C + Real.exp h)) := by
        gcongr
    _ < 1 := hq

/-- **Candidate values** (the retained iterate `Z^{[k]}_{s+τ}` as a function of the starting point):
the existing endpoint-certificate injectivity applied to the retained nodal operator with the
log-free constant `Λ_lf`.  The displacement bound is `‖Z^{[k]}_{s+τ}(z) − Z^E(s+τ)(z)‖ ≤ B_τ`. -/
theorem retainedCmp_injOn_retainedPicard_of_endpoint_certificates
    (hprior : MemLp id 2 prior) {S : Set (EuclideanSpace ℝ ι)} (K k : ℕ) (hk : k ≤ K)
    {L η Bτ τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hτh : τ ≤ h)
    (hstartCov : ∀ z ∈ S,
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior s z)) ≤ L)
    (hnodeCov : ∀ z ∈ S, ∀ j < K, ∀ p : Fin M × Fin (N + 1),
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior (retainedNode hN x p.1 p.2)
        (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z))) ≤ L)
    (hownStart : ∀ z ∈ S, ∀ j < K, ∀ p : Fin M × Fin (N + 1),
      squaredHellinger (Channel.posterior prior s z)
        (Channel.posterior prior (retainedNode hN x p.1 p.2)
          (retainedCmpPicard prior hN s x j (retainedNode hN x p.1 p.2) z)) ≤ η)
    (hdisplacement : ∀ z ∈ S, ‖retainedCmpPerturbation prior hN s x k (s + τ) z‖ ≤ Bτ)
    (hguard : 2 * Real.sqrt η + Real.sqrt (Bτ ^ 2 / (Real.exp τ - 1)) ≤ 1 / 4)
    (hκ : retainedOperatorConstantLogFree N h * h * (2 * L) < 1)
    (hq : retainedOperatorConstantLogFree N h * τ * (2 * L) *
      (twoStartFactor (retainedOperatorConstantLogFree N h) h (2 * L) + Real.exp h) < 1) :
    Set.InjOn (retainedCmpPicard prior hN s x k (s + τ)) S :=
  injOn_posteriorPicard_of_endpoint_certificates (retainedCmpNodalOperator (hN := hN) hm) prior
    hprior K k hk hL hτ hτh hstartCov hnodeCov hownStart hdisplacement hguard hκ hq

end Retained

end SqrtDiffusion.RetainedComparison
