import SqrtDiffusion.Posterior.RetainedTrajectory.AuxPerturbation
import SqrtDiffusion.Algorithm.RetainedComparison.SignedTrace

/-!
# The trace identity at the real nodes of the retained iterates (Track B3)

`lem:scaled-coefficient-bounds` (`eq:trace-identity`, `eq:trace-bound`): for the exact-score iterate
`Z^{[k]}` and real `u > s`,
`r_s · ζ_u − tr D_zζ_u = v/(v−1) 𝖩(ν_{s,z}, ν_{u,Z_u^{[k]}}) + (v+1)/(2v) |ζ_u|² − v/(v−1) Δ_u·ζ_u
  − (v−1)/(2v) (tr C_u + v² tr C_s) − tr[C_u (D_zZ_u^{[k]} − I)]`.

* `retainedCmpTraceData` is the right-hand side (all terms refer to the actual retained iterate and
  the same latent prior);
* `retainedCmpField_signedTrace` is the identity (via `Posterior.trace_identity`, no certificate
  hypothesis);
* because `𝒰` and `𝒱` have scalar weights independent of `z`, the signed trace combination of the next
  perturbation, of the scaled coefficient, and of the auxiliary displacement `a β_g` is the same linear
  form of the **real** signed trace data at the nodes
  (`retainedCmp_signedTrace_perturbation_succ`, `retainedCmp_signedTrace_auxCoefficient`,
  `retainedCmp_signedTrace_auxPerturbation`), taken before absolute values;
* explicit bounds: `|r_s·β_g − tr D_zβ_g| ≤ Σ_p |C_* J ρ^r w_{ι,r,p}| |T_p|` (sum over nodes) and,
  at `ρ_J`, `≤ 8 C_* e^{c_ρ} J · max_{ι' ≤ ι, j} |T_{ι',j}|`; the candidate values satisfy
  `|r_s·Δ − tr D_zΔ| ≤ 4 Λ_N e^h max |T| (u − s)`.
-/

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace BigOperators

namespace SqrtDiffusion.RetainedComparison

open SqrtDiffusion.Predictor SqrtDiffusion.Posterior

variable {ι : Type*} [Fintype ι] {N M : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hN : 0 < N) (s : ℝ) (x : Fin (M + 1) → ℝ)

/-- The right-hand side of the trace identity `eq:trace-identity` at real time `t` for the retained
iterate `Z^{[k]}` with exact scores. -/
def retainedCmpTraceData (k : ℕ) (t : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (t - s) / (Real.exp (t - s) - 1) *
      (jeffreysDiv (Channel.posterior prior s z)
        (Channel.posterior prior t (retainedCmpPicard prior hN s x k t z))).toReal +
    (Real.exp (t - s) + 1) / (2 * Real.exp (t - s)) * ‖retainedCmpField prior hN s x k t z‖ ^ 2 -
    Real.exp (t - s) / (Real.exp (t - s) - 1) *
      ⟪retainedCmpPerturbation prior hN s x k t z, retainedCmpField prior hN s x k t z⟫ -
    (Real.exp (t - s) - 1) / (2 * Real.exp (t - s)) *
      (Channel.operatorTrace (Channel.posteriorCovariance prior t
          (retainedCmpPicard prior hN s x k t z)) +
        Real.exp (t - s) ^ 2 * Channel.operatorTrace (Channel.posteriorCovariance prior s z)) -
    Channel.operatorTrace ((Channel.posteriorCovariance prior t
      (retainedCmpPicard prior hN s x k t z)).comp
        (retainedCmpJacobian prior hN s x k t z - ContinuousLinearMap.id ℝ _))

/-- **`eq:trace-identity` for the retained iterates**, at any real time `t ≠ s`: the signed trace
combination of the nodal field is the explicit trace data. -/
theorem retainedCmpField_signedTrace (hp : MemLp id 2 prior) (k : ℕ) (t : ℝ) (ht : t ≠ s)
    (z : EuclideanSpace ℝ ι) :
    ⟪z - Channel.posteriorMean prior s z, retainedCmpField prior hN s x k t z⟫ -
        Channel.operatorTrace (retainedCmpFieldDeriv prior hN s x k t z) =
      retainedCmpTraceData prior hN s x k t z := by
  have hd := hasFDerivAt_retainedCmpPicard prior hN s x hp k t z
  have h1 := trace_identity prior hp s t ht (retainedCmpPicard prior hN s x k t) z
    hd.differentiableAt
  rw [hd.fderiv] at h1
  have h2 := (hasFDerivAt_retainedCmpField prior hN s x hp k t z).fderiv
  change fderiv ℝ (channelMeanOffset prior s t (retainedCmpPicard prior hN s x k t)) z = _ at h2
  rw [h2] at h1
  have hdisp : channelPosteriorPairDisplacement prior s t z
      (retainedCmpPicard prior hN s x k t z) = retainedCmpPerturbation prior hN s x k t z := by
    unfold channelPosteriorPairDisplacement retainedCmpPerturbation eulerMap
    abel
  rw [hdisp] at h1
  exact h1

/-! ### The correction `𝒰` as a scalar-coefficient linear form -/

/-- `𝒰 f (u) = Σ_p retainedCoeff p u • f_p`, in the linear form notation. -/
theorem retainedCorrection_eq_linForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : Fin M → Fin (N + 1) → E) (u : ℝ) :
    retainedCorrection hN s x v u =
      retainedCmpLinForm (fun p => retainedCoeff hN s x p u) (fun p => v p.1 p.2) := by
  have := retainedPicardOp_eq_linOp hN s x (fun p : Fin M × Fin (N + 1) => v p.1 p.2) u
  exact this

/-- The signed trace combination commutes with `𝒰` (scalar weights independent of `z`), before any
absolute value is taken. -/
theorem retainedCmp_signedTrace_retainedCorrection (f : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)
    (D : Fin M → Fin (N + 1) → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    (r : EuclideanSpace ℝ ι) (u : ℝ) :
    ⟪r, retainedCorrection hN s x f u⟫ - Channel.operatorTrace (retainedCorrection hN s x D u) =
      retainedCorrection hN s x (fun i j => ⟪r, f i j⟫ - Channel.operatorTrace (D i j)) u := by
  rw [retainedCorrection_eq_linForm, retainedCorrection_eq_linForm, retainedCorrection_eq_linForm]
  exact signedTrace_commutes_linear_form _ _ _ r

/-- The signed trace combination commutes with `𝒱` (scalar weights independent of `z`). -/
theorem retainedCmp_signedTrace_retainedScaledCoefficient
    (f : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)
    (D : Fin M → Fin (N + 1) → (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι))
    (r : EuclideanSpace ℝ ι) (Cstar ρ : ℝ) (i : Fin M) (q : Fin (N + 1)) :
    ⟪r, retainedScaledCoefficient hN s x f Cstar ρ i q⟫ -
        Channel.operatorTrace (retainedScaledCoefficient hN s x D Cstar ρ i q) =
      retainedScaledCoefficient hN s x (fun a b => ⟪r, f a b⟫ - Channel.operatorTrace (D a b))
        Cstar ρ i q := by
  rw [retainedScaledCoefficient_eq_linForm, retainedScaledCoefficient_eq_linForm,
    retainedScaledCoefficient_eq_linForm]
  exact signedTrace_commutes_linear_form _ _ _ r

section Retained

variable {h : ℝ} (hm : RetainedMeshHyp s h x)

include hm

/-- **The signed trace combination of the next candidate value is `𝒰` of the real trace data at the
nodes.**  For every real `u`,
`r_s · (Z^{[k+1]}_u − Z^E(u)) − tr D_z(Z^{[k+1]}_u − Z^E(u)) = (𝒰 T^{[k]})(u)`,
`T^{[k]}_{ι,j} = retainedCmpTraceData k u_{ι,j} z`. -/
theorem retainedCmp_signedTrace_perturbation_succ (hp : MemLp id 2 prior) (k : ℕ) (u : ℝ)
    (z : EuclideanSpace ℝ ι) :
    ⟪z - Channel.posteriorMean prior s z, retainedCmpPerturbation prior hN s x (k + 1) u z⟫ -
        Channel.operatorTrace (retainedCmpPerturbationDeriv prior hN s x (k + 1) u z) =
      retainedCorrection hN s x
        (fun i j => retainedCmpTraceData prior hN s x k (retainedNode hN x i j) z) u := by
  rw [retainedCmpPerturbation_succ, retainedCmpPerturbationDeriv_succ,
    retainedCmp_signedTrace_retainedCorrection]
  congr 1
  funext i j
  exact retainedCmpField_signedTrace prior hN s x hp k _ (s_lt_retainedNode hm i j).ne' z

/-- **The signed trace combination of the scaled coefficient is `𝒱` of the real trace data at the
nodes** (`eq:scaled-coefficient-bounds`, last line, before absolute values):
`r_s · β_g − tr D_zβ_g = 𝒱_{ι,r}^{(ρ)} T^{[k]}`. -/
theorem retainedCmp_signedTrace_auxCoefficient (hp : MemLp id 2 prior) (Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (q : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    ⟪z - Channel.posteriorMean prior s z, retainedCmpAuxCoefficient prior hN s x Cstar ρ k i q z⟫ -
        Channel.operatorTrace (retainedCmpAuxCoefficientDeriv prior hN s x Cstar ρ k i q z) =
      retainedScaledCoefficient hN s x
        (fun a b => retainedCmpTraceData prior hN s x k (retainedNode hN x a b) z) Cstar ρ i q := by
  unfold retainedCmpAuxCoefficient retainedCmpAuxCoefficientDeriv
  rw [retainedCmp_signedTrace_retainedScaledCoefficient]
  congr 1
  funext a b
  exact retainedCmpField_signedTrace prior hN s x hp k _ (s_lt_retainedNode hm a b).ne' z

/-- The signed trace combination of the aux perturbation `Δ = a β_g` (`a = σ ω_{u₊}`, or
`a = θ σ ω_{u₊}` on the θ-segment). -/
theorem retainedCmp_signedTrace_auxPerturbation (hp : MemLp id 2 prior) (a Cstar ρ : ℝ) (k : ℕ)
    (i : Fin M) (q : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    ⟪z - Channel.posteriorMean prior s z,
        retainedCmpAuxPerturbation prior hN s x a Cstar ρ k i q z⟫ -
        Channel.operatorTrace (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar ρ k i q z) =
      a * retainedScaledCoefficient hN s x
        (fun a' b => retainedCmpTraceData prior hN s x k (retainedNode hN x a' b) z) Cstar ρ i q := by
  unfold retainedCmpAuxPerturbation retainedCmpAuxPerturbationDeriv
  rw [inner_smul_right, map_smul, smul_eq_mul, ← mul_sub,
    retainedCmp_signedTrace_auxCoefficient prior hN s x hm hp]

/-- **Sum over nodes**: `|r_s·β_g − tr D_zβ_g| ≤ Σ_p |C_* J ρ^r w_{ι,r,p}| |T_p|`
(exact, no constant lost). -/
theorem abs_retainedCmp_signedTrace_auxCoefficient_le_sum (hp : MemLp id 2 prior) (Cstar ρ : ℝ)
    (k : ℕ) (i : Fin M) (q : Fin (N + 1)) (z : EuclideanSpace ℝ ι) :
    |⟪z - Channel.posteriorMean prior s z,
        retainedCmpAuxCoefficient prior hN s x Cstar ρ k i q z⟫ -
        Channel.operatorTrace (retainedCmpAuxCoefficientDeriv prior hN s x Cstar ρ k i q z)| ≤
      ∑ p : Fin M × Fin (N + 1), |retainedCmpScaledWeight hN s x Cstar ρ i q p| *
        |retainedCmpTraceData prior hN s x k (retainedNode hN x p.1 p.2) z| := by
  rw [retainedCmp_signedTrace_auxCoefficient prior hN s x hm hp, retainedScaledCoefficient_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [smul_eq_mul, abs_mul]
  rfl

/-- **`eq:scaled-coefficient-bounds`, last line, at `ρ_J`**:
`|r_s·β_g − tr D_zβ_g| ≤ 8 C_* e^{c_ρ} J · B_T`, where `B_T` bounds the absolute values of the trace
data at the nodes of the subintervals `ι' ≤ ι`. -/
theorem abs_retainedCmp_signedTrace_auxCoefficient_rhoJ_le (hp : MemLp id 2 prior)
    (Cstar cρ : ℝ) (k : ℕ) (i : Fin M) (q : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ}
    (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      |retainedCmpTraceData prior hN s x k (retainedNode hN x k' j) z| ≤ B) :
    |⟪z - Channel.posteriorMean prior s z,
        retainedCmpAuxCoefficient prior hN s x Cstar (rhoJ cρ (N + 1)) k i q z⟫ -
        Channel.operatorTrace
          (retainedCmpAuxCoefficientDeriv prior hN s x Cstar (rhoJ cρ (N + 1)) k i q z)| ≤
      8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B := by
  rw [retainedCmp_signedTrace_auxCoefficient prior hN s x hm hp]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i le_rfl 0)
  have := norm_retainedScaledCoefficient_rhoJ_le_logFree hN hm
    (fun a b => retainedCmpTraceData prior hN s x k (retainedNode hN x a b) z) i q hC hc
    (B := B) fun k' hk' => (pi_norm_le_iff_of_nonneg hB0).mpr fun j => by
      rw [Real.norm_eq_abs]; exact hB k' hk' j
  rwa [Real.norm_eq_abs] at this

/-- The same for the aux perturbation `a β_g`: `|r_s·Δ − tr DΔ| ≤ |a| · 8 C_* e^{c_ρ} J B_T`. -/
theorem abs_retainedCmp_signedTrace_auxPerturbation_rhoJ_le (hp : MemLp id 2 prior)
    (a Cstar cρ : ℝ) (k : ℕ) (i : Fin M) (q : Fin (N + 1)) (z : EuclideanSpace ℝ ι) {B : ℝ}
    (hC : 0 ≤ Cstar) (hc : 0 ≤ cρ)
    (hB : ∀ k' : Fin M, k' ≤ i → ∀ j : Fin (N + 1),
      |retainedCmpTraceData prior hN s x k (retainedNode hN x k' j) z| ≤ B) :
    |⟪z - Channel.posteriorMean prior s z,
        retainedCmpAuxPerturbation prior hN s x a Cstar (rhoJ cρ (N + 1)) k i q z⟫ -
        Channel.operatorTrace
          (retainedCmpAuxPerturbationDeriv prior hN s x a Cstar (rhoJ cρ (N + 1)) k i q z)| ≤
      |a| * (8 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) * B) := by
  unfold retainedCmpAuxPerturbation retainedCmpAuxPerturbationDeriv
  rw [inner_smul_right, map_smul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left
    (abs_retainedCmp_signedTrace_auxCoefficient_rhoJ_le prior hN s x hm hp Cstar cρ k i q z hC hc hB)
    (abs_nonneg _)

/-- **Candidate values**: for `u ∈ [s, s+h]`,
`|r_s·(Z^{[k+1]}_u − Z^E(u)) − tr D_z(…)| ≤ 4 Λ_N e^h B_T (u − s)` (log-free `𝒰` bound), where `B_T`
bounds the trace data at all nodes. -/
theorem abs_retainedCmp_signedTrace_perturbation_succ_le (hp : MemLp id 2 prior) (k : ℕ)
    {u : ℝ} (hu : u ∈ Icc s (s + h)) (z : EuclideanSpace ℝ ι) {B : ℝ}
    (hB : ∀ i : Fin M, ∀ j : Fin (N + 1),
      |retainedCmpTraceData prior hN s x k (retainedNode hN x i j) z| ≤ B) :
    |⟪z - Channel.posteriorMean prior s z, retainedCmpPerturbation prior hN s x (k + 1) u z⟫ -
        Channel.operatorTrace (retainedCmpPerturbationDeriv prior hN s x (k + 1) u z)| ≤
      retainedOperatorConstantLogFree N h * B * (u - s) := by
  rw [retainedCmp_signedTrace_perturbation_succ prior hN s x hm hp]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ⟨0, hm.pos⟩ 0)
  have := norm_retainedCorrection_le_logFree hN hm
    (fun i j => retainedCmpTraceData prior hN s x k (retainedNode hN x i j) z) (B := B)
    (fun k' => (pi_norm_le_iff_of_nonneg hB0).mpr fun j => by
      rw [Real.norm_eq_abs]; exact hB k' j) hu
  rwa [Real.norm_eq_abs] at this

end Retained

end SqrtDiffusion.RetainedComparison
