import SqrtDiffusion.Algorithm.DirectApprox.DirApproxDomShift
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxAux
import SqrtDiffusion.Algorithm.DirectApprox.DirApproxLogFree

/-!
# The Lipschitz bound along the segment between the computed and the exact iterate (gap D2, `hLip`)

Manuscript: `lem:picard-error-stability` assumes `|Dm_u(x)|_op ≤ L` "on the real segments between corresponding
iterates", and the proof of `lem:propagation` ("Nodal estimates for the next update", "Displacements and
coefficients") obtains it from `lem:shift`(a).  The apparent circle is: the shift lemma needs the displacement to
be small; the displacement is what the stability recursion bounds; the recursion needs the Lipschitz bound.

It is resolved by the **ordered induction over the Picard rounds** formalized here (`dirDom_coarse_displacement`):

* `dirDom_lipschitz_of_cert`: the exponential moment bound `(c, K)` and the covariance bound `L_acc` at a point `x`
  (here a point of the *computed* iterate `Ẑ^{[k]}`, supplied by the computed hull,
  `dirWire_node_moment`) and a displacement `‖y − x‖ ≤ D` with the guards of `lem:shift`
  give `‖m_u(y) − m_u(x)‖ ≤ 3 max(1, L_acc) ‖y − x‖` (`lem:shift`(a), mean Lipschitz bound).
* Round `k`'s Lipschitz bound uses `Δ_k ≤ D` (induction hypothesis) and the certificate along `Ẑ^{[k]}`; the one-step
  estimate `Δ_{k+1} ≤ A + Λ h L Δ_k` (`rounds_step_at` inside `dirApproxCoarsePicard_stability_simple_logfree_upTo`)
  then reproduces `Δ_{k+1} ≤ D` since `4 h L ≤ 1/4`.  Round `0` needs no Lipschitz bound.

No exact-score certificate is used: the computed side supplies the certificate at the point where the shift starts.
The conclusions are the displacement of the iterates, of the auxiliary points (`O(J² h ε)`), and `hLip` itself.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Set
open scoped RealInnerProductSpace

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Algorithm.Execution

section Lipschitz

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- **`lem:shift`(a): the mean is Lipschitz between a certified point and a nearby point.** -/
theorem dirDom_lipschitz_of_cert (u c K R Lacc D : ℝ) (x y : EuclideanSpace ℝ ι)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hD : D * R ≤ min (Real.log 2) (eulerTiltCommonRadius c)) (hDq : D ^ 2 / c ≤ 1)
    (hexp : PosteriorExpMoment prior u x c K)
    (hcov : Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u x)) ≤ Lacc)
    (hxy : ‖y - x‖ ≤ D) :
    ‖Channel.posteriorMean prior u y - Channel.posteriorMean prior u x‖ ≤
      3 * max 1 Lacc * ‖y - x‖ := by
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hxy
  have hsh := dirCert_spatialShift_of_accepted prior u c K R Lacc x (y - x) hc hK hR hKR
    (le_trans (mul_le_mul_of_nonneg_right hxy hR) hD)
    (le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxy 2) hc.le) hDq)
    hradius hexp hcov
  exact (dirCert_shift_control prior u c K R (max 1 Lacc) x y hsh).2.2.1

end Lipschitz

section Coarse

variable {ι : Type*} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {N : ℕ} (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
variable (z m' : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

include hN hh in
/-- **Ordered induction resolving `hLip`** (deterministic).  Let `Ẑ^{[k]} = dirApproxCoarsePicard … m' F' k` be the
computed iterates (cache `m'`, round fields `F' k`) and `Z^{[k],⋆} = directCoarsePicard … (m_s z) m_u k` the
exact-score iterates.  Assume

* the cache error `‖m' − m_s(z)‖ ≤ ε` and the nodal estimate errors `≤ ε` of the rounds `k < n` (`hest`);
* **the certificate along the computed iterates** of the rounds `k < n`: the exponential moment bound `(c, K)` and
  the covariance bound `L_acc` at every real time `u ∈ [s, s+h]` (`hcert`; on the coarse panels this is
  `dirWire_node_moment` from `T_k`; on the startup interval it is the Euler-point certificate);
* the guards of `lem:shift` at the displacement bound `D = (56/3) h ε`, and `h ≤ 1/2`, `4 h · 3 max(1,L_acc) ≤ 1/4`.

Then for every `k ≤ n`, `‖Ẑ^{[k]} − Z^{[k],⋆}‖_{[s,s+h]} ≤ (56/3) h ε`, and the Lipschitz hypothesis `hLip` of the
stability lemmas holds for all rounds `k < n` with `L = 3 max(1, L_acc)`. -/
theorem dirDom_coarse_displacement {ε c K R Lacc : ℝ} (hε : 0 ≤ ε) (hh2 : h ≤ 1 / 2)
    (hm : ‖m' - Channel.posteriorMean prior s z‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hcert : ∀ k < n, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z m' F' k u) c K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirApproxCoarsePicard hJ s h z m' F' k u))) ≤ Lacc)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hD : 56 / 3 * h * ε * R ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * ε) ^ 2 / c ≤ 1)
    (hκ : 4 * h * (3 * max 1 Lacc) ≤ 1 / 4) :
    (∀ k ≤ n, ∀ u ∈ Icc s (s + h),
      ‖dirApproxCoarsePicard hJ s h z m' F' k u -
        directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u‖ ≤
        56 / 3 * h * ε) ∧
    (∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard hJ s h z m' F' k u) -
          Channel.posteriorMean prior u (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u)‖ ≤
        3 * max 1 Lacc * ‖dirApproxCoarsePicard hJ s h z m' F' k u -
          directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u‖) := by
  have hL0 : 0 ≤ 3 * max 1 Lacc := by positivity
  have key : ∀ j, j ≤ n → ∀ k < j, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxCoarsePicard hJ s h z m' F' k u) -
          Channel.posteriorMean prior u (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u)‖ ≤
        3 * max 1 Lacc * ‖dirApproxCoarsePicard hJ s h z m' F' k u -
          directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u‖ := by
    intro j
    induction j with
    | zero => intro _ k hk; omega
    | succ j ih =>
      intro hj k hk u hu
      have hjn : j ≤ n := by omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
      · exact ih hjn k hk' u hu
      · have hb := dirApproxCoarsePicard_stability_simple_logfree_upTo hN hJ s hh z
          (Channel.posteriorMean prior s z) m' (Channel.posteriorMean prior) F' hL0 hε hh2 hm k
          (fun k hk' => hest k (by omega)) (ih hjn) hκ k le_rfl u hu
        obtain ⟨hex, hcv⟩ := hcert k (by omega) u hu
        have := dirDom_lipschitz_of_cert prior u c K R Lacc (56 / 3 * h * ε)
          (dirApproxCoarsePicard hJ s h z m' F' k u)
          (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z) (Channel.posteriorMean prior) k u)
          hc hK hR hKR hradius hD hDq hex hcv (by rwa [norm_sub_rev] at hb)
        rw [norm_sub_rev, norm_sub_rev (dirApproxCoarsePicard hJ s h z m' F' k u)]
        exact this
  have hLip := key n le_rfl
  refine ⟨fun k hk u hu => ?_, hLip⟩
  exact dirApproxCoarsePicard_stability_simple_logfree_upTo hN hJ s hh z (Channel.posteriorMean prior s z)
    m' (Channel.posteriorMean prior) F' hL0 hε hh2 hm n hest hLip hκ k hk u hu

include hN hh in
/-- **Displacement of the auxiliary points** under the hypotheses of `dirDom_coarse_displacement`: for every round
`k < n` and every auxiliary index, the computed auxiliary point (computed cache, computed nodal data) is within
`(6 + 10 C_* e^{c_ρ} J²) h ε` of the one formed with the exact cache and the exact nodal data of the exact-score
iterate (the points of `RhoGood`, see `dirDom_exactAux_eq_potential`). -/
theorem dirDom_coarse_aux_displacement {ε c K R Lacc Cstar cρ : ℝ} (hC : 0 ≤ Cstar) (hc0 : 0 ≤ cρ)
    (hε : 0 ≤ ε) (hh6 : h ≤ 1 / 6)
    (hm : ‖m' - Channel.posteriorMean prior s z‖ ≤ ε) (n : ℕ)
    (hest : ∀ k < n, ∀ i j : Fin (N + 1),
      ‖F' k (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j))) -
        Channel.posteriorMean prior (directCoarseNode hJ s h (i, j))
          (dirApproxCoarsePicard hJ s h z m' F' k (directCoarseNode hJ s h (i, j)))‖ ≤ ε)
    (hcert : ∀ k < n, ∀ u ∈ Icc s (s + h),
      PosteriorExpMoment prior u (dirApproxCoarsePicard hJ s h z m' F' k u) c K ∧
      Real.sqrt (frobeniusSq (channelCovarianceMatrix prior u
        (dirApproxCoarsePicard hJ s h z m' F' k u))) ≤ Lacc)
    (hc : 0 < c) (hK : 1 ≤ K) (hR : 0 ≤ R) (hKR : K ≤ R ^ 2)
    (hradius : K + 1 + Real.log (4 / c) ≤ c * R ^ 2 / 2)
    (hD : 56 / 3 * h * ε * R ≤ min (Real.log 2) (eulerTiltCommonRadius c))
    (hDq : (56 / 3 * h * ε) ^ 2 / c ≤ 1)
    (hκ : 4 * h * (3 * max 1 Lacc) ≤ 1 / 4) :
    ∀ k < n, ∀ a : HullIndex (N + 1),
      ‖dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z m'
            (dirApproxCoefficient
              (directCoarseSamples hJ s h m' (F' k) (dirApproxCoarsePicard hJ s h z m' F' k))) a -
          dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z (Channel.posteriorMean prior s z)
            (dirApproxCoefficient
              (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
                (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
                  (Channel.posteriorMean prior) k))) a‖ ≤
        (6 + 10 * Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * ε := by
  have hL0 : 0 ≤ 3 * max 1 Lacc := by positivity
  have hLip := (dirDom_coarse_displacement prior hN hJ s hh z m' F' hε (by linarith) hm n hest hcert hc hK hR
    hKR hradius hD hDq hκ).2
  exact dirApproxCoarse_auxPoint_stability_simple_logfree_upTo hN hJ s hh hC hc0 z
    (Channel.posteriorMean prior s z) m' (Channel.posteriorMean prior) F' hL0 hε hh6 hm n hest hLip hκ

/-- The auxiliary points formed with the exact cache and the exact nodal data are the points
`coarsePotentialPoint` of the exact-score comparison (`RhoGood.aux`). -/
theorem dirDom_exactAux_eq_potential {cρ : ℝ} [RhoJ.RhoJOK (N + 1) cρ] (Cstar : ℝ) (k : Fin (N + 1))
    (a : HullIndex (N + 1)) :
    dirApproxAuxPoint (N + 1) s h Cstar (rhoJ cρ (N + 1)) z (Channel.posteriorMean prior s z)
        (dirApproxCoefficient
          (directCoarseSamples hJ s h (Channel.posteriorMean prior s z) (Channel.posteriorMean prior)
            (directCoarsePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k.val))) a =
      RhoJ.coarsePotentialPoint cρ hJ prior s h Cstar z (k, a) := by
  rw [dirApproxAuxPoint_eq_hullAuxPoint, RhoJ.coarsePotentialPoint_source, coarsePotentialValues_source]
  rfl

end Coarse

end SqrtDiffusion.Algorithm.DirectApprox
