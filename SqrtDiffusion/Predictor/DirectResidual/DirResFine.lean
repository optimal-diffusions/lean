import SqrtDiffusion.Algorithm.DirectApprox.DirApproxLogFree
import SqrtDiffusion.Algorithm.Execution.FineResidual
import SqrtDiffusion.Algorithm.Execution.FineTrajectoryReal

/-!
# The residual of the computed single-panel fine candidate (T5 item 8, part 6)

Fine intervals have no acceptance tests (item (i), fine intervals, of the proof of `prop:predictor-certificate`):
the residual of the computed candidate `Ẑ = dirApproxFinePicard … m' F' (K+1)` is the residual of the exact-score
candidate `Z* = directFinePicard … (m_s(z)) m (K+1)` (`eq:single-panel-fine-residual`, `fineTrajectory_residual`) plus
the derivative difference and the mean difference of `eq:picard-error-stability`
(`dirApproxFinePicard_final_stability_logfree`).

* `dirRes_fine_residual_transfer`: the generic transfer (any normed space, any `F`, any exact residual bound `r`);
* `dirRes_fine_lipschitz`: the hypothesis `hLip` of the stability theorems for the computed vs exact iterates is
  *derived*, by induction over the rounds, from the per-round displacement bound `D*` and the local ball of
  `lem:local-posterior` (`lem:fine-propagation`, posterior part);
* `dirRes_fine_residual`: the fine residual of the computed candidate with the explicit exact-score bound
  `fineResidualBound c C d1 h N = 202 (1+2N) A h d₁^{3/2} (25/26)^N`.

Inputs: `LocalMoments` at the starting point, the exact fine regime `FineDensityRegime`, the cache error and the estimate
error `ε` at the Picard nodes of rounds `k ≤ K` (`dirApproxFine_first_node_estimate` gives the starting node), and the
numerical condition `D* ≤ (3/4) c₁/√d₁` (the manuscript's `h_f E_h √d₂ ≪ 1`).
-/

noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Set
open scoped BigOperators RealInnerProductSpace

namespace SqrtDiffusion.DirRes

open Posterior Predictor Algorithm.Execution Algorithm.DirectApprox

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- **Transfer of the exact-score residual to the computed residual, single-panel fine step**
(`eq:picard-error-stability`). -/
theorem dirRes_fine_residual_transfer (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ) {h : ℝ} (hh : 0 < h)
    (z m m' : E) (F : ℝ → E → E) (F' : ℕ → ℝ → E → E) {L ε r : ℝ} (hL : 0 ≤ L)
    (hε : 0 ≤ ε) (hm : ‖m' - m‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        F (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hLip : ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖F u (dirApproxFinePicard hJ s h z m' F' k u) - F u (directFinePicard hJ s h z m F k u)‖ ≤
        L * ‖dirApproxFinePicard hJ s h z m' F' k u - directFinePicard hJ s h z m F k u‖)
    (hκ : 2 * h * L < 1)
    (hexact : ∀ u ∈ Icc s (s + h), ∀ d : E,
      HasDerivAt (directFinePicard hJ s h z m F (K + 1)) d u →
      ‖d - F u (directFinePicard hJ s h z m F (K + 1) u)‖ ≤ r) :
    ∀ u ∈ Icc s (s + h), ∀ d' : E,
      HasDerivAt (dirApproxFinePicard hJ s h z m' F' (K + 1)) d' u →
      ‖d' - F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u)‖ ≤
        r + (Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε + L *
          (((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) / (1 - 2 * h * L)))) +
        L * (((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) / (1 - 2 * h * L)) := by
  intro u hu d'' hd''
  obtain ⟨hmean, hder⟩ := dirApproxFinePicard_final_stability_logfree hN hJ s hh
    z m m' F F' hL hε hm K hest hLip hκ
  obtain ⟨d', d, hd', hd, hdd⟩ := hder u hu
  have huniq : d'' = d' := hd''.unique hd'
  subst huniq
  have h1 := hexact u hu d hd
  have h2 := hmean u hu
  calc ‖d'' - F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u)‖
      = ‖(d - F u (directFinePicard hJ s h z m F (K + 1) u)) + (d'' - d) +
          (F u (directFinePicard hJ s h z m F (K + 1) u) -
            F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u))‖ := by congr 1; abel
    _ ≤ ‖d - F u (directFinePicard hJ s h z m F (K + 1) u)‖ + ‖d'' - d‖ +
          ‖F u (directFinePicard hJ s h z m F (K + 1) u) -
            F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u)‖ := norm_add₃_le
    _ ≤ _ := by
        have h3 : ‖F u (directFinePicard hJ s h z m F (K + 1) u) -
            F u (dirApproxFinePicard hJ s h z m' F' (K + 1) u)‖ ≤
            L * (((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) / (1 - 2 * h * L)) := by
          rw [norm_sub_rev]; exact h2
        linarith

end Transfer

section Fine

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable {c C d1 h : ℝ} {N : ℕ}

/-- The exact canonical iterates stay within `c₁/(4√d₁)` of the exact-score Euler point. -/
theorem dirRes_fine_exact_ball (hJ : 2 ≤ N + 1) (s : ℝ) (z : EuclideanSpace ℝ ι)
    (reg : FineRegime c C d1 h (N + 1)) (hm : LocalMoments prior s z c C d1) (k : ℕ) {u : ℝ}
    (hu : u ∈ Icc s (s + h)) :
    ‖canonicalFinePicard prior hJ s h k u z - eulerMap prior s (u - s) z‖ ≤
      fineLocalRadius c C / (4 * Real.sqrt d1) := by
  have hdisp := (fineTrajectory_real_bounds prior hJ s z reg hm k hu).1
  have hd0 : 0 < d1 := by linarith [reg.d1_one]
  have hs : 0 < Real.sqrt d1 := Real.sqrt_pos.2 hd0
  have hss : Real.sqrt d1 * Real.sqrt d1 = d1 := Real.mul_self_sqrt hd0.le
  have hK := fineDisplacementConstant_nonneg reg.c_pos reg.C_one (N + 1)
  have ht0 : 0 ≤ u - s := by linarith [hu.1]
  have ht1 : u - s ≤ h := by linarith [hu.2]
  have h1 : (u - s) ^ 2 ≤ h ^ 2 := by gcongr
  have h2 : ‖finePicardPerturbation prior hJ s h k u z‖ ≤
      fineDisplacementConstant c C (N + 1) * h ^ 2 * (d1 * Real.sqrt d1) :=
    hdisp.trans (by gcongr)
  have h3 : fineDisplacementConstant c C (N + 1) * h ^ 2 * (d1 * Real.sqrt d1) ≤
      fineLocalRadius c C / (4 * Real.sqrt d1) := by
    rw [le_div_iff₀ (by positivity)]
    have : fineDisplacementConstant c C (N + 1) * h ^ 2 * (d1 * Real.sqrt d1) * (4 * Real.sqrt d1) =
        4 * fineDisplacementConstant c C (N + 1) * (h * d1) ^ 2 := by
      have : fineDisplacementConstant c C (N + 1) * h ^ 2 * (d1 * Real.sqrt d1) *
          (4 * Real.sqrt d1) = 4 * fineDisplacementConstant c C (N + 1) * h ^ 2 * d1 *
          (Real.sqrt d1 * Real.sqrt d1) := by ring
      rw [this, hss]; ring
    rw [this]
    exact reg.radius
  exact h2.trans h3

/-- **`hLip` for the computed vs exact fine iterates, derived by induction over the rounds**
(`lem:fine-propagation`, posterior part).  With `L = D d₁`, the per-round displacement
`D* = ((e^h - 1) ε + 2h(1 + e^h) ε)/(1 - 2hL)` and `D* ≤ (3/4) c₁/√d₁`, for every round `k ≤ K + 1` and every real
`u ∈ [s, s+h]`, `‖m_u(Ẑ^{[k]}_u) - m_u(Z^{[k]}_u)‖ ≤ L ‖Ẑ^{[k]}_u - Z^{[k]}_u‖`. -/
theorem dirRes_fine_lipschitz (hp : MemLp id 2 prior) (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ)
    (z m' : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (reg : FineRegime c C d1 h (N + 1)) (hm : LocalMoments prior s z c C d1) {ε : ℝ} (hε : 0 ≤ ε)
    (hmc : ‖m' - Channel.posteriorMean prior s z‖ ≤ ε) (K : ℕ)
    (hest : ∀ k ≤ K, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        Channel.posteriorMean prior (directFineNode hJ s h j)
          (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hκ : 2 * h * (fineLocalCovConstant c C * d1) < 1)
    (hDs : ((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) /
        (1 - 2 * h * (fineLocalCovConstant c C * d1)) ≤
      3 / 4 * (fineLocalRadius c C / Real.sqrt d1)) :
    ∀ k ≤ K + 1, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxFinePicard hJ s h z m' F' k u) -
          Channel.posteriorMean prior u
            (directFinePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        fineLocalCovConstant c C * d1 *
          ‖dirApproxFinePicard hJ s h z m' F' k u -
            directFinePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u‖ := by
  have hL0 : 0 ≤ fineLocalCovConstant c C * d1 :=
    mul_nonneg (fineLocalCovConstant_nonneg reg.c_pos reg.C_one) (by linarith [reg.d1_one])
  have hd0 : 0 < d1 := by linarith [reg.d1_one]
  have hs : 0 < Real.sqrt d1 := Real.sqrt_pos.2 hd0
  have hr := fineLocalRadius_pos reg.c_pos reg.C_one
  have hmargin : h * d1 ≤ fineLocalRadius c C := by linarith [reg.margin]
  have key : ∀ n, n ≤ K + 2 → ∀ k < n, ∀ u ∈ Icc s (s + h),
      ‖Channel.posteriorMean prior u (dirApproxFinePicard hJ s h z m' F' k u) -
          Channel.posteriorMean prior u
            (directFinePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u)‖ ≤
        fineLocalCovConstant c C * d1 *
          ‖dirApproxFinePicard hJ s h z m' F' k u -
            directFinePicard hJ s h z (Channel.posteriorMean prior s z)
              (Channel.posteriorMean prior) k u‖ := by
    intro n
    induction n with
    | zero => intro _ k hk; omega
    | succ n ih =>
      intro hn k hk u hu
      by_cases hkn : k < n
      · exact ih (by omega) k hkn u hu
      · have hkeq : k = n := by omega
        subst hkeq
        have hst := dirApproxFinePicard_stability_logfree_upTo hN hJ s reg.h_pos z
          (Channel.posteriorMean prior s z) m' (Channel.posteriorMean prior) F' hL0 hε hmc k
          (fun j hj => hest j (by omega)) (fun j hj => ih (by omega) j hj) hκ
        have hDk := (hst k le_rfl u hu).trans hDs
        have hx : ‖directFinePicard hJ s h z (Channel.posteriorMean prior s z)
            (Channel.posteriorMean prior) k u - eulerMap prior s (u - s) z‖ ≤
            fineLocalRadius c C / Real.sqrt d1 := by
          have := dirRes_fine_exact_ball prior hJ s z reg hm k hu
          refine this.trans ?_
          rw [div_le_div_iff₀ (by positivity) hs]
          nlinarith
        have hy : ‖dirApproxFinePicard hJ s h z m' F' k u - eulerMap prior s (u - s) z‖ ≤
            fineLocalRadius c C / Real.sqrt d1 := by
          have h1 := dirRes_fine_exact_ball prior hJ s z reg hm k hu
          have h2 : ‖dirApproxFinePicard hJ s h z m' F' k u - eulerMap prior s (u - s) z‖ ≤
              ‖dirApproxFinePicard hJ s h z m' F' k u -
                directFinePicard hJ s h z (Channel.posteriorMean prior s z)
                  (Channel.posteriorMean prior) k u‖ +
              ‖canonicalFinePicard prior hJ s h k u z - eulerMap prior s (u - s) z‖ := by
            calc _ = ‖(dirApproxFinePicard hJ s h z m' F' k u -
                  directFinePicard hJ s h z (Channel.posteriorMean prior s z)
                    (Channel.posteriorMean prior) k u) +
                  (canonicalFinePicard prior hJ s h k u z - eulerMap prior s (u - s) z)‖ := by
                  congr 1
                  unfold canonicalFinePicard
                  abel
              _ ≤ _ := norm_add_le _ _
          have h3 : fineLocalRadius c C / (4 * Real.sqrt d1) =
              1 / 4 * (fineLocalRadius c C / Real.sqrt d1) := by field_simp
          have h6 := hst k le_rfl u hu
          linarith
        exact fine_posteriorMean_lipschitz_of_ball prior hp s z reg.c_pos reg.C_one reg.d1_one hm hu
          hmargin hx hy
  intro k hk u hu
  exact key (K + 2) le_rfl k (by omega) u hu


/-- **Residual of the computed single-panel fine candidate** (`lem:fine-propagation` and item (i), fine intervals,
of the proof of `prop:predictor-certificate`).  Let `Ẑ = dirApproxFinePicard … m' F' (N+1)` be the computed fine
candidate after `J = N + 1` rounds (cache `m'`, per-round estimated fields `F'`) with cache error and per-node
estimate errors at most `ε` on the rounds `k ≤ N`.  Under the exact fine regime, the local moment bound at `(s, z)`
and `D* ≤ (3/4) c₁/√d₁` (`D* = ((e^h - 1) ε + 2h(1 + e^h) ε)/(1 - 2hL)`, `L = D d₁`), every derivative `d'` of `Ẑ`
satisfies `‖d' - m_u(Ẑ(u))‖ ≤ r* + [e^h ε + Λ_I((1 + e^h) ε + L D*)] + L D*`, with the exact-score fine
residual `r* = fineResidualBound c C d1 h N` (`eq:single-panel-fine-residual`). -/
theorem dirRes_fine_residual (hp : MemLp id 2 prior) (hN : 0 < N) (hJ : 2 ≤ N + 1) (s : ℝ)
    (z m' : EuclideanSpace ℝ ι) (F' : ℕ → ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (reg : FineDensityRegime c C d1 h N) (hm : LocalMoments prior s z c C d1) {ε : ℝ} (hε : 0 ≤ ε)
    (hmc : ‖m' - Channel.posteriorMean prior s z‖ ≤ ε)
    (hest : ∀ k ≤ N, ∀ j : Fin (N + 1),
      ‖F' k (directFineNode hJ s h j) (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j)) -
        Channel.posteriorMean prior (directFineNode hJ s h j)
          (dirApproxFinePicard hJ s h z m' F' k (directFineNode hJ s h j))‖ ≤ ε)
    (hDs : ((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) /
        (1 - 2 * h * (fineLocalCovConstant c C * d1)) ≤
      3 / 4 * (fineLocalRadius c C / Real.sqrt d1)) :
    ∀ u ∈ Icc s (s + h), ∀ d' : EuclideanSpace ℝ ι,
      HasDerivAt (dirApproxFinePicard hJ s h z m' F' (N + 1)) d' u →
      ‖d' - Channel.posteriorMean prior u (dirApproxFinePicard hJ s h z m' F' (N + 1) u)‖ ≤
        fineResidualBound c C d1 h N +
        (Real.exp h * ε + lebesgueLog N * ((1 + Real.exp h) * ε +
          fineLocalCovConstant c C * d1 *
            (((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) /
              (1 - 2 * h * (fineLocalCovConstant c C * d1))))) +
        fineLocalCovConstant c C * d1 *
          (((Real.exp h - 1) * ε + 2 * h * (1 + Real.exp h) * ε) /
            (1 - 2 * h * (fineLocalCovConstant c C * d1))) := by
  have hL0 : 0 ≤ fineLocalCovConstant c C * d1 :=
    mul_nonneg (fineLocalCovConstant_nonneg reg.c_pos reg.C_one) (by linarith [reg.d1_one])
  have hΛ : 6 ≤ lebesgueLog N := by
    unfold lebesgueLog
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  have hκ : 2 * h * (fineLocalCovConstant c C * d1) < 1 := by
    have h1 := reg.jac
    have hh := reg.h_pos
    have h2 : 0 ≤ h * (fineLocalCovConstant c C * d1) := mul_nonneg hh.le hL0
    nlinarith
  exact dirRes_fine_residual_transfer hN hJ s reg.h_pos z (Channel.posteriorMean prior s z) m'
    (Channel.posteriorMean prior) F' hL0 hε hmc N hest
    (dirRes_fine_lipschitz prior hp hN hJ s z m' F' reg.toFineRegime hm hε hmc N hest hκ hDs) hκ
    (fineTrajectory_residual prior hJ s z hp hN reg hm)

end Fine

end SqrtDiffusion.DirRes
