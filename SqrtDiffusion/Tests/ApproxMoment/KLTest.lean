import SqrtDiffusion.Tests.ApproxMoment.KLStatistic
import SqrtDiffusion.Tests.MixedTimeScoreAlgebra
import SqrtDiffusion.Tests.MixedTimeAccuracy
import Mathlib.Probability.Moments.SubGaussian

/-! # Accuracy of the forward KL test (main_upper_v3, `lem:forward-kl-test`)

* Bridge: the stored estimates of the exact-score (approximate-score) replica are exactly the
  offsets of the mixed-time exact (approximate) component at scale `v_j` and precision `a_j = v_j² a_h`.
* Deterministic remainder `approxKLRemainder_le` and the scalar target `S*_KL = Σ_j w_j g_j`
  (`eq:kl-quadrature-scalars`).
* `L^p` replica error `approxKLReplicaError_memLp_bound` (`eq:kl-replica-error`), from the Gaussian
  tilt estimates of `MixedTimePrecision`.
* Chebyshev, Hoeffding tail for the number of bad replicas, and the median statement.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-! ### Bridge to the mixed-time component -/

omit [Fintype ι] in
/-- The stored estimate offset `ζ̂ = v_j⁻¹ m̂^{est} - m̂^{cache}` equals the mixed-time offset at scale
`v_j` and precision `a_j = v_j² a_h`. -/
theorem approxKLZeta_probe (field : ℝ → E → E) (s vp ah : ℝ) (hvp : 1 ≤ vp) (hah : 0 < ah)
    (J : ℕ) (z cache : E) (j : Fin (J + 2)) (g : E) :
    approxKLZeta (approxKLScale vp J j) cache (approxKLProbe field s vp ah J z cache j g) =
      mixedTimeApproximateOffset field s z cache (approxKLScale vp J j)
        (approxKLPrecision vp ah J j) g := by
  have hv : 0 < approxKLScale vp J j := lt_of_lt_of_le one_pos (one_le_approxKLScale hvp J j)
  have ha : 0 < approxKLPrecision vp ah J j := by unfold approxKLPrecision; positivity
  have hdiv : approxKLPrecision vp ah J j / approxKLScale vp J j ^ 2 = ah := by
    unfold approxKLPrecision; field_simp
  have h1 := mixedTimeQueryScale_eq (v := approxKLScale vp J j) (a := approxKLPrecision vp ah J j) hv ha
  have h2 := mixedTimeQuery_time s (v := approxKLScale vp J j) (a := approxKLPrecision vp ah J j) hv ha
  have h3 := mixedTimeQuery_eq_estimateQuery z cache g (v := approxKLScale vp J j)
    (a := approxKLPrecision vp ah J j) hv ha
  rw [hdiv] at h1 h2 h3
  unfold approxKLZeta approxKLProbe covarianceProbeEstimate mixedTimeApproximateOffset
  rw [h2, h1, h3]
  simp only [approxKLPoint, cachedEulerPoint, smul_smul, mul_inv]

/-- The node component of the field replica is the mixed-time approximate component. -/
theorem approxKLNodeComponent_field (field : ℝ → E → E) (s vp ah : ℝ) (hvp : 1 ≤ vp)
    (hah : 0 < ah) (J : ℕ) (z cache : E) (G : Fin (J + 2) → E) (j : Fin (J + 2)) :
    approxKLNodeComponent vp ah J z cache G
        (fun j => approxKLProbe field s vp ah J z cache j (G j))
        (fun j => approxKLProbe field s vp ah J z cache j (-G j)) j =
      approximateMixedTimeComponent field s z cache (approxKLScale vp J j)
        (approxKLPrecision vp ah J j) (G j) := by
  unfold approxKLNodeComponent approxKLComponent approximateMixedTimeComponent
  rw [approxKLZeta_probe field s vp ah hvp hah J z cache j,
    approxKLZeta_probe field s vp ah hvp hah J z cache j]
  rfl

/-- The exact-score node component is `exactMixedTimeComponent`. -/
theorem approxKLNodeComponent_exact (prior : Measure E) [IsProbabilityMeasure prior]
    (s vp ah : ℝ) (hvp : 1 ≤ vp) (hah : 0 < ah) (J : ℕ) (z cache : E) (G : Fin (J + 2) → E)
    (j : Fin (J + 2)) :
    approxKLNodeComponent vp ah J z cache G
        (fun j => approxKLProbe (Channel.posteriorMean prior) s vp ah J z cache j (G j))
        (fun j => approxKLProbe (Channel.posteriorMean prior) s vp ah J z cache j (-G j)) j =
      exactMixedTimeComponent prior s z cache (approxKLScale vp J j)
        (approxKLPrecision vp ah J j) (G j) :=
  approxKLNodeComponent_field (Channel.posteriorMean prior) s vp ah hvp hah J z cache G j

/-! ### The scalar target and the deterministic remainder -/

section Target

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- `g_j` of `eq:kl-quadrature-scalars`:
`(v₊-1) r̂_s·(ζ_j-ζ_0) - (v₊²-1)/2 (tr A_j - tr A_0)`, `A_j = Σ_j + ζ_jζ_jᵀ`, so `tr A_j = tr Σ_j + |ζ_j|²`. -/
def approxKLScalar (s vp : ℝ) (J : ℕ) (z cache : E) (j : Fin (J + 2)) : ℝ :=
  (vp - 1) * ⟪z - cache, mixedTimeMeanOffset prior s z cache (approxKLScale vp J j) -
      mixedTimeMeanOffset prior s z cache (approxKLScale vp J 0)⟫ -
    (vp ^ 2 - 1) / 2 *
      ((Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J j)) +
          ‖mixedTimeMeanOffset prior s z cache (approxKLScale vp J j)‖ ^ 2) -
        (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J 0)) +
          ‖mixedTimeMeanOffset prior s z cache (approxKLScale vp J 0)‖ ^ 2))

/-- `S*_KL = Σ_{j=1}^{J+1} w_j g_j` (`eq:kl-quadrature-scalars`). -/
def approxKLTarget (s vp : ℝ) (J : ℕ) (z cache : E) : ℝ :=
  ∑ j : Fin (J + 2), approxKLWeight J j * approxKLScalar prior s vp J z cache j

end Target

/-- Elementary remainder: the coefficients of the traces are `O(h²)` and that of the mean squares `O(h)`. -/
theorem approxKLRemainder_le (vp vj r0 rj t0 tj q0 qj tb L : ℝ) (hvp : 1 ≤ vp) (hv1 : 1 ≤ vj)
    (hv2 : vj ≤ vp) (ht0 : 0 ≤ t0) (htj : 0 ≤ tj) (ht0b : t0 ≤ tb) (htjb : tj ≤ tb)
    (hq0 : 0 ≤ q0) (hqj : 0 ≤ qj) (hq0L : q0 ≤ L) (hqjL : qj ≤ L) :
    |(vp - 1) * ((rj - vj * tj) - (r0 - 1 * t0)) -
        ((vp - 1) * (rj - r0) - (vp ^ 2 - 1) / 2 * ((tj + qj) - (t0 + q0)))| ≤
      (vp - 1) ^ 2 * tb + (vp ^ 2 - 1) / 2 * L := by
  have hA : 0 ≤ vp - 1 := by linarith
  have hB : 0 ≤ (vp ^ 2 - 1) / 2 := by nlinarith
  have hc : |(vp ^ 2 - 1) / 2 - (vp - 1) * vj| ≤ (vp - 1) ^ 2 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hexp : (vp - 1) * ((rj - vj * tj) - (r0 - 1 * t0)) -
        ((vp - 1) * (rj - r0) - (vp ^ 2 - 1) / 2 * ((tj + qj) - (t0 + q0))) =
      ((vp ^ 2 - 1) / 2 - (vp - 1) * vj) * tj + (-((vp - 1) ^ 2 / 2)) * t0 +
        (vp ^ 2 - 1) / 2 * (qj - q0) := by ring
  rw [hexp]
  have h1 : |((vp ^ 2 - 1) / 2 - (vp - 1) * vj) * tj| ≤ (vp - 1) ^ 2 / 2 * tb := by
    rw [abs_mul, abs_of_nonneg htj]
    exact mul_le_mul hc htjb htj (by positivity)
  have h2 : |(-((vp - 1) ^ 2 / 2)) * t0| ≤ (vp - 1) ^ 2 / 2 * tb := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (vp - 1) ^ 2 / 2), abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left ht0b (by positivity)
  have h3 : |(vp ^ 2 - 1) / 2 * (qj - q0)| ≤ (vp ^ 2 - 1) / 2 * L := by
    rw [abs_mul, abs_of_nonneg hB]
    apply mul_le_mul_of_nonneg_left _ hB
    rw [abs_le]
    constructor <;> linarith
  calc _ ≤ |((vp ^ 2 - 1) / 2 - (vp - 1) * vj) * tj + (-((vp - 1) ^ 2 / 2)) * t0| +
        |(vp ^ 2 - 1) / 2 * (qj - q0)| := abs_add_le _ _
    _ ≤ |((vp ^ 2 - 1) / 2 - (vp - 1) * vj) * tj| + |(-((vp - 1) ^ 2 / 2)) * t0| +
        |(vp ^ 2 - 1) / 2 * (qj - q0)| := by gcongr; exact abs_add_le _ _
    _ ≤ (vp - 1) ^ 2 / 2 * tb + (vp - 1) ^ 2 / 2 * tb + (vp ^ 2 - 1) / 2 * L := by gcongr
    _ = _ := by ring

/-- Abstract form of the replica/target decomposition (weights summing to one). -/
theorem approxKL_sum_identity {n : ℕ} (w F l g : Fin n → ℝ) (i0 : Fin n) (c : ℝ)
    (hw : ∑ j, w j = 1) :
    c * (∑ j, w j * F j - F i0) - ∑ j, w j * g j =
      c * (∑ j, w j * (F j - l j) - (F i0 - l i0)) +
        ∑ j, w j * (c * (l j - l i0) - g j) := by
  have h1 : ∑ j, w j * (F j - l j) = ∑ j, w j * F j - ∑ j, w j * l j := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ j, w j * (c * (l j - l i0) - g j) =
      c * ∑ j, w j * l j - c * l i0 - ∑ j, w j * g j := by
    have e : ∀ j, w j * (c * (l j - l i0) - g j) = c * (w j * l j) - c * l i0 * w j - w j * g j := by
      intro j; ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
    ring
  rw [h1, h2]
  ring

section LpBound

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

/-- Node budget `BE(a_j) + v_j BO` of the Gaussian tilt estimates at node `j`. -/
def approxKLNodeBudget (vp ah : ℝ) (J : ℕ) (c0 C0 rate D p L : ℝ) (j : Fin (J + 2)) : ℝ :=
  mixedTimeEvenBudget c0 C0 rate D p (approxKLPrecision vp ah J j) L +
    approxKLScale vp J j * mixedTimeOddBudget rate p L

/-- The replica error budget: `(v₊-1)(Σ_j w_j B_j + B_0) + (v₊-1)² tb + (v₊²-1)L/2`
(`≲ hL + h²d₂` in the schedule). -/
def approxKLReplicaBudget (vp ah : ℝ) (J : ℕ) (c0 C0 rate D p L : ℝ) : ℝ :=
  (vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j * approxKLNodeBudget vp ah J c0 C0 rate D p L j +
      approxKLNodeBudget vp ah J c0 C0 rate D p L 0) +
    ((vp - 1) ^ 2 * mixedTimeTraceBudget c0 C0 D + (vp ^ 2 - 1) / 2 * L)

theorem approxKLNodeBudget_nonneg (vp ah : ℝ) (hvp : 1 ≤ vp) (J : ℕ) (c0 C0 rate D p L : ℝ)
    (hL : 1 ≤ L) (hp : 0 ≤ p) (hah : 0 ≤ ah) (j : Fin (J + 2)) :
    0 ≤ approxKLNodeBudget vp ah J c0 C0 rate D p L j := by
  unfold approxKLNodeBudget mixedTimeEvenBudget mixedTimeOddBudget approxKLPrecision
  have := one_le_approxKLScale hvp J j
  positivity

/-- The error of the exact-score replica relative to the target decomposes into a Gaussian
fluctuation and a deterministic remainder. -/
theorem approxKLExactReplica_sub_target (s vp ah : ℝ) (hvp : 1 ≤ vp) (hah : 0 < ah) (J : ℕ)
    (z cache : E) (G : Fin (J + 2) → E) :
    approxKLExactReplica prior s vp ah J z cache G - approxKLTarget prior s vp J z cache =
      (vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j *
          (exactMixedTimeComponent prior s z cache (approxKLScale vp J j)
              (approxKLPrecision vp ah J j) (G j) -
            mixedTimeLeadingComponent prior s z cache (approxKLScale vp J j)) -
        (exactMixedTimeComponent prior s z cache (approxKLScale vp J 0)
              (approxKLPrecision vp ah J 0) (G 0) -
          mixedTimeLeadingComponent prior s z cache (approxKLScale vp J 0))) +
      ∑ j : Fin (J + 2), approxKLWeight J j *
        ((vp - 1) * (mixedTimeLeadingComponent prior s z cache (approxKLScale vp J j) -
            mixedTimeLeadingComponent prior s z cache (approxKLScale vp J 0)) -
          approxKLScalar prior s vp J z cache j) := by
  have hw := approxKLWeight_sum_fin J
  have hnode (j : Fin (J + 2)) : approxKLNodeComponent vp ah J z cache G
      (fun j => approxKLProbe (Channel.posteriorMean prior) s vp ah J z cache j (G j))
      (fun j => approxKLProbe (Channel.posteriorMean prior) s vp ah J z cache j (-G j)) j =
      exactMixedTimeComponent prior s z cache (approxKLScale vp J j)
        (approxKLPrecision vp ah J j) (G j) :=
    approxKLNodeComponent_exact prior s vp ah hvp hah J z cache G j
  unfold approxKLExactReplica approxKLFieldReplica approxKLReplica approxKLTarget
  simp only [hnode]
  exact approxKL_sum_identity (fun j => approxKLWeight J j)
    (fun j => exactMixedTimeComponent prior s z cache (approxKLScale vp J j)
      (approxKLPrecision vp ah J j) (G j))
    (fun j => mixedTimeLeadingComponent prior s z cache (approxKLScale vp J j))
    (fun j => approxKLScalar prior s vp J z cache j) 0 (vp - 1) hw

omit [Fintype ι] in
private theorem approxKL_Lp_one_le {p : ℝ} (hp : 2 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)

/-- The remainder at node `j`: bounded by `(v₊-1)² tb + (v₊²-1)L/2` under the moment conditions at
`j` and `0`. -/
theorem approxKLRemainder_node_le (s vp : ℝ) (J : ℕ) (z cache : E) (c0 C0 D L : ℝ)
    (hvp : 1 ≤ vp) (hvp2 : vp ≤ 2) (hc0 : 0 < c0) (hD : 1 ≤ D) (hK0 : 1 ≤ C0 * D) (hLD : L ≤ D)
    (hm : ∀ j : Fin (J + 2), mixedTimeMomentConditions prior s z cache (approxKLScale vp J j) c0 C0 D L)
    (j : Fin (J + 2)) :
    |(vp - 1) * (mixedTimeLeadingComponent prior s z cache (approxKLScale vp J j) -
            mixedTimeLeadingComponent prior s z cache (approxKLScale vp J 0)) -
          approxKLScalar prior s vp J z cache j| ≤
      (vp - 1) ^ 2 * mixedTimeTraceBudget c0 C0 D + (vp ^ 2 - 1) / 2 * L := by
  have hv1 := fun j : Fin (J + 2) => one_le_approxKLScale hvp J j
  have hv2 := fun j : Fin (J + 2) => (approxKLScale_le hvp J j).trans hvp2
  have htr := fun j : Fin (J + 2) => trace_mixedTime_le_from_moments prior s z cache
    (approxKLScale vp J j) c0 C0 D L (hv1 j) (hv2 j) hc0 hD hK0 hLD (hm j)
  have h0 : approxKLScale vp J 0 = 1 := approxKLScale_zero vp J
  have key := approxKLRemainder_le vp (approxKLScale vp J j)
    ⟪z - cache, mixedTimeMeanOffset prior s z cache (approxKLScale vp J 0)⟫
    ⟪z - cache, mixedTimeMeanOffset prior s z cache (approxKLScale vp J j)⟫
    (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J 0)))
    (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J j)))
    (‖mixedTimeMeanOffset prior s z cache (approxKLScale vp J 0)‖ ^ 2)
    (‖mixedTimeMeanOffset prior s z cache (approxKLScale vp J j)‖ ^ 2)
    (mixedTimeTraceBudget c0 C0 D) L hvp (hv1 j) (approxKLScale_le hvp J j)
    (htr 0).1 (htr j).1 (htr 0).2 (htr j).2 (sq_nonneg _) (sq_nonneg _)
    (hm 0).1 (hm j).1
  have hexp : (vp - 1) * (mixedTimeLeadingComponent prior s z cache (approxKLScale vp J j) -
            mixedTimeLeadingComponent prior s z cache (approxKLScale vp J 0)) -
          approxKLScalar prior s vp J z cache j =
      (vp - 1) * ((⟪z - cache, mixedTimeMeanOffset prior s z cache (approxKLScale vp J j)⟫ -
            approxKLScale vp J j *
              Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J j))) -
          (⟪z - cache, mixedTimeMeanOffset prior s z cache (approxKLScale vp J 0)⟫ -
            1 * Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J 0)))) -
        ((vp - 1) * (⟪z - cache, mixedTimeMeanOffset prior s z cache (approxKLScale vp J j)⟫ -
            ⟪z - cache, mixedTimeMeanOffset prior s z cache (approxKLScale vp J 0)⟫) -
          (vp ^ 2 - 1) / 2 *
            ((Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J j)) +
                ‖mixedTimeMeanOffset prior s z cache (approxKLScale vp J j)‖ ^ 2) -
              (Matrix.trace (mixedTimeCovarianceMatrix prior s z cache (approxKLScale vp J 0)) +
                ‖mixedTimeMeanOffset prior s z cache (approxKLScale vp J 0)‖ ^ 2))) := by
    unfold approxKLScalar mixedTimeLeadingComponent cachedResidual
    rw [inner_sub_right]
    have : approxKLScale vp J 0 = 1 := h0
    rw [this]
  rw [hexp]
  exact key

/-- `eq:kl-replica-error`: the `L^p` error of the exact-score replica relative to `S*_KL`,
under the product Gaussian law of the array `(G_j)_{j=0}^{J+1}`. -/
theorem approxKLReplicaError_memLp_bound (s vp ah p c0 C0 rate D L : ℝ) (J : ℕ) (z cache : E)
    (hvp : 1 ≤ vp) (hvp2 : vp ≤ 2) (hah : 0 < ah) (hp : 2 ≤ p) (hc0 : 0 < c0) (hD : 1 ≤ D)
    (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hm : ∀ j : Fin (J + 2), mixedTimeMomentConditions prior s z cache (approxKLScale vp J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision vp ah J j * p ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate)) :
    MemLp (fun G : Fin (J + 2) → E => approxKLExactReplica prior s vp ah J z cache G -
        approxKLTarget prior s vp J z cache) (ENNReal.ofReal p)
      (Measure.pi fun _ : Fin (J + 2) => γ) ∧
    eLpNorm (fun G : Fin (J + 2) → E => approxKLExactReplica prior s vp ah J z cache G -
        approxKLTarget prior s vp J z cache) (ENNReal.ofReal p)
      (Measure.pi fun _ : Fin (J + 2) => γ) ≤
      ENNReal.ofReal (approxKLReplicaBudget vp ah J c0 C0 rate D p L) := by
  have hv1 := fun j : Fin (J + 2) => one_le_approxKLScale hvp J j
  have hv2 := fun j : Fin (J + 2) => (approxKLScale_le hvp J j).trans hvp2
  have hw0 := approxKLWeight_nonneg J
  have hwsum := approxKLWeight_sum_fin J
  have hp1 := approxKL_Lp_one_le hp
  -- node errors under the Gaussian
  let e : Fin (J + 2) → E → ℝ := fun j g =>
    exactMixedTimeComponent prior s z cache (approxKLScale vp J j) (approxKLPrecision vp ah J j) g -
      mixedTimeLeadingComponent prior s z cache (approxKLScale vp J j)
  have hnode (j : Fin (J + 2)) : MemLp (e j) (ENNReal.ofReal p) γ ∧
      eLpNorm (e j) (ENNReal.ofReal p) γ ≤
        ENNReal.ofReal (approxKLNodeBudget vp ah J c0 C0 rate D p L j) := by
    have hj := mixedTimeComponent_memLp_bound prior s z cache (approxKLScale vp J j)
      (approxKLPrecision vp ah J j) p c0 C0 rate D L (hv1 j) (hv2 j)
      (by unfold approxKLPrecision; have := hv1 j; positivity) hp hc0 hD hrate hK0 hL hLD
      (hm j).1 (hm j).2.1 (hm j).2.2.1 (hm j).2.2.2 (hprec j)
    exact hj
  let ew : Fin (J + 2) → (Fin (J + 2) → E) → ℝ := fun j G => e j (G j)
  have hnode' (j : Fin (J + 2)) : MemLp (ew j) (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) ∧
      eLpNorm (ew j) (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) ≤
        ENNReal.ofReal (approxKLNodeBudget vp ah J c0 C0 rate D p L j) := by
    have hmp := measurePreserving_eval (fun _ : Fin (J + 2) => γ) j
    refine ⟨(hnode j).1.comp_measurePreserving hmp, ?_⟩
    rw [show ew j = e j ∘ Function.eval j from rfl,
      eLpNorm_comp_measurePreserving (hnode j).1.aestronglyMeasurable hmp]
    exact (hnode j).2
  -- the Gaussian fluctuation
  let Eps : (Fin (J + 2) → E) → ℝ := fun G =>
    (vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j * ew j G - ew 0 G)
  have hEps_mem : MemLp Eps (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) := by
    have hsum : MemLp (fun G => ∑ j : Fin (J + 2), approxKLWeight J j * ew j G) (ENNReal.ofReal p)
        (Measure.pi fun _ : Fin (J + 2) => γ) :=
      memLp_finsetSum _ (fun j _ => (hnode' j).1.const_mul (approxKLWeight J j))
    exact (hsum.sub (hnode' 0).1).const_mul (vp - 1)
  have hB := fun j : Fin (J + 2) => approxKLNodeBudget_nonneg vp ah hvp J c0 C0 rate D p L hL (by linarith) hah.le j
  have hEps_norm : eLpNorm Eps (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) ≤
      ENNReal.ofReal ((vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j *
          approxKLNodeBudget vp ah J c0 C0 rate D p L j +
        approxKLNodeBudget vp ah J c0 C0 rate D p L 0)) := by
    have hsmul : Eps = (vp - 1) • (fun G : Fin (J + 2) → E =>
        (∑ j : Fin (J + 2), approxKLWeight J j * ew j G) - ew 0 G) := by
      ext G; simp [Eps]
    have hsum_eq : (fun G : Fin (J + 2) → E => ∑ j : Fin (J + 2), approxKLWeight J j * ew j G) =
        ∑ j : Fin (J + 2), (approxKLWeight J j • ew j) := by
      ext G; simp [Finset.sum_apply]
    have h1 : eLpNorm (fun G : Fin (J + 2) → E => ∑ j : Fin (J + 2), approxKLWeight J j * ew j G)
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) ≤
        ENNReal.ofReal (∑ j : Fin (J + 2), approxKLWeight J j *
          approxKLNodeBudget vp ah J c0 C0 rate D p L j) := by
      rw [hsum_eq]
      refine (eLpNorm_sum_le hp1).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun (j : Fin (J + 2)) _ => mul_nonneg (hw0 j) (hB j))]
      apply Finset.sum_le_sum
      intro j _
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal (hw0 j), ENNReal.ofReal_mul (hw0 j)]
      exact mul_le_mul' le_rfl (hnode' j).2
    rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal (by linarith : 0 ≤ vp - 1),
      ENNReal.ofReal_mul (by linarith : 0 ≤ vp - 1)]
    refine mul_le_mul' le_rfl ?_
    have hsub := eLpNorm_sub_le (f := fun G : Fin (J + 2) → E => ∑ j : Fin (J + 2), approxKLWeight J j * ew j G)
      (g := ew 0) (μ := Measure.pi fun _ : Fin (J + 2) => γ) (p := ENNReal.ofReal p) hp1
    have hsub' : eLpNorm (fun G : Fin (J + 2) → E => (∑ j : Fin (J + 2), approxKLWeight J j * ew j G) - ew 0 G)
        (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) ≤
        eLpNorm (fun G : Fin (J + 2) → E => ∑ j : Fin (J + 2), approxKLWeight J j * ew j G)
          (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) +
        eLpNorm (ew 0) (ENNReal.ofReal p) (Measure.pi fun _ : Fin (J + 2) => γ) := hsub
    rw [ENNReal.ofReal_add (Finset.sum_nonneg (fun (j : Fin (J + 2)) _ => mul_nonneg (hw0 j) (hB j))) (hB 0)]
    exact hsub'.trans (add_le_add h1 (hnode' 0).2)
  -- deterministic remainder
  let R : Fin (J + 2) → ℝ := fun j =>
    (vp - 1) * (mixedTimeLeadingComponent prior s z cache (approxKLScale vp J j) -
            mixedTimeLeadingComponent prior s z cache (approxKLScale vp J 0)) -
          approxKLScalar prior s vp J z cache j
  let Rem : ℝ := ∑ j : Fin (J + 2), approxKLWeight J j * R j
  have hR := fun j : Fin (J + 2) => approxKLRemainder_node_le prior s vp J z cache c0 C0 D L hvp hvp2 hc0 hD hK0 hLD hm j
  have hRem : |Rem| ≤ (vp - 1) ^ 2 * mixedTimeTraceBudget c0 C0 D + (vp ^ 2 - 1) / 2 * L := by
    calc |Rem| ≤ ∑ j : Fin (J + 2), |approxKLWeight J j * R j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (J + 2), approxKLWeight J j *
          ((vp - 1) ^ 2 * mixedTimeTraceBudget c0 C0 D + (vp ^ 2 - 1) / 2 * L) := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, abs_of_nonneg (hw0 j)]
        exact mul_le_mul_of_nonneg_left (hR j) (hw0 j)
      _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]
  have heq : (fun G : Fin (J + 2) → E => approxKLExactReplica prior s vp ah J z cache G -
        approxKLTarget prior s vp J z cache) = fun G => Eps G + Rem := by
    funext G
    exact approxKLExactReplica_sub_target prior s vp ah hvp hah J z cache G
  rw [heq]
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (show 0 < p by linarith)).ne'
  refine ⟨hEps_mem.add (memLp_const Rem), ?_⟩
  refine (eLpNorm_add_le hp1).trans ?_
  rw [eLpNorm_const Rem hp0 (IsProbabilityMeasure.ne_zero _), measure_univ, ENNReal.one_rpow, mul_one,
    Real.enorm_eq_ofReal_abs]
  unfold approxKLReplicaBudget
  rw [ENNReal.ofReal_add (by
    have h1 := hB 0
    have h2 : 0 ≤ ∑ j : Fin (J + 2), approxKLWeight J j * approxKLNodeBudget vp ah J c0 C0 rate D p L j :=
      Finset.sum_nonneg (fun (j : Fin (J + 2)) _ => mul_nonneg (hw0 j) (hB j))
    have h3 : 0 ≤ vp - 1 := by linarith
    positivity) ((abs_nonneg Rem).trans hRem)]
  exact add_le_add hEps_norm (ENNReal.ofReal_le_ofReal hRem)

omit [Fintype ι] in
/-- Chebyshev at `L²`. -/
theorem approxKL_chebyshev {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (B δ : ℝ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hX : eLpNorm X 2 P ≤ ENNReal.ofReal B) :
    P {ω | δ < |X ω|} ≤ ENNReal.ofReal (B ^ 2 / δ ^ 2) := by
  have h := mul_meas_ge_le_pow_eLpNorm' P (p := 2) (by norm_num) (by simp) (f := X) (ENNReal.ofReal δ)
  simp only [ENNReal.toReal_ofNat] at h
  have hsub : {ω | δ < |X ω|} ⊆ {ω | ENNReal.ofReal δ ≤ ‖X ω‖ₑ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hω.le
  have hδ2 : (ENNReal.ofReal δ) ^ (2 : ℝ) = ENNReal.ofReal (δ ^ 2) := by
    rw [ENNReal.ofReal_pow hδ.le]; norm_cast
  have hB2 : (ENNReal.ofReal B) ^ (2 : ℝ) = ENNReal.ofReal (B ^ 2) := by
    rw [ENNReal.ofReal_pow hB]; norm_cast
  rw [hδ2] at h
  have h2 : ENNReal.ofReal (δ ^ 2) * P {ω | δ < |X ω|} ≤ ENNReal.ofReal (B ^ 2) := by
    calc _ ≤ ENNReal.ofReal (δ ^ 2) * P {ω | ENNReal.ofReal δ ≤ ‖X ω‖ₑ} := by gcongr
      _ ≤ eLpNorm X 2 P ^ (2 : ℝ) := h
      _ ≤ (ENNReal.ofReal B) ^ (2 : ℝ) := by gcongr
      _ = _ := hB2
  have hpos : 0 < δ ^ 2 := by positivity
  rw [ENNReal.ofReal_div_of_pos hpos]
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hpos).ne') (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm]; exact h2

omit [Fintype ι] in
/-- Hoeffding tail for the number of bad replicas: independent `[0,1]`-valued indicators with
means at most `1/8` have sum at least `n/2` with probability at most `exp(-9n/32)`. -/
theorem approxKL_binomial_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n : ℕ} (X : Fin n → Ω → ℝ) (hind : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1) (hmean : ∀ i, ∫ ω, X i ω ∂P ≤ 1 / 8) :
    P {ω | (n : ℝ) / 2 ≤ ∑ i, X i ω} ≤ ENNReal.ofReal (Real.exp (-(9 * n / 32))) := by
  set m : Fin n → ℝ := fun i => ∫ ω, X i ω ∂P with hmdef
  let Y : Fin n → Ω → ℝ := fun i ω => X i ω - m i
  have hY : iIndepFun Y P := hind.comp (fun i x => x - m i) (fun i => measurable_id.sub_const _)
  have hsub : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P :=
    fun i _ => hasSubgaussianMGF_of_mem_Icc (hm i) (hb i)
  have hε : (0 : ℝ) ≤ 3 * n / 8 := by positivity
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY (c := fun _ => (‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
    (s := Finset.univ) hsub hε
  have hsum : (2 * ((∑ i : Fin n, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) = n / 2 := by
    simp
    ring
  rw [hsum] at h
  have hexp : -(3 * (n : ℝ) / 8) ^ 2 / ((n : ℝ) / 2) ≤ -(9 * n / 32) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      apply le_of_eq
      field_simp
      ring
  have hincl : {ω | (n : ℝ) / 2 ≤ ∑ i, X i ω} ⊆ {ω | 3 * (n : ℝ) / 8 ≤ ∑ i ∈ Finset.univ, Y i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hm8 : ∑ i : Fin n, m i ≤ n / 8 := by
      calc _ ≤ ∑ _i : Fin n, (1 / 8 : ℝ) := Finset.sum_le_sum (fun i _ => hmean i)
        _ = n / 8 := by simp; ring
    have : ∑ i ∈ Finset.univ, Y i ω = ∑ i, X i ω - ∑ i, m i := by
      simp only [Y, Finset.sum_sub_distrib]
    rw [this]
    linarith
  calc P {ω | (n : ℝ) / 2 ≤ ∑ i, X i ω} ≤ P {ω | 3 * (n : ℝ) / 8 ≤ ∑ i ∈ Finset.univ, Y i ω} := measure_mono hincl
    _ = ENNReal.ofReal (P.real {ω | 3 * (n : ℝ) / 8 ≤ ∑ i ∈ Finset.univ, Y i ω}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (Real.exp (-(9 * n / 32))) :=
      ENNReal.ofReal_le_ofReal (h.trans (Real.exp_le_exp.mpr hexp))

omit [Fintype ι] in
/-- The median of `Jc` independent replicas, each within `δ` of `T` except with probability at most
`1/8`, is within `δ` of `T` except with probability at most `exp(-9 Jc/32)`. -/
theorem approxKL_median_close_except {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (f : Ξ → ℝ) (T δ : ℝ) (Jc : ℕ) (hf : AEMeasurable f μ)
    (hbad : μ {ξ | δ < |f ξ - T|} ≤ ENNReal.ofReal (1 / 8)) :
    (Measure.pi fun _ : Fin Jc => μ)
      {Gs | δ < |approxKLMedian (fun i => f (Gs i)) - T|} ≤
      ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
  classical
  let A : Set Ξ := {ξ | δ < |f ξ - T|}
  have hA : NullMeasurableSet A μ :=
    nullMeasurableSet_lt aemeasurable_const (continuous_abs.measurable.comp_aemeasurable (hf.sub_const T))
  let φ : Ξ → ℝ := A.indicator 1
  have hφ : AEMeasurable φ μ := aemeasurable_const.indicator₀ hA
  let X : Fin Jc → (Fin Jc → Ξ) → ℝ := fun i Gs => φ (Gs i)
  have hind : iIndepFun X (Measure.pi fun _ : Fin Jc => μ) :=
    iIndepFun_pi (μ := fun _ : Fin Jc => μ) (X := fun _ => φ) (fun _ => hφ)
  have hmeasX : ∀ i, AEMeasurable (X i) (Measure.pi fun _ : Fin Jc => μ) := fun i =>
    hφ.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hb : ∀ i, ∀ᵐ Gs ∂(Measure.pi fun _ : Fin Jc => μ), X i Gs ∈ Set.Icc (0 : ℝ) 1 := by
    intro i
    refine Filter.Eventually.of_forall (fun Gs => ?_)
    simp only [X, φ, Set.indicator, Pi.one_apply]
    split_ifs <;> simp
  have hmean : ∀ i, ∫ Gs, X i Gs ∂(Measure.pi fun _ : Fin Jc => μ) ≤ 1 / 8 := by
    intro i
    have hmp := measurePreserving_eval (fun _ : Fin Jc => μ) i
    have h1 : ∫ Gs, X i Gs ∂(Measure.pi fun _ : Fin Jc => μ) = ∫ ξ, φ ξ ∂μ := by
      have h := (integral_map (μ := Measure.pi fun _ : Fin Jc => μ) (measurable_pi_apply i).aemeasurable
        (φ := Function.eval i) (f := φ) (by rw [hmp.map_eq]; exact hφ.aestronglyMeasurable)).symm
      rw [hmp.map_eq] at h
      exact h
    have h2 : ∫ ξ, φ ξ ∂μ = μ.real A := by
      change ∫ ξ, A.indicator (1 : Ξ → ℝ) ξ ∂μ = _
      rw [integral_indicator₀ hA]
      simp only [Pi.one_apply]
      rw [setIntegral_const]
      simp
    rw [h1, h2, measureReal_def]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad
    rw [ENNReal.toReal_ofReal (by norm_num)] at this
    exact this
  have hbin := approxKL_binomial_tail (Measure.pi fun _ : Fin Jc => μ) X hind hmeasX hb hmean
  refine le_trans (measure_mono ?_) hbin
  intro Gs hGs
  simp only [Set.mem_ofPred_eq] at hGs ⊢
  have hcard := approxKLMedian_bad_card (fun i => f (Gs i)) (lo := T - δ) (hi := T + δ) (by
    rintro ⟨h1, h2⟩
    rw [lt_abs] at hGs
    rcases hGs with h | h <;> linarith)
  have hsumX : ∑ i, X i Gs = ((Finset.univ.filter fun i => f (Gs i) ∉ Set.Icc (T - δ) (T + δ)).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have hiff : (δ < |f (Gs i) - T|) ↔ f (Gs i) ∉ Set.Icc (T - δ) (T + δ) := by
      rw [Set.mem_Icc, lt_abs]
      constructor
      · rintro (h | h) ⟨h1, h2⟩ <;> linarith
      · intro h
        by_contra hcon
        push Not at hcon
        exact h ⟨by linarith [hcon.1, hcon.2], by linarith [hcon.1, hcon.2]⟩
    by_cases hh : f (Gs i) ∈ Set.Icc (T - δ) (T + δ)
    · have hn : ¬ (δ < |f (Gs i) - T|) := fun h => (hiff.mp h) hh
      simp [X, φ, A, Set.indicator, hh, hn]
    · have hn : δ < |f (Gs i) - T| := hiff.mpr hh
      simp [X, φ, A, Set.indicator, hh, hn]
  rw [hsumX]
  have : (Jc : ℝ) ≤ 2 * ((Finset.univ.filter fun i => f (Gs i) ∉ Set.Icc (T - δ) (T + δ)).card : ℝ) := by
    exact_mod_cast hcard
  linarith

theorem approxKLReplicaBudget_nonneg (vp ah : ℝ) (hvp : 1 ≤ vp) (J : ℕ) (c0 C0 rate D p L : ℝ)
    (hc0 : 0 < c0) (hD : 1 ≤ D) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hp : 0 ≤ p) (hah : 0 ≤ ah) :
    0 ≤ approxKLReplicaBudget vp ah J c0 C0 rate D p L := by
  have hB := fun j : Fin (J + 2) => approxKLNodeBudget_nonneg vp ah hvp J c0 C0 rate D p L hL hp hah j
  have hw0 := approxKLWeight_nonneg J
  have hC0 : 0 ≤ C0 := by
    by_contra h
    push Not at h
    nlinarith
  have h2 : 0 ≤ ∑ j : Fin (J + 2), approxKLWeight J j * approxKLNodeBudget vp ah J c0 C0 rate D p L j :=
    Finset.sum_nonneg (fun (j : Fin (J + 2)) _ => mul_nonneg (hw0 j) (hB j))
  unfold approxKLReplicaBudget mixedTimeTraceBudget
  have h3 : 0 ≤ vp - 1 := by linarith
  have h4 : 0 ≤ vp ^ 2 - 1 := by nlinarith
  have h5 := hB 0
  have hD0 : 0 ≤ D := by linarith
  positivity

/-- **`lem:forward-kl-test` (probabilistic part).** Under the forward moment conditions at the
quadrature nodes (`mixedTimeMomentConditions` with constant `L`) and the precision condition, if the
replica budget (`≲ hL + h²d₂`) satisfies `8 B² ≤ δ²`, then the median of the `J_cov` independent exact-score
replicas is within `δ` of `S*_KL` except with probability at most `exp(-9 J_cov/32)`. -/
theorem approxKLExactStatistic_close_except (s vp ah c0 C0 rate D L δ : ℝ) (J Jc : ℕ) (z cache : E)
    (hvp : 1 ≤ vp) (hvp2 : vp ≤ 2) (hah : 0 < ah) (hc0 : 0 < c0) (hD : 1 ≤ D)
    (hrate : 0 ≤ rate) (hK0 : 1 ≤ C0 * D) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hm : ∀ j : Fin (J + 2), mixedTimeMomentConditions prior s z cache (approxKLScale vp J j) c0 C0 D L)
    (hprec : ∀ j : Fin (J + 2), approxKLPrecision vp ah J j * 2 ^ 2 * D ≤
      Posterior.conditioningPrecisionThreshold (c0 / 2)
        (Posterior.conditioningRadiusCoefficient (c0 / 2) (C0 + c0) rate))
    (hδ : 0 < δ)
    (hB : 8 * (approxKLReplicaBudget vp ah J c0 C0 rate D 2 L) ^ 2 ≤ δ ^ 2) :
    (Measure.pi fun _ : Fin Jc => Measure.pi fun _ : Fin (J + 2) => γ)
      {Gs | δ < |approxKLExactStatistic prior s vp ah J Jc z cache Gs -
        approxKLTarget prior s vp J z cache|} ≤
      ENNReal.ofReal (Real.exp (-(9 * Jc / 32))) := by
  have hbound := approxKLReplicaError_memLp_bound prior s vp ah 2 c0 C0 rate D L J z cache hvp hvp2 hah
    (le_refl _) hc0 hD hrate hK0 hL hLD hm hprec
  have h2 : (ENNReal.ofReal 2 : ENNReal) = 2 := by simp
  rw [h2] at hbound
  have hB0 := approxKLReplicaBudget_nonneg vp ah hvp J c0 C0 rate D 2 L hc0 hD hK0 hL (by norm_num) hah.le
  have hcheb := approxKL_chebyshev (Measure.pi fun _ : Fin (J + 2) => γ)
    (fun G => approxKLExactReplica prior s vp ah J z cache G - approxKLTarget prior s vp J z cache)
    (approxKLReplicaBudget vp ah J c0 C0 rate D 2 L) δ hδ hB0 hbound.2
  have hbad : (Measure.pi fun _ : Fin (J + 2) => γ)
      {G | δ < |approxKLExactReplica prior s vp ah J z cache G - approxKLTarget prior s vp J z cache|} ≤
      ENNReal.ofReal (1 / 8) := by
    refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hf : AEMeasurable (fun G => approxKLExactReplica prior s vp ah J z cache G)
      (Measure.pi fun _ : Fin (J + 2) => γ) := by
    have := hbound.1.aestronglyMeasurable.aemeasurable.add_const (approxKLTarget prior s vp J z cache)
    simpa using this
  exact approxKL_median_close_except (Measure.pi fun _ : Fin (J + 2) => γ)
    (fun G => approxKLExactReplica prior s vp ah J z cache G) (approxKLTarget prior s vp J z cache) δ Jc hf hbad

/-- Replica-wise score errors of size at most `ε` move the median by at most `ε`. -/
theorem approxKLFieldStatistic_sub_exact_le (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → E → E) (s vp ah ε : ℝ) (J Jc : ℕ) (z cache : E)
    (G : Fin Jc → Fin (J + 2) → E) (hJc : 0 < Jc)
    (h : ∀ i, |approxKLFieldReplica field s vp ah J z cache (G i) -
      approxKLExactReplica prior s vp ah J z cache (G i)| ≤ ε) :
    |approxKLFieldStatistic field s vp ah J Jc z cache G -
      approxKLExactStatistic prior s vp ah J Jc z cache G| ≤ ε :=
  approxKLMedian_sub_le _ _ hJc h

/-- If the exact median is within `δ` of the target and every replica's score error is at most `ε`,
the computed statistic is within `δ + ε` of the target. -/
theorem approxKLFieldStatistic_close_target (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (field : ℝ → E → E) (s vp ah ε δ : ℝ) (J Jc : ℕ) (z cache : E)
    (G : Fin Jc → Fin (J + 2) → E) (hJc : 0 < Jc)
    (h : ∀ i, |approxKLFieldReplica field s vp ah J z cache (G i) -
      approxKLExactReplica prior s vp ah J z cache (G i)| ≤ ε)
    (hδ : |approxKLExactStatistic prior s vp ah J Jc z cache G - approxKLTarget prior s vp J z cache| ≤ δ) :
    |approxKLFieldStatistic field s vp ah J Jc z cache G - approxKLTarget prior s vp J z cache| ≤ δ + ε := by
  have h1 := approxKLFieldStatistic_sub_exact_le prior field s vp ah ε J Jc z cache G hJc h
  calc _ = |(approxKLFieldStatistic field s vp ah J Jc z cache G -
        approxKLExactStatistic prior s vp ah J Jc z cache G) +
        (approxKLExactStatistic prior s vp ah J Jc z cache G - approxKLTarget prior s vp J z cache)| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 hδ) |>.trans_eq (by ring)

end LpBound

end SqrtDiffusion.Tests
