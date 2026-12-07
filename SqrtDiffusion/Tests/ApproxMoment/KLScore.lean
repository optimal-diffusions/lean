import SqrtDiffusion.Tests.ApproxMoment.KLTest
import SqrtDiffusion.Tests.MixedTimeQueryDomination
import SqrtDiffusion.Tests.MixedTimeScoreAssembly

/-! # Score error of the forward KL test (main_upper_v3, `lem:forward-kl-score`)

For one replica, the computed statistic and its exact-score counterpart differ by
`(v₊ - 1)(Σ_j w_j (P_j⁺ + P_j⁻)/(2√a_j) - (P_0⁺ + P_0⁻)/(2√a_0))`, where
`P_j^± = ⟪Ψ_j^±, e(x_j^±)⟩` is the scalar projection of the score error at the query point `x_j^±`
onto the bridge vector `Ψ_j^±`. The joint law of the nominal point and the query is dominated by the
localization coupling, so each `E[(P_j^±)² 1_G] ≲ ε²`, and weighted Cauchy-Schwarz with `Σ_j w_j = 1`
gives `E[(Ŝ_{KL,i} - S_{KL,i})² 1_G] ≲ (v₊ - 1)² ε²/a_h`.

Section A: node-indexed projection bound (generalizes `mixedTimeHistoryProjection_integrable_bound`).
Section B: the replica error identity and the pointwise/integral bounds.
Section C: retained histories and a fresh antithetic array.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace ENNReal

namespace SqrtDiffusion.Tests

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian E

/-! ### A. One signed query at a node of scale `w` and precision `a` -/

section SignedNode

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The actual query `x^± = mixedTimeQuery z cache w a (±G)` along a history. -/
def klQuery (w a : ℝ) (z cache : Ω → E) (d : Ω → E) (ω : Ω) : E :=
  mixedTimeQuery (z ω) (cache ω) w a (d ω)

/-- The displacement `z_j - \bar z_j` of the computed nominal point from its exact-score counterpart. -/
def klDisplacement (w : ℝ) (z cache barX : Ω → E) (ω : Ω) : E :=
  cachedEulerPoint (z ω) (cache ω) w - barX ω

/-- The score error at a query of scale `w` and precision `a`. -/
def klScoreError (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s w a : ℝ) (x : E) : E :=
  field (s + Real.log (mixedTimeQueryScale w a)) x -
    Channel.posteriorMean prior (s + Real.log (mixedTimeQueryScale w a)) x

/-- The scalar projection `P^± = ⟪Ψ^±, e(x^±)⟩`. -/
def klProjection (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s w a : ℝ) (z cache : Ω → E) (d : Ω → E) (ω : Ω) : ℝ :=
  mixedTimeScoreProjection prior field s (z ω) (cache ω) w a (d ω)

lemma measurable_klQuery (w a : ℝ) (z cache : Ω → E) (d : Ω → E) (hz : Measurable z)
    (hc : Measurable cache) (hd : Measurable d) : Measurable (klQuery w a z cache d) := by
  unfold klQuery mixedTimeQuery cachedEulerPoint
  exact (((hz.add (hc.const_smul (w - 1))).const_smul w).add (hc.const_smul a) |>.add
    (hd.const_smul (Real.sqrt a))).const_smul (mixedTimeQueryScale w a)⁻¹

lemma measurable_klDisplacement (w : ℝ) (z cache barX : Ω → E) (hz : Measurable z)
    (hc : Measurable cache) (hb : Measurable barX) : Measurable (klDisplacement w z cache barX) := by
  unfold klDisplacement cachedEulerPoint
  exact (hz.add (hc.const_smul (w - 1))).sub hb

/-- Each signed score projection is controlled by its own joint-law premise
(node-indexed version of `mixedTimeHistoryProjection_integrable_bound`). -/
theorem klProjection_integrable_bound (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (μ : Measure Ω) (s w a Cdom Bδ ε : ℝ)
    (hw : 0 < w) (ha : 0 < a) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ)
    (z cache barX d : Ω → E)
    (hz : Measurable z) (hc : Measurable cache) (hd : Measurable d) (hb : Measurable barX)
    (he : Measurable (klScoreError prior field s w a))
    (hL2 : MemLp (klScoreError prior field s w a) 2
      (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale w a))))
    (herror : ∫ x, ‖klScoreError prior field s w a x‖ ^ 2
      ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale w a)) ≤ ε ^ 2)
    (hdom : μ.map (fun ω => (barX ω, klQuery w a z cache d ω)) ≤
      ENNReal.ofReal Cdom • Oracle.localizationCoupling prior (s + Real.log w) (a / w ^ 2))
    (hmargin : ∀ᵐ ω ∂μ, ‖Oracle.bridgeDisplacement (a / w ^ 2)
      (klDisplacement w z cache barX) ω‖ ^ 2 ≤ Bδ) :
    Integrable (fun ω => klProjection prior field s w a z cache d ω ^ 2) μ ∧
      ∫ ω, klProjection prior field s w a z cache d ω ^ 2 ∂μ ≤ 2 * Cdom * (1 + Bδ) * ε ^ 2 := by
  have hQ := measurable_klQuery w a z cache d hz hc hd
  have hΔ := measurable_klDisplacement w z cache barX hz hc hb
  have ht := mixedTimeQuery_time s hw ha
  have hL2' : MemLp (klScoreError prior field s w a) 2
      (Channel.outputLaw prior ((s + Real.log w) + Real.log (Oracle.queryScale (a / w ^ 2)))) := by
    rw [← ht]
    exact hL2
  have herror' : (∫ x, ‖klScoreError prior field s w a x‖ ^ 2
      ∂Channel.outputLaw prior ((s + Real.log w) + Real.log (Oracle.queryScale (a / w ^ 2)))) ≤ ε ^ 2 := by
    rw [← ht]
    exact herror
  have hbound := Oracle.shiftedBridgeProjection_sq_integrable_bound prior μ (s + Real.log w)
    (a / w ^ 2) Cdom Bδ ε (div_pos ha (sq_pos_of_pos hw)) hC hB
    barX (klQuery w a z cache d) (klDisplacement w z cache barX) hb hQ hΔ
    (klScoreError prior field s w a) he hdom hmargin hL2' herror'
  have heq : Oracle.shiftedBridgeProjection (a / w ^ 2) barX (klQuery w a z cache d)
      (klDisplacement w z cache barX) (klScoreError prior field s w a) =
      klProjection prior field s w a z cache d := by
    funext ω
    unfold Oracle.shiftedBridgeProjection
    rw [Oracle.shiftedLocalizationBridge_scaled_source w a hw ha]
    have hn : barX ω + klDisplacement w z cache barX ω = cachedEulerPoint (z ω) (cache ω) w := by
      dsimp [klDisplacement]
      module
    rw [hn]
    rfl
  simpa only [heq] using hbound

lemma measurable_klProjection (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s w a : ℝ) (z cache : Ω → E) (d : Ω → E) (hz : Measurable z)
    (hc : Measurable cache) (hd : Measurable d)
    (he : Measurable (klScoreError prior field s w a)) :
    Measurable (klProjection prior field s w a z cache d) := by
  have hq := measurable_klQuery w a z cache d hz hc hd
  have hbridge : Measurable (fun ω => mixedTimeBridge (z ω) (cache ω) w a (d ω)) := by
    unfold mixedTimeBridge mixedTimeQuery cachedEulerPoint
    exact ((((hz.add (hc.const_smul (w - 1))).const_smul (mixedTimeQueryScale w a)).sub
      (((((hz.add (hc.const_smul (w - 1))).const_smul w).add (hc.const_smul a) |>.add
        (hd.const_smul (Real.sqrt a))).const_smul (mixedTimeQueryScale w a)⁻¹).const_smul w))).const_smul (Real.sqrt a)⁻¹
  exact continuous_inner.measurable.comp (hbridge.prodMk (he.comp hq))

end SignedNode

/-! ### B. The replica error identity and the weighted Cauchy-Schwarz bound -/

/-- The scalar projection `P_j(g)` of the score error at the query of node `j` and direction `g`. -/
def approxKLProjectionAt (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s vp ah : ℝ) (J : ℕ) (z cache : E) (j : Fin (J + 2)) (g : E) : ℝ :=
  mixedTimeScoreProjection prior field s z cache (approxKLScale vp J j)
    (approxKLPrecision vp ah J j) g

/-- The replica error is the weighted sum of the signed projections (antithetic pairs). -/
theorem approxKLFieldReplica_sub_exact (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s vp ah : ℝ) (hvp : 1 ≤ vp) (hah : 0 < ah) (J : ℕ) (z cache : E)
    (G : Fin (J + 2) → E) :
    approxKLFieldReplica field s vp ah J z cache G - approxKLExactReplica prior s vp ah J z cache G =
      (vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j *
          ((approxKLProjectionAt prior field s vp ah J z cache j (G j) +
              approxKLProjectionAt prior field s vp ah J z cache j (-G j)) /
            (2 * Real.sqrt (approxKLPrecision vp ah J j))) -
        (approxKLProjectionAt prior field s vp ah J z cache 0 (G 0) +
            approxKLProjectionAt prior field s vp ah J z cache 0 (-G 0)) /
          (2 * Real.sqrt (approxKLPrecision vp ah J 0))) := by
  have hnode (j : Fin (J + 2)) :
      approxKLNodeComponent vp ah J z cache G
          (fun j => approxKLProbe field s vp ah J z cache j (G j))
          (fun j => approxKLProbe field s vp ah J z cache j (-G j)) j -
        approxKLNodeComponent vp ah J z cache G
          (fun j => approxKLProbe (Channel.posteriorMean prior) s vp ah J z cache j (G j))
          (fun j => approxKLProbe (Channel.posteriorMean prior) s vp ah J z cache j (-G j)) j =
      (approxKLProjectionAt prior field s vp ah J z cache j (G j) +
          approxKLProjectionAt prior field s vp ah J z cache j (-G j)) /
        (2 * Real.sqrt (approxKLPrecision vp ah J j)) := by
    rw [approxKLNodeComponent_field field s vp ah hvp hah J z cache G j,
      approxKLNodeComponent_exact prior s vp ah hvp hah J z cache G j]
    have hv : 0 < approxKLScale vp J j := lt_of_lt_of_le one_pos (one_le_approxKLScale hvp J j)
    have ha : 0 < approxKLPrecision vp ah J j := by unfold approxKLPrecision; positivity
    exact approximateMixedTimeComponent_sub_exact prior field s z cache (G j)
      (approxKLScale vp J j) (approxKLPrecision vp ah J j) ha
  unfold approxKLFieldReplica approxKLExactReplica approxKLFieldReplica approxKLReplica
  rw [← mul_sub]
  congr 1
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun j _ => by rw [← mul_sub, hnode j])
  · exact hnode 0

/-- Weighted Cauchy-Schwarz: the squared replica error is at most `(c²/a_h)` times the weighted sum of
the squared signed projections (`Σ w = 1`, `a_j ≥ a_h`). -/
theorem approxKL_replica_error_sq_le {n : ℕ} (w a Pp Pm : Fin n → ℝ) (ah c : ℝ) (i0 : Fin n)
    (hw0 : ∀ j, 0 ≤ w j) (hw : ∑ j, w j = 1) (hah : 0 < ah) (ha : ∀ j, ah ≤ a j) :
    (c * (∑ j, w j * ((Pp j + Pm j) / (2 * Real.sqrt (a j))) -
        (Pp i0 + Pm i0) / (2 * Real.sqrt (a i0)))) ^ 2 ≤
      c ^ 2 / ah * (∑ j, w j * (Pp j ^ 2 + Pm j ^ 2) + (Pp i0 ^ 2 + Pm i0 ^ 2)) := by
  set Y : Fin n → ℝ := fun j => (Pp j + Pm j) / (2 * Real.sqrt (a j)) with hY
  have haj : ∀ j, 0 < a j := fun j => lt_of_lt_of_le hah (ha j)
  have hY2 : ∀ j, Y j ^ 2 ≤ (Pp j ^ 2 + Pm j ^ 2) / (2 * ah) := by
    intro j
    simp only [hY]
    rw [div_pow, mul_pow, Real.sq_sqrt (haj j).le]
    rw [div_le_div_iff₀ (by have := haj j; positivity) (by positivity)]
    have h1 : (Pp j + Pm j) ^ 2 ≤ 2 * (Pp j ^ 2 + Pm j ^ 2) := by nlinarith [sq_nonneg (Pp j - Pm j)]
    have h2 : 0 ≤ Pp j ^ 2 + Pm j ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (ha j) h2]
  have hcs : (∑ j, w j * Y j) ^ 2 ≤ ∑ j, w j * Y j ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (w j))
      (fun j => Real.sqrt (w j) * Y j)
    have e1 : ∀ j, Real.sqrt (w j) * (Real.sqrt (w j) * Y j) = w j * Y j := by
      intro j; rw [← mul_assoc, Real.mul_self_sqrt (hw0 j)]
    have e2 : ∀ j, Real.sqrt (w j) ^ 2 = w j := fun j => Real.sq_sqrt (hw0 j)
    have e3 : ∀ j, (Real.sqrt (w j) * Y j) ^ 2 = w j * Y j ^ 2 := by
      intro j; rw [mul_pow, e2]
    simp only [e1, e2, e3, hw, one_mul] at this
    exact this
  have hsum : ∑ j, w j * Y j ^ 2 ≤ ∑ j, w j * ((Pp j ^ 2 + Pm j ^ 2) / (2 * ah)) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hY2 j) (hw0 j))
  have hsum' : ∑ j, w j * ((Pp j ^ 2 + Pm j ^ 2) / (2 * ah)) =
      (∑ j, w j * (Pp j ^ 2 + Pm j ^ 2)) / (2 * ah) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hsq : (∑ j, w j * Y j - Y i0) ^ 2 ≤ 2 * (∑ j, w j * Y j) ^ 2 + 2 * Y i0 ^ 2 := by
    nlinarith [sq_nonneg (∑ j, w j * Y j + Y i0)]
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  calc (c * (∑ j, w j * Y j - Y i0)) ^ 2 = c ^ 2 * (∑ j, w j * Y j - Y i0) ^ 2 := by ring
    _ ≤ c ^ 2 * (2 * (∑ j, w j * Y j) ^ 2 + 2 * Y i0 ^ 2) := mul_le_mul_of_nonneg_left hsq hc2
    _ ≤ c ^ 2 * (2 * ((∑ j, w j * (Pp j ^ 2 + Pm j ^ 2)) / (2 * ah)) +
          2 * ((Pp i0 ^ 2 + Pm i0 ^ 2) / (2 * ah))) := by
      apply mul_le_mul_of_nonneg_left _ hc2
      have := hY2 i0
      rw [← hsum'] at *
      nlinarith [hcs, hsum]
    _ = c ^ 2 / ah * (∑ j, w j * (Pp j ^ 2 + Pm j ^ 2) + (Pp i0 ^ 2 + Pm i0 ^ 2)) := by
      field_simp

/-! ### The replica error along a history -/

section Replica

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The direction `+G_j` (`σ = true`) or `-G_j` (`σ = false`) of node `j`. -/
def klDir {n : ℕ} (Gr : Ω → Fin n → E) (j : Fin n) (σ : Bool) (ω : Ω) : E :=
  if σ then Gr ω j else -Gr ω j

lemma measurable_klDir {n : ℕ} (Gr : Ω → Fin n → E) (hG : Measurable Gr) (j : Fin n) (σ : Bool) :
    Measurable (klDir Gr j σ) := by
  have h : Measurable (fun ω => Gr ω j) := (measurable_pi_apply j).comp hG
  cases σ
  · exact h.neg
  · exact h

/-- Replica error `Ŝ_{KL,i} - S_{KL,i}` along a history with array `Gr`. -/
def klReplicaError (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s vp ah : ℝ) (J : ℕ) (z cache : Ω → E) (Gr : Ω → Fin (J + 2) → E) (ω : Ω) : ℝ :=
  approxKLFieldReplica field s vp ah J (z ω) (cache ω) (Gr ω) -
    approxKLExactReplica prior s vp ah J (z ω) (cache ω) (Gr ω)

omit [MeasurableSpace Ω] in
/-- Node-`j` projection along the history: the one of Section A at scale `v_j` and precision `a_j`. -/
lemma klProjection_klDir_eq (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s vp ah : ℝ) (J : ℕ) (z cache : Ω → E) (Gr : Ω → Fin (J + 2) → E)
    (j : Fin (J + 2)) (ω : Ω) :
    klProjection prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j) z cache
        (klDir Gr j true) ω =
      approxKLProjectionAt prior field s vp ah J (z ω) (cache ω) j (Gr ω j) ∧
    klProjection prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j) z cache
        (klDir Gr j false) ω =
      approxKLProjectionAt prior field s vp ah J (z ω) (cache ω) j (-Gr ω j) := by
  constructor <;> rfl

/-- **Integrated replica score error** (`eq:forward-kl-score-error`) from node-wise joint domination:
`E[(Ŝ_{KL,i} - S_{KL,i})²] ≤ 8 C_dom (1+B_δ)(v₊-1)² ε²/a_h`. -/
theorem klReplicaError_integrable_bound (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (μ : Measure Ω) (s vp ah Cdom Bδ ε : ℝ) (J : ℕ)
    (hvp : 1 ≤ vp) (hah : 0 < ah) (hC : 0 ≤ Cdom) (hB : 0 ≤ Bδ)
    (z cache : Ω → E) (Gr : Ω → Fin (J + 2) → E) (barX : Fin (J + 2) → Ω → E)
    (hz : Measurable z) (hc : Measurable cache) (hG : Measurable Gr)
    (hb : ∀ j, Measurable (barX j))
    (he : ∀ j : Fin (J + 2), Measurable (klScoreError prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j)))
    (hL2 : ∀ j : Fin (J + 2), MemLp (klScoreError prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j)) 2
      (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (approxKLScale vp J j)
        (approxKLPrecision vp ah J j)))))
    (herror : ∀ j : Fin (J + 2), ∫ x, ‖klScoreError prior field s (approxKLScale vp J j)
        (approxKLPrecision vp ah J j) x‖ ^ 2
      ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (approxKLScale vp J j)
        (approxKLPrecision vp ah J j))) ≤ ε ^ 2)
    (hdom : ∀ (j : Fin (J + 2)) (σ : Bool), μ.map (fun ω => (barX j ω, klQuery (approxKLScale vp J j)
        (approxKLPrecision vp ah J j) z cache (klDir Gr j σ) ω)) ≤
      ENNReal.ofReal Cdom • Oracle.localizationCoupling prior (s + Real.log (approxKLScale vp J j))
        (approxKLPrecision vp ah J j / approxKLScale vp J j ^ 2))
    (hmargin : ∀ j : Fin (J + 2), ∀ᵐ ω ∂μ, ‖Oracle.bridgeDisplacement
      (approxKLPrecision vp ah J j / approxKLScale vp J j ^ 2)
      (klDisplacement (approxKLScale vp J j) z cache (barX j)) ω‖ ^ 2 ≤ Bδ) :
    Integrable (fun ω => klReplicaError prior field s vp ah J z cache Gr ω ^ 2) μ ∧
      ∫ ω, klReplicaError prior field s vp ah J z cache Gr ω ^ 2 ∂μ ≤
        8 * Cdom * (1 + Bδ) * (vp - 1) ^ 2 * ε ^ 2 / ah := by
  have hv : ∀ j : Fin (J + 2), 0 < approxKLScale vp J j :=
    fun j => lt_of_lt_of_le one_pos (one_le_approxKLScale hvp J j)
  have ha : ∀ j : Fin (J + 2), 0 < approxKLPrecision vp ah J j := by
    intro j; unfold approxKLPrecision; have := hv j; positivity
  let P : Fin (J + 2) → Bool → Ω → ℝ := fun j σ =>
    klProjection prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j) z cache (klDir Gr j σ)
  have hP := fun (j : Fin (J + 2)) (σ : Bool) => klProjection_integrable_bound prior field μ s
    (approxKLScale vp J j) (approxKLPrecision vp ah J j) Cdom Bδ ε (hv j) (ha j) hC hB
    z cache (barX j) (klDir Gr j σ) hz hc (measurable_klDir Gr hG j σ) (hb j) (he j) (hL2 j) (herror j)
    (hdom j σ) (hmargin j)
  have hPm : ∀ (j : Fin (J + 2)) (σ : Bool), Measurable (P j σ) := fun j σ =>
    measurable_klProjection prior field s _ _ z cache (klDir Gr j σ) hz hc (measurable_klDir Gr hG j σ) (he j)
  have hw0 : ∀ j : Fin (J + 2), 0 ≤ approxKLWeight J j := fun j => approxKLWeight_nonneg J j
  have hwsum := approxKLWeight_sum_fin J
  have hpoint (ω : Ω) : klReplicaError prior field s vp ah J z cache Gr ω =
      (vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j *
          ((P j true ω + P j false ω) / (2 * Real.sqrt (approxKLPrecision vp ah J j))) -
        (P 0 true ω + P 0 false ω) / (2 * Real.sqrt (approxKLPrecision vp ah J 0))) := by
    unfold klReplicaError
    rw [approxKLFieldReplica_sub_exact prior field s vp ah hvp hah J (z ω) (cache ω) (Gr ω)]
    rfl
  let S : Ω → ℝ := fun ω => ∑ j : Fin (J + 2), approxKLWeight J j * (P j true ω ^ 2 + P j false ω ^ 2) +
      (P 0 true ω ^ 2 + P 0 false ω ^ 2)
  have hSi : Integrable S μ := by
    refine Integrable.add (integrable_finsetSum _ (fun j _ => ?_)) ?_
    · exact ((hP j true).1.add (hP j false).1).const_mul _
    · exact (hP 0 true).1.add (hP 0 false).1
  have hFm : Measurable (fun ω => klReplicaError prior field s vp ah J z cache Gr ω) := by
    have : (fun ω => klReplicaError prior field s vp ah J z cache Gr ω) = fun ω =>
        (vp - 1) * (∑ j : Fin (J + 2), approxKLWeight J j *
          ((P j true ω + P j false ω) / (2 * Real.sqrt (approxKLPrecision vp ah J j))) -
        (P 0 true ω + P 0 false ω) / (2 * Real.sqrt (approxKLPrecision vp ah J 0))) := funext hpoint
    rw [this]
    refine Measurable.const_mul (Measurable.sub (Finset.measurable_sum _ (fun j _ => ?_)) ?_) _
    · exact Measurable.const_mul (((hPm j true).add (hPm j false)).div_const _) _
    · exact ((hPm 0 true).add (hPm 0 false)).div_const _
  have hsq (ω : Ω) : klReplicaError prior field s vp ah J z cache Gr ω ^ 2 ≤ (vp - 1) ^ 2 / ah * S ω := by
    rw [hpoint ω]
    exact approxKL_replica_error_sq_le (fun j : Fin (J + 2) => approxKLWeight J j)
      (fun j => approxKLPrecision vp ah J j) (fun j => P j true ω) (fun j => P j false ω) ah (vp - 1) 0
      hw0 hwsum hah (fun j => approxKLPrecision_ge hvp hah.le J j)
  have hi : Integrable (fun ω => klReplicaError prior field s vp ah J z cache Gr ω ^ 2) μ :=
    (hSi.const_mul ((vp - 1) ^ 2 / ah)).mono_nonneg (hFm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsq)
  refine ⟨hi, ?_⟩
  apply (integral_mono hi (hSi.const_mul ((vp - 1) ^ 2 / ah)) hsq).trans
  rw [integral_const_mul]
  have hSint : ∫ ω, S ω ∂μ ≤ 4 * (2 * Cdom * (1 + Bδ) * ε ^ 2) := by
    have hnode (j : Fin (J + 2)) : ∫ ω, approxKLWeight J j * (P j true ω ^ 2 + P j false ω ^ 2) ∂μ ≤
        approxKLWeight J j * (2 * (2 * Cdom * (1 + Bδ) * ε ^ 2)) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (hw0 j)
      rw [integral_add (hP j true).1 (hP j false).1]
      linarith [(hP j true).2, (hP j false).2]
    have h0 : ∫ ω, (P 0 true ω ^ 2 + P 0 false ω ^ 2) ∂μ ≤ 2 * (2 * Cdom * (1 + Bδ) * ε ^ 2) := by
      rw [integral_add (hP 0 true).1 (hP 0 false).1]
      linarith [(hP 0 true).2, (hP 0 false).2]
    have hI1 : ∀ j ∈ (Finset.univ : Finset (Fin (J + 2))),
        Integrable (fun ω => approxKLWeight J j * (P j true ω ^ 2 + P j false ω ^ 2)) μ :=
      fun j _ => ((hP j true).1.add (hP j false).1).const_mul _
    have hI2 : Integrable (fun ω => P 0 true ω ^ 2 + P 0 false ω ^ 2) μ :=
      (hP 0 true).1.add (hP 0 false).1
    have hsplit : ∫ ω, S ω ∂μ = ∑ j : Fin (J + 2), ∫ ω, approxKLWeight J j * (P j true ω ^ 2 + P j false ω ^ 2) ∂μ +
        ∫ ω, (P 0 true ω ^ 2 + P 0 false ω ^ 2) ∂μ := by
      have h1 := integral_add (integrable_finsetSum _ hI1) hI2
      have h2 := integral_finsetSum (μ := μ) Finset.univ hI1
      simp only [S]
      rw [h1, h2]
    rw [hsplit]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (J + 2)))) (fun (j : Fin (J + 2)) _ => hnode j)
    rw [← Finset.sum_mul, hwsum, one_mul] at this
    linarith
  have hnn : 0 ≤ (vp - 1) ^ 2 / ah := by positivity
  apply (mul_le_mul_of_nonneg_left hSint hnn).trans_eq
  ring

end Replica

/-- Markov at `L²`: from the integrated squared error to the tail at the threshold `θ/L2`. -/
theorem kl_markov_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → ℝ)
    (hi : Integrable (fun ω => F ω ^ 2) μ) (Bnd θ L2 : ℝ) (hθ : 0 < θ) (hL : 0 < L2)
    (hbound : ∫ ω, F ω ^ 2 ∂μ ≤ Bnd) :
    μ {ω | θ / L2 < |F ω|} ≤ ENNReal.ofReal (Bnd * L2 ^ 2 / θ ^ 2) := by
  have ht : 0 < θ / L2 := div_pos hθ hL
  have ht₂ : 0 < (θ / L2) ^ 2 := sq_pos_of_pos ht
  have hmarkov := meas_ge_le_lintegral_div (μ := μ)
    (hi.1.aemeasurable.ennreal_ofReal) (ENNReal.ofReal_pos.mpr ht₂).ne' ENNReal.ofReal_ne_top
  have hsubset : {ω | θ / L2 < |F ω|} ⊆
      {ω | ENNReal.ofReal ((θ / L2) ^ 2) ≤ ENNReal.ofReal (F ω ^ 2)} := by
    intro ω hω
    apply ENNReal.ofReal_le_ofReal
    simpa only [sq_abs] using pow_le_pow_left₀ ht.le (le_of_lt hω) 2
  apply ((measure_mono hsubset).trans hmarkov).trans
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  apply (mul_le_mul' (ENNReal.ofReal_le_ofReal hbound) (le_refl (ENNReal.ofReal ((θ / L2) ^ 2))⁻¹)).trans_eq
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos ht₂]
  congr 1
  field_simp

/-! ### C. Retained histories and fresh Gaussian directions -/

section Retention

variable {H Ξ : Type*} [MeasurableSpace H] [MeasurableSpace Ξ]

/-- The pre-draw likelihood shift of the query at a node (history variable). -/
def klPreShift (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s w a : ℝ)
    (z cache barX : H → E) : H → E :=
  Oracle.estimateHistoryShift prior (s + Real.log w) (a / w ^ 2) barX (klDisplacement w z cache barX)
    (fun h => w • cache h)

/-- Retention of one signed query: the Gaussian direction has bounded inner product with the shift. -/
def klSignedRetention (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s w a : ℝ)
    (z cache barX : H → E) (d : Ξ → E) : Set (H × Ξ) :=
  {p | ⟪d p.2, klPreShift prior s w a z cache barX p.1⟫ ≤ 1}

/-- The fresh pair (exact-score counterpart of the nominal point, actual query point). -/
def klFreshPair (w a : ℝ) (z cache barX : H → E) (d : Ξ → E) (p : H × Ξ) : E × E :=
  (barX p.1, mixedTimeQuery (z p.1) (cache p.1) w a (d p.2))

lemma measurable_klPreShift (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s w a : ℝ) (z cache barX : H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : Measurable barX) : Measurable (klPreShift prior s w a z cache barX) :=
  Oracle.measurable_estimateHistoryShift prior _ _ _ _ _ hb
    (measurable_klDisplacement w z cache barX hz hc hb) (hc.const_smul w)

lemma measurableSet_klSignedRetention (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s w a : ℝ) (z cache barX : H → E) (d : Ξ → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : Measurable barX) (hd : Measurable d) :
    MeasurableSet (klSignedRetention prior s w a z cache barX d) := by
  have hshift : Measurable (fun p : H × Ξ => klPreShift prior s w a z cache barX p.1) :=
    (measurable_klPreShift prior s w a z cache barX hz hc hb).comp measurable_fst
  exact measurableSet_le (continuous_inner.measurable.comp ((hd.comp measurable_snd).prodMk hshift))
    measurable_const

lemma measurable_klFreshPair (w a : ℝ) (z cache barX : H → E) (d : Ξ → E) (hz : Measurable z)
    (hc : Measurable cache) (hb : Measurable barX) (hd : Measurable d) :
    Measurable (klFreshPair w a z cache barX d) := by
  have hq : Measurable (fun p : H × Ξ => mixedTimeQuery (z p.1) (cache p.1) w a (d p.2)) :=
    measurable_klQuery w a (z ∘ Prod.fst) (cache ∘ Prod.fst) (d ∘ Prod.snd)
      (hz.comp measurable_fst) (hc.comp measurable_fst) (hd.comp measurable_snd)
  exact (hb.comp measurable_fst).prodMk hq

/-- Each signed pair, with a measure preserving direction map, has the localization-query law. -/
theorem klSignedPair_law (μ : Measure H) [SFinite μ] (ν : Measure Ξ) [SFinite ν]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s w a : ℝ) (hw : 0 < w) (ha : 0 < a) (z cache barX : H → E) (d : Ξ → E)
    (hd : MeasurePreserving d ν γ) (hz : Measurable z) (hc : Measurable cache) (hb : Measurable barX) :
    ((μ.prod ν).restrict (klSignedRetention prior s w a z cache barX d)).map
      (klFreshPair w a z cache barX d) =
    ((μ.prod γ).restrict (Oracle.estimateQueryRetention prior (s + Real.log w) (a / w ^ 2) barX
      (klDisplacement w z cache barX) (fun h => w • cache h))).map
      (Oracle.displacedEstimatePair (a / w ^ 2) barX (klDisplacement w z cache barX)
        (fun h => w • cache h)) := by
  let F : H × Ξ → H × E := Prod.map id d
  let Δ := klDisplacement w z cache barX
  let β : H → E := fun h => w • cache h
  let A := Oracle.estimateQueryRetention prior (s + Real.log w) (a / w ^ 2) barX Δ β
  let P := Oracle.displacedEstimatePair (a / w ^ 2) barX Δ β
  have hF : Measurable F := measurable_id.prodMap hd.measurable
  have hΔ : Measurable Δ := measurable_klDisplacement w z cache barX hz hc hb
  have hA : MeasurableSet A :=
    Oracle.measurableSet_estimateQueryRetention prior _ _ barX Δ β hb hΔ (hc.const_smul w)
  have hP : Measurable P := Oracle.measurable_displacedEstimatePair _ barX Δ β hb hΔ (hc.const_smul w)
  have hpre : F ⁻¹' A = klSignedRetention prior s w a z cache barX d := rfl
  have hcomp : P ∘ F = klFreshPair w a z cache barX d := by
    funext p
    have hx : barX p.1 + Δ p.1 = cachedEulerPoint (z p.1) (cache p.1) w := by
      dsimp [Δ, klDisplacement]
      module
    change (barX p.1, Oracle.estimateQuery _ (barX p.1 + Δ p.1) (β p.1) _) = _
    rw [hx, ← mixedTimeQuery_eq_estimateQuery _ _ _ hw ha]
    rfl
  have hlaw : (μ.prod ν).map F = μ.prod γ :=
    ((MeasurePreserving.id μ).prod hd).map_eq
  rw [← hcomp, ← Measure.map_map hP hF, ← hpre, ← Measure.restrict_map hF hA, hlaw]

/-- Common retention of a family of signed queries (all must be retained). -/
def klCommonRetention {K : Type*} (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s : ℝ) (w a : K → ℝ) (z cache : H → E) (barX : K → H → E) (d : K → Ξ → E) : Set (H × Ξ) :=
  {p | ∀ k, p ∈ klSignedRetention prior s (w k) (a k) z cache (barX k) (d k)}

lemma measurableSet_klCommonRetention {K : Type*} [Finite K] (prior : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure prior] (s : ℝ) (w a : K → ℝ) (z cache : H → E) (barX : K → H → E)
    (d : K → Ξ → E) (hz : Measurable z) (hc : Measurable cache) (hb : ∀ k, Measurable (barX k))
    (hd : ∀ k, Measurable (d k)) :
    MeasurableSet (klCommonRetention prior s w a z cache barX d) := by
  have : klCommonRetention prior s w a z cache barX d =
      ⋂ k, klSignedRetention prior s (w k) (a k) z cache (barX k) (d k) := by
    ext p; simp [klCommonRetention]
  rw [this]
  exact MeasurableSet.iInter (fun k => measurableSet_klSignedRetention prior s (w k) (a k) z cache
    (barX k) (d k) hz hc (hb k) (hd k))

/-- All signed pairs satisfy the localization domination under the same unnormalized restriction. -/
theorem klCommonPair_domination {K : Type*} (μ : Measure H) [IsFiniteMeasure μ] (ν : Measure Ξ)
    [SFinite ν] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s : ℝ) (w a : K → ℝ) (L c C0 traceBudget : ℝ) (hw : ∀ k, 0 < w k) (ha : ∀ k, 0 < a k)
    (hL : 0 < L) (hc0 : 0 < c) (hC : 0 ≤ C0) (hT : 0 ≤ traceBudget)
    (z cache : H → E) (barX : K → H → E) (d : K → Ξ → E)
    (hd : ∀ k, MeasurePreserving (d k) ν γ) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ k, Measurable (barX k))
    (hsmall : ∀ k, ∀ᵐ h ∂μ, ‖klPreShift prior s (w k) (a k) z cache (barX k) h‖ ^ 2 ≤ c / L)
    (htrace : ∀ k, ∀ᵐ h ∂μ, (a k / w k ^ 2) *
      Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (w k)) (barX k h)) ≤ traceBudget)
    (hnom : ∀ k, μ.map (barX k) ≤ ENNReal.ofReal C0 • Channel.outputLaw prior (s + Real.log (w k)))
    (k : K) :
    ((μ.prod ν).restrict (klCommonRetention prior s w a z cache barX d)).map
      (klFreshPair (w k) (a k) z cache (barX k) (d k)) ≤
      ENNReal.ofReal (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) •
        Oracle.localizationCoupling prior (s + Real.log (w k)) (a k / w k ^ 2) := by
  have hsub : klCommonRetention prior s w a z cache barX d ⊆
      klSignedRetention prior s (w k) (a k) z cache (barX k) (d k) := fun p hp => hp k
  have hmono := Measure.map_mono (Measure.restrict_mono_set (μ.prod ν) hsub)
    (measurable_klFreshPair (w k) (a k) z cache (barX k) (d k) hz hc (hb k) (hd k).measurable)
  apply hmono.trans
  rw [klSignedPair_law μ ν prior s (w k) (a k) (hw k) (ha k) z cache (barX k) (d k) (hd k) hz hc (hb k)]
  exact Oracle.retained_estimate_pair_domination μ prior _ _ L c C0 traceBudget
    (div_pos (ha k) (sq_pos_of_pos (hw k))) hL hc0 hC hT (barX k)
    (klDisplacement (w k) z cache (barX k)) (fun h => w k • cache h)
    (hb k) (measurable_klDisplacement (w k) z cache (barX k) hz hc (hb k))
    (hc.const_smul (w k)) (hsmall k) (htrace k) (hnom k)

/-- Discarded mass of one signed retention. -/
theorem klSignedRetention_exception_mass (μ : Measure H) [IsFiniteMeasure μ] (ν : Measure Ξ) [SFinite ν]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s w a L c : ℝ)
    (hL : 0 < L) (hc0 : 0 < c) (z cache barX : H → E) (d : Ξ → E)
    (hd : MeasurePreserving d ν γ) (hz : Measurable z) (hc : Measurable cache) (hb : Measurable barX)
    (hsmall : ∀ᵐ h ∂μ, ‖klPreShift prior s w a z cache barX h‖ ^ 2 ≤ c / L) :
    (μ.prod ν) (klSignedRetention prior s w a z cache barX d)ᶜ ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) := by
  let Δ := klDisplacement w z cache barX
  let A := Oracle.estimateQueryRetention prior (s + Real.log w) (a / w ^ 2) barX Δ (fun h => w • cache h)
  have hΔ : Measurable Δ := measurable_klDisplacement w z cache barX hz hc hb
  have hA : MeasurableSet A :=
    Oracle.measurableSet_estimateQueryRetention prior _ _ _ _ _ hb hΔ (hc.const_smul w)
  have he := Oracle.estimate_query_exception_mass μ prior _ _ L c hL hc0 barX Δ
    (fun h => w • cache h) hb hΔ (hc.const_smul w) hsmall
  change (μ.prod γ) Aᶜ ≤ _ at he
  have hF : Measurable (Prod.map (id : H → H) d) := measurable_id.prodMap hd.measurable
  have hlaw : (μ.prod ν).map (Prod.map (id : H → H) d) = μ.prod γ :=
    ((MeasurePreserving.id μ).prod hd).map_eq
  rw [← hlaw, Measure.map_apply hF hA.compl] at he
  exact he

/-- The discarded mass of the common retention is a union over the signed queries
(independence is not required). -/
theorem klCommonRetention_exception_mass {K : Type*} [Fintype K] (μ : Measure H) [IsFiniteMeasure μ]
    (ν : Measure Ξ) [SFinite ν] (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s : ℝ) (w a : K → ℝ) (L c : ℝ) (hL : 0 < L) (hc0 : 0 < c)
    (z cache : H → E) (barX : K → H → E) (d : K → Ξ → E)
    (hd : ∀ k, MeasurePreserving (d k) ν γ) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ k, Measurable (barX k))
    (hsmall : ∀ k, ∀ᵐ h ∂μ, ‖klPreShift prior s (w k) (a k) z cache (barX k) h‖ ^ 2 ≤ c / L) :
    (μ.prod ν) (klCommonRetention prior s w a z cache barX d)ᶜ ≤
      (Fintype.card K : ℝ≥0∞) * (μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) := by
  have hcompl : (klCommonRetention prior s w a z cache barX d)ᶜ =
      ⋃ k, (klSignedRetention prior s (w k) (a k) z cache (barX k) (d k))ᶜ := by
    ext p; simp [klCommonRetention]
  rw [hcompl]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ k, (μ.prod ν) (klSignedRetention prior s (w k) (a k) z cache (barX k) (d k))ᶜ
      ≤ ∑ _k : K, μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c))) :=
        Finset.sum_le_sum (fun k _ => klSignedRetention_exception_mass μ ν prior s (w k) (a k) L c hL hc0
          z cache (barX k) (d k) (hd k) hz hc (hb k) (hsmall k))
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

end Retention

/-! ### D. The forward KL score lemma for `J_cov` antithetic replicas -/

section Final

variable {H : Type*} [MeasurableSpace H]

/-- The array law of `J_cov` independent replicas of `J+2` independent standard Gaussians. -/
abbrev klArrayLaw (J Jc : ℕ) : Measure (Fin Jc → Fin (J + 2) → E) :=
  Measure.pi fun _ : Fin Jc => Measure.pi fun _ : Fin (J + 2) => γ

/-- Signed direction of the signed node `(i, j, σ)`: `±G_{j,i}`. -/
def klSignedDir (J Jc : ℕ) (k : Fin Jc × Fin (J + 2) × Bool) (G : Fin Jc → Fin (J + 2) → E) : E :=
  if k.2.2 then G k.1 k.2.1 else -G k.1 k.2.1

lemma measurePreserving_klSignedDir (J Jc : ℕ) (k : Fin Jc × Fin (J + 2) × Bool) :
    MeasurePreserving (klSignedDir (ι := ι) J Jc k) (klArrayLaw (ι := ι) J Jc) γ := by
  have h1 := measurePreserving_eval (fun _ : Fin Jc => Measure.pi fun _ : Fin (J + 2) => γ) k.1
  have h2 := measurePreserving_eval (fun _ : Fin (J + 2) => γ) k.2.1
  have h : MeasurePreserving (fun G : Fin Jc → Fin (J + 2) → E => G k.1 k.2.1)
      (klArrayLaw (ι := ι) J Jc) γ := h2.comp h1
  cases hσ : k.2.2
  · have : klSignedDir (ι := ι) J Jc k = fun G : Fin Jc → Fin (J + 2) → E => -G k.1 k.2.1 := by
      funext G; simp [klSignedDir, hσ]
    rw [this]
    exact Posterior.measurePreserving_neg_stdGaussian.comp h
  · have : klSignedDir (ι := ι) J Jc k = fun G : Fin Jc → Fin (J + 2) → E => G k.1 k.2.1 := by
      funext G; simp [klSignedDir, hσ]
    rw [this]
    exact h

/-- The replica error along a history `p = (history, array)`. -/
def klReplicaErrorAt (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s vp ah : ℝ) (J Jc : ℕ) (z cache : H → E) (i : Fin Jc)
    (p : H × (Fin Jc → Fin (J + 2) → E)) : ℝ :=
  approxKLFieldReplica field s vp ah J (z p.1) (cache p.1) (p.2 i) -
    approxKLExactReplica prior s vp ah J (z p.1) (cache p.1) (p.2 i)

/-- The pre-draw hypotheses of `lem:forward-kl-score` at the `J+2` quadrature nodes (scale `v_j`,
precision `a_j = v_j² a_h`): the exact-score counterparts `barX j` of the nominal points are dominated by
`q_{u_j}`; the likelihood shifts, traces and displacements are controlled before the fresh Gaussian draw;
and the approximate score has `L²` error `ε` at the query times. -/
structure KLScoreHyp (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (μ : Measure H) (s vp ah L c C0 traceBudget Bδ ε : ℝ) (J : ℕ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E) : Prop where
  small : ∀ j : Fin (J + 2), ∀ᵐ h ∂μ,
    ‖klPreShift prior s (approxKLScale vp J j) (approxKLPrecision vp ah J j) z cache (barX j) h‖ ^ 2 ≤ c / L
  trace : ∀ j : Fin (J + 2), ∀ᵐ h ∂μ,
    (approxKLPrecision vp ah J j / approxKLScale vp J j ^ 2) *
      Matrix.trace (Posterior.channelCovarianceMatrix prior (s + Real.log (approxKLScale vp J j))
        (barX j h)) ≤ traceBudget
  nom : ∀ j : Fin (J + 2), μ.map (barX j) ≤
    ENNReal.ofReal C0 • Channel.outputLaw prior (s + Real.log (approxKLScale vp J j))
  margin : ∀ j : Fin (J + 2), ∀ᵐ h ∂μ, ‖Oracle.bridgeDisplacement
    (approxKLPrecision vp ah J j / approxKLScale vp J j ^ 2)
    (klDisplacement (approxKLScale vp J j) z cache (barX j)) h‖ ^ 2 ≤ Bδ
  meas : ∀ j : Fin (J + 2),
    Measurable (klScoreError prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j))
  memLp : ∀ j : Fin (J + 2),
    MemLp (klScoreError prior field s (approxKLScale vp J j) (approxKLPrecision vp ah J j)) 2
      (Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (approxKLScale vp J j)
        (approxKLPrecision vp ah J j))))
  err : ∀ j : Fin (J + 2), ∫ x, ‖klScoreError prior field s (approxKLScale vp J j)
      (approxKLPrecision vp ah J j) x‖ ^ 2
    ∂Channel.outputLaw prior (s + Real.log (mixedTimeQueryScale (approxKLScale vp J j)
      (approxKLPrecision vp ah J j))) ≤ ε ^ 2

/-- The retention event `𝒢` of all signed queries of all replicas and nodes. -/
abbrev klRetentionAll (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (s vp ah : ℝ) (J Jc : ℕ) (z cache : H → E) (barX : Fin (J + 2) → H → E) :
    Set (H × (Fin Jc → Fin (J + 2) → E)) :=
  klCommonRetention prior s
    (fun k : Fin Jc × Fin (J + 2) × Bool => approxKLScale vp J k.2.1)
    (fun k => approxKLPrecision vp ah J k.2.1) z cache (fun k => barX k.2.1) (klSignedDir J Jc)

/-- **`lem:forward-kl-score`, integrated form** (`eq:forward-kl-score-error`): for every replica `i`,
`E[(Ŝ_{KL,i} - S_{KL,i})² 1_𝒢] ≤ 8 C_dom(1+B_δ)(v₊-1)² ε²/a_h`, with `C_dom = C₀ e^{1 + c/(2L) + tr/2}`. -/
theorem klReplicaErrorAt_integrable_bound (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s vp ah L c C0 traceBudget Bδ ε : ℝ) (J Jc : ℕ) (hvp : 1 ≤ vp) (hah : 0 < ah) (hL : 0 < L)
    (hc0 : 0 < c) (hC : 0 ≤ C0) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s vp ah L c C0 traceBudget Bδ ε J z cache barX) (i : Fin Jc) :
    Integrable (fun p => klReplicaErrorAt prior field s vp ah J Jc z cache i p ^ 2)
        ((μ.prod (klArrayLaw (ι := ι) J Jc)).restrict (klRetentionAll prior s vp ah J Jc z cache barX)) ∧
      ∫ p, klReplicaErrorAt prior field s vp ah J Jc z cache i p ^ 2
        ∂(μ.prod (klArrayLaw (ι := ι) J Jc)).restrict (klRetentionAll prior s vp ah J Jc z cache barX) ≤
      8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) * (vp - 1) ^ 2 * ε ^ 2 / ah := by
  have hv : ∀ j : Fin (J + 2), 0 < approxKLScale vp J j :=
    fun j => lt_of_lt_of_le one_pos (one_le_approxKLScale hvp J j)
  have ha : ∀ j : Fin (J + 2), 0 < approxKLPrecision vp ah J j := by
    intro j; unfold approxKLPrecision; have := hv j; positivity
  have hdom := fun (k : Fin Jc × Fin (J + 2) × Bool) => klCommonPair_domination μ (klArrayLaw (ι := ι) J Jc)
    prior s (fun k : Fin Jc × Fin (J + 2) × Bool => approxKLScale vp J k.2.1)
    (fun k => approxKLPrecision vp ah J k.2.1) L c C0 traceBudget (fun k => hv k.2.1) (fun k => ha k.2.1)
    hL hc0 hC hT z cache (fun k => barX k.2.1) (klSignedDir J Jc) (measurePreserving_klSignedDir J Jc)
    hz hc (fun k => hb k.2.1) (fun k => hyp.small k.2.1) (fun k => hyp.trace k.2.1) (fun k => hyp.nom k.2.1) k
  refine klReplicaError_integrable_bound prior field _ s vp ah (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2))
    Bδ ε J hvp hah (mul_nonneg hC (Real.exp_pos _).le) hB (z ∘ Prod.fst) (cache ∘ Prod.fst)
    (fun p : H × (Fin Jc → Fin (J + 2) → E) => p.2 i) (fun j => barX j ∘ Prod.fst) (hz.comp measurable_fst) (hc.comp measurable_fst)
    ((measurable_pi_apply i).comp measurable_snd) (fun j => (hb j).comp measurable_fst)
    hyp.meas hyp.memLp hyp.err ?_ ?_
  · intro j σ
    exact hdom (i, j, σ)
  · intro j
    exact ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := klArrayLaw (ι := ι) J Jc)).ae
      (hyp.margin j)).filter_mono ae_restrict_le

/-- The replica-wise score error tail on retained histories (no division by the history mass). -/
theorem klReplicaErrorAt_retained_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s vp ah L c C0 traceBudget Bδ ε : ℝ) (J Jc : ℕ) (hvp : 1 ≤ vp) (hah : 0 < ah) (hL : 0 < L)
    (hc0 : 0 < c) (hC : 0 ≤ C0) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s vp ah L c C0 traceBudget Bδ ε J z cache barX)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2 : 0 < L2) (i : Fin Jc) :
    ((μ.prod (klArrayLaw (ι := ι) J Jc)).restrict (klRetentionAll prior s vp ah J Jc z cache barX))
      {p | θ / L2 < |klReplicaErrorAt prior field s vp ah J Jc z cache i p|} ≤
      ENNReal.ofReal (8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (vp - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (ah * θ ^ 2)) := by
  obtain ⟨hi, hbound⟩ := klReplicaErrorAt_integrable_bound μ prior field s vp ah L c C0 traceBudget Bδ ε
    J Jc hvp hah hL hc0 hC hT hB z cache barX hz hc hb hyp i
  refine (kl_markov_sq _ _ hi _ θ L2 hθ hL2 hbound).trans (le_of_eq ?_)
  congr 1
  field_simp

/-- First failure of any prescribed replica bound, on retained histories:
`≤ J_cov · 8 C_dom (1+B_δ)(v₊-1)² ε² 𝔏₂²/(a_h θ²)`. -/
theorem klFirstFailure_retained_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s vp ah L c C0 traceBudget Bδ ε : ℝ) (J Jc : ℕ) (hvp : 1 ≤ vp) (hah : 0 < ah) (hL : 0 < L)
    (hc0 : 0 < c) (hC : 0 ≤ C0) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s vp ah L c C0 traceBudget Bδ ε J z cache barX)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2 : 0 < L2) :
    ((μ.prod (klArrayLaw (ι := ι) J Jc)).restrict (klRetentionAll prior s vp ah J Jc z cache barX))
      {p | ∃ i, θ / L2 < |klReplicaErrorAt prior field s vp ah J Jc z cache i p|} ≤
      (Jc : ℝ≥0∞) * ENNReal.ofReal (8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (vp - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (ah * θ ^ 2)) := by
  have hset : {p : H × (Fin Jc → Fin (J + 2) → E) |
      ∃ i, θ / L2 < |klReplicaErrorAt prior field s vp ah J Jc z cache i p|} =
      ⋃ i : Fin Jc, {p | θ / L2 < |klReplicaErrorAt prior field s vp ah J Jc z cache i p|} := by
    ext p; simp
  rw [hset]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc _ ≤ ∑ _i : Fin Jc, ENNReal.ofReal (8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) *
        (1 + Bδ) * (vp - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (ah * θ ^ 2)) :=
        Finset.sum_le_sum (fun i _ => klReplicaErrorAt_retained_probability_le μ prior field s vp ah L c C0
          traceBudget Bδ ε J Jc hvp hah hL hc0 hC hT hB z cache barX hz hc hb hyp θ L2 hθ hL2 i)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- First failure probability including the discarded mass of the retention event. -/
theorem klFirstFailure_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s vp ah L c C0 traceBudget Bδ ε : ℝ) (J Jc : ℕ) (hvp : 1 ≤ vp) (hah : 0 < ah) (hL : 0 < L)
    (hc0 : 0 < c) (hC : 0 ≤ C0) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s vp ah L c C0 traceBudget Bδ ε J z cache barX)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2 : 0 < L2) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | ∃ i, θ / L2 < |klReplicaErrorAt prior field s vp ah J Jc z cache i p|} ≤
      ((Jc * ((J + 2) * 2) : ℕ) : ℝ≥0∞) * (μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) +
      (Jc : ℝ≥0∞) * ENNReal.ofReal (8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (vp - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (ah * θ ^ 2)) := by
  have hv : ∀ j : Fin (J + 2), 0 < approxKLScale vp J j :=
    fun j => lt_of_lt_of_le one_pos (one_le_approxKLScale hvp J j)
  have ha : ∀ j : Fin (J + 2), 0 < approxKLPrecision vp ah J j := by
    intro j; unfold approxKLPrecision; have := hv j; positivity
  let R := klRetentionAll prior s vp ah J Jc z cache barX
  have hdmeas : ∀ k : Fin Jc × Fin (J + 2) × Bool, Measurable (klSignedDir (ι := ι) J Jc k) :=
    fun k => (measurePreserving_klSignedDir J Jc k).measurable
  have hR : MeasurableSet R := measurableSet_klCommonRetention prior s
    (fun k : Fin Jc × Fin (J + 2) × Bool => approxKLScale vp J k.2.1)
    (fun k => approxKLPrecision vp ah J k.2.1) z cache (fun k => barX k.2.1) (klSignedDir J Jc)
    hz hc (fun k => hb k.2.1) hdmeas
  have hexc := klCommonRetention_exception_mass μ (klArrayLaw (ι := ι) J Jc) prior s
    (fun k : Fin Jc × Fin (J + 2) × Bool => approxKLScale vp J k.2.1)
    (fun k => approxKLPrecision vp ah J k.2.1) L c hL hc0 z cache (fun k => barX k.2.1) (klSignedDir J Jc)
    (measurePreserving_klSignedDir J Jc) hz hc (fun k => hb k.2.1) (fun k => hyp.small k.2.1)
  have hcard : (Fintype.card (Fin Jc × Fin (J + 2) × Bool)) = Jc * ((J + 2) * 2) := by simp
  rw [hcard] at hexc
  have hret := klFirstFailure_retained_le μ prior field s vp ah L c C0 traceBudget Bδ ε J Jc hvp hah hL hc0
    hC hT hB z cache barX hz hc hb hyp θ L2 hθ hL2
  let bad : Set (H × (Fin Jc → Fin (J + 2) → E)) :=
    {p | ∃ i, θ / L2 < |klReplicaErrorAt prior field s vp ah J Jc z cache i p|}
  have hsub : bad ⊆ Rᶜ ∪ (bad ∩ R) := by
    intro p hp
    by_cases hpR : p ∈ R
    · exact Or.inr ⟨hp, hpR⟩
    · exact Or.inl hpR
  refine ((measure_mono hsub).trans (measure_union_le _ _)).trans ?_
  rw [← Measure.restrict_apply' hR]
  exact add_le_add hexc hret

omit [MeasurableSpace H] in
/-- The computed median statistic differs from the exact-score median by more than `θ/L2`
only if some replica error exceeds `θ/L2` (the median is 1-Lipschitz in the sup norm). -/
theorem klStatisticError_subset (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    (field : ℝ → E → E) (s vp ah θ L2 : ℝ) (J Jc : ℕ) (hJc : 0 < Jc) (z cache : H → E) :
    {p : H × (Fin Jc → Fin (J + 2) → E) | θ / L2 <
        |approxKLFieldStatistic field s vp ah J Jc (z p.1) (cache p.1) p.2 -
          approxKLExactStatistic prior s vp ah J Jc (z p.1) (cache p.1) p.2|} ⊆
      {p | ∃ i, θ / L2 < |klReplicaErrorAt prior field s vp ah J Jc z cache i p|} := by
  intro p hp
  by_contra hno
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hno
  have := approxKLFieldStatistic_sub_exact_le prior field s vp ah (θ / L2) J Jc (z p.1) (cache p.1) p.2 hJc
    (fun i => hno i)
  exact absurd hp (not_lt.mpr this)

/-- **Median score error**: the computed `Ŝ_KL` differs from the exact-score median `S_KL`
(same arrays, query points and cache) by more than `θ/L2` with probability at most the first failure
bound, including the discarded mass of the retention event. -/
theorem klStatisticError_probability_le (μ : Measure H) [IsFiniteMeasure μ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (field : ℝ → E → E)
    (s vp ah L c C0 traceBudget Bδ ε : ℝ) (J Jc : ℕ) (hJc : 0 < Jc) (hvp : 1 ≤ vp) (hah : 0 < ah)
    (hL : 0 < L) (hc0 : 0 < c) (hC : 0 ≤ C0) (hT : 0 ≤ traceBudget) (hB : 0 ≤ Bδ)
    (z cache : H → E) (barX : Fin (J + 2) → H → E) (hz : Measurable z) (hc : Measurable cache)
    (hb : ∀ j, Measurable (barX j))
    (hyp : KLScoreHyp prior field μ s vp ah L c C0 traceBudget Bδ ε J z cache barX)
    (θ L2 : ℝ) (hθ : 0 < θ) (hL2 : 0 < L2) :
    (μ.prod (klArrayLaw (ι := ι) J Jc))
      {p | θ / L2 < |approxKLFieldStatistic field s vp ah J Jc (z p.1) (cache p.1) p.2 -
          approxKLExactStatistic prior s vp ah J Jc (z p.1) (cache p.1) p.2|} ≤
      ((Jc * ((J + 2) * 2) : ℕ) : ℝ≥0∞) * (μ Set.univ * ENNReal.ofReal (Real.exp (-L / (2 * c)))) +
      (Jc : ℝ≥0∞) * ENNReal.ofReal (8 * (C0 * Real.exp (1 + c / (2 * L) + traceBudget / 2)) * (1 + Bδ) *
        (vp - 1) ^ 2 * ε ^ 2 * L2 ^ 2 / (ah * θ ^ 2)) :=
  (measure_mono (klStatisticError_subset prior field s vp ah θ L2 J Jc hJc z cache)).trans
    (klFirstFailure_probability_le μ prior field s vp ah L c C0 traceBudget Bδ ε J Jc hvp hah hL hc0 hC hT hB
      z cache barX hz hc hb hyp θ L2 hθ hL2)

end Final

end SqrtDiffusion.Tests
