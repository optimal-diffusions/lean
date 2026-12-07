import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3ProgAccepted

/-! # `main_upper_v3`: the stored curve is the per-round direct recurrence (forward estimates)

The v3 analogue of `dirApproxCoarseCurve_eq_rows`: the nodal data of round `k` are the centered samples of the round field
`dirApproxV3RowField` (the forward estimate at a node time `u`, centred at `e^{u - s} m̂_s^cache`, with the Gaussian of the node's
owner) along the previous stored curve, so the stored curve after `K` rounds is the recurrence `dirApproxRowsCurve` of
`Predictor.directCoarseUpdate` with per-round fields.  No single field is assumed.  Consequently an accepted v3 coarse step stores
exactly `K_Pic` rounds and its stored curve is `dirApproxRowsCurve` with the raw cache (`dirApproxV3Coarse_accepted_semantics`).
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor
universe u
variable {ι : Type u} [Fintype ι]

section Rows
variable {J : ℕ} (hJ : 2 ≤ J) (s h : ℝ) (z m : EuclideanSpace ℝ ι) (a : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- The estimate field of round `k`: at a node time `u`, the forward estimate at the nominal point `(u, x)` centred at
`e^{u - s} m̂_s^cache`, with the Gaussian of round `k` stored for that node (its owner's); `0` away from the nodes. -/
def dirApproxV3RowField (g : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι) (k : ℕ) (u : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if hu : ∃ p : Fin J × Fin J, coarseNode hJ s h p.1 p.2 = u then
    Tests.covarianceProbeEstimate (Oracle.normalizedField score) u a x (Real.exp (u - s) • m)
      (g k (dirApproxOwner (Classical.choose hu).1 (Classical.choose hu).2).1
        (dirApproxOwner (Classical.choose hu).1 (Classical.choose hu).2).2)
  else 0

theorem dirApproxV3RowField_node (hh : 0 < h) (g : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι) (k : ℕ)
    (i j : Fin J) (x : EuclideanSpace ℝ ι) :
    dirApproxV3RowField hJ s h m a score g k (coarseNode hJ s h i j) x =
      Tests.covarianceProbeEstimate (Oracle.normalizedField score) (coarseNode hJ s h i j) a x
        (Real.exp (coarseNode hJ s h i j - s) • m)
        (g k (dirApproxOwner i j).1 (dirApproxOwner i j).2) := by
  have hex : ∃ p : Fin J × Fin J, coarseNode hJ s h p.1 p.2 = coarseNode hJ s h i j := ⟨(i, j), rfl⟩
  simp only [dirApproxV3RowField, hex, ↓reduceDIte]
  rw [dirApproxOwner_eq_of_node_eq hJ s hh (Classical.choose_spec hex)]

/-- The nodal data of the realized round are the centered samples of the round field along the previous stored curve. -/
theorem dirApproxV3RoundData_eq_samples (hh : 0 < h) (g : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι) (k : ℕ)
    (previous : CoarseStored J ι) :
    dirApproxV3RoundData hJ s h z m a score previous (g k) =
      directCoarseSamples hJ s h m (dirApproxV3RowField hJ s h m a score g k)
        (coarseStoredEval hJ s h z m previous) := by
  funext i j
  simp only [dirApproxV3RoundData, directCoarseSamples, directCenteredField, dirApproxV3GridValues,
    dirApproxV3GridValue, dirApproxNodePoint]
  change _ = dirApproxV3RowField hJ s h m a score g k (coarseNode hJ s h i j)
      (coarseStoredEval hJ s h z m previous (coarseNode hJ s h i j)) -
    Real.exp (coarseNode hJ s h i j - s) • m
  rw [dirApproxV3RowField_node hJ s h m a score hh g k i j]
  have hn := dirApproxOwner_node hJ s h i j
  simp only [hn]

/-- The iterate `Z^{[K]}` at a real time. -/
def dirApproxV3Curve (g : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι) (K : ℕ) (u : ℝ) : EuclideanSpace ℝ ι :=
  coarseStoredEval hJ s h z m (dirApproxV3StoredRecurrence hJ s h z m a score g K) u

/-- **Headline semantics (coarse, v3).**  The curve stored after `K` rounds is the per-round direct recurrence
`dirApproxRowsCurve` of `Predictor.directCoarseUpdate`, round `k` using its own realized field. -/
theorem dirApproxV3Curve_eq_rows (hh : 0 < h) (g : ℕ → Fin J → Fin J → EuclideanSpace ℝ ι) (K : ℕ) :
    dirApproxV3Curve hJ s h z m a score g K =
      dirApproxRowsCurve hJ s h z m (dirApproxV3RowField hJ s h m a score g) K := by
  induction K with
  | zero => funext u; simp [dirApproxV3Curve, dirApproxV3StoredRecurrence, dirApproxRowsCurve]
  | succ K ih =>
    funext u
    have hd := dirApproxV3RoundData_eq_samples hJ s h z m a score hh g K
      (dirApproxV3StoredRecurrence hJ s h z m a score g K)
    simp only [dirApproxV3Curve, dirApproxV3StoredRecurrence, coarseStoredEval,
      dirApproxRowsCurve_succ, directCoarseUpdate, hd]
    have : coarseStoredEval hJ s h z m (dirApproxV3StoredRecurrence hJ s h z m a score g K) =
        dirApproxRowsCurve hJ s h z m (dirApproxV3RowField hJ s h m a score g) K := by
      rw [← ih]; rfl
    rw [this]

end Rows

section Accepted
variable (P : DirApproxParams) (hJ : 2 ≤ P.J) (hNv : 0 < P.Nval) (s h : ℝ)
  (z : EuclideanSpace ℝ ι) (sd : DirApproxV3Seeds P ι)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)

/-- **Semantics of an accepted v3 coarse step.**  The prefix is `ready` with the raw cache, exactly `K_Pic` rounds were
executed, and the stored curve is the per-round direct recurrence of `Predictor.directCoarseUpdate` with the cache `m̂_s(z)`,
round `k` with the realized forward-estimate field `dirApproxV3RowField` (for `0 < h`). -/
theorem dirApproxV3Coarse_accepted_semantics (hh : 0 < h) (ha : 0 < P.a)
    (hacc : (dirApproxV3CoarsePotential P hJ hNv s h z sd score).accepted = true) :
    ∃ cache c0 c1 mix, dirApproxV3PrefixPotential P s h z sd score = .ready cache c0 c1 mix ∧
      cache = Oracle.normalizedField score s z ∧
      (dirApproxV3CoarsePotential P hJ hNv s h z sd score).rounds.length = P.K ∧
      ∀ u, coarseStoredEval hJ s h z cache
          (dirApproxV3CoarsePotential P hJ hNv s h z sd score).stored u =
        dirApproxRowsCurve hJ s h z cache
          (dirApproxV3RowField hJ s h cache P.a score sd.rounds) P.K u := by
  obtain ⟨cache, c0, c1, mix, hpr, hpass⟩ :=
    dirApproxV3CoarsePotential_accepted_ready P hJ hNv s h z sd score hacc
  have hrounds : (dirApproxV3CoarsePotential P hJ hNv s h z sd score).rounds.length = P.K := by
    unfold dirApproxV3CoarsePotential at hpass ⊢
    rw [hpr] at hpass ⊢
    dsimp only at hpass ⊢
    split_ifs at hpass ⊢ with hl
    · exact (dirApproxV3LoopPotential_rounds P hJ s h z cache sd score ha P.K 0 none).2 hl
  refine ⟨cache, c0, c1, mix, hpr, (dirApproxV3PrefixPotential_ready P s h z sd score cache c0 c1 mix hpr).1,
    hrounds, fun u => ?_⟩
  rw [dirApproxV3CoarsePotential_stored P hJ hNv s h z sd score cache c0 c1 mix hpr, hrounds]
  exact congrFun (dirApproxV3Curve_eq_rows hJ s h z cache P.a score hh sd.rounds P.K) u

end Accepted

end SqrtDiffusion.Algorithm.Execution
