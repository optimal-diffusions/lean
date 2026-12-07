import SqrtDiffusion.Algorithm.Execution.ApproxHandoff
import SqrtDiffusion.Algorithm.Execution.TraceMeasurable

/-! # Measurability of the retained stored predictor and of its estimates

The stored curve is the Euler curve plus the retained nested operator applied to the stored nodal
data.  Every map from the data to a value of the operator (the correction, its piece derivative,
the Chebyshev coefficients, the auxiliary points) is a finite sum of real coefficients times
data entries, hence measurable.  With a jointly measurable score, the nodal estimates, the iterates
`Z^{[k]}` and the stored data are measurable in the starting point and the Gaussian arrays, as the
exact programs are (`FinePredictorMeasurable.lean`).
-/
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
namespace SqrtDiffusion.Algorithm.Execution
open ScoreProgram Predictor MeasureTheory
universe u
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-! ### The retained operator is measurable in its nodal data -/

section Operator

variable {N M : ℕ} (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ)

theorem approxMeasurable_integratedLobatto (hJ : 2 ≤ N + 1) (a b u : ℝ) :
    Measurable (fun v : Fin (N + 1) → E => integratedLobatto hJ a b v u) := by
  unfold integratedLobatto
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((@measurable_pi_apply _ (fun _ : Fin (N + 1) => E) _ j)).const_smul (_ : ℝ)

theorem approxMeasurable_lobattoInterpolate (hJ : 2 ≤ N + 1) (a b u : ℝ) :
    Measurable (fun v : Fin (N + 1) → E => lobattoInterpolate hJ a b v u) := by
  unfold lobattoInterpolate vectorInterpolate
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((@measurable_pi_apply _ (fun _ : Fin (N + 1) => E) _ j)).const_smul (_ : ℝ)

theorem approxMeasurable_innerIntegral (u : ℝ) :
    Measurable (fun d : Fin M → Fin (N + 1) → E => retainedInnerIntegral hN mesh d u) := by
  unfold retainedInnerIntegral piecewisePrimitive
  refine Finset.measurable_sum _ fun i _ => ?_
  exact ((approxMeasurable_integratedLobatto _ _ _ _).comp
      (@measurable_pi_apply _ (fun _ : Fin M => Fin (N + 1) → E) _ i)).sub
    ((approxMeasurable_integratedLobatto _ _ _ _).comp
      (@measurable_pi_apply _ (fun _ : Fin M => Fin (N + 1) → E) _ i))

theorem approxMeasurable_normalizedNodes (i : Fin M) (j : Fin (N + 1)) :
    Measurable (fun d : Fin M → Fin (N + 1) → E => retainedNormalizedNodes hN s mesh d i j) := by
  unfold retainedNormalizedNodes
  exact (approxMeasurable_innerIntegral hN mesh _).const_smul (_ : ℝ)

theorem approxMeasurable_normalizedNodesVec (i : Fin M) :
    Measurable (fun d : Fin M → Fin (N + 1) → E => retainedNormalizedNodes hN s mesh d i) :=
  measurable_pi_iff.mpr fun j => approxMeasurable_normalizedNodes hN s mesh i j

theorem approxMeasurable_piece (i : Fin M) (u : ℝ) :
    Measurable (fun d : Fin M → Fin (N + 1) → E => retainedPiece hN s mesh d i u) := by
  unfold retainedPiece
  exact ((approxMeasurable_lobattoInterpolate (by omega : 2 ≤ N + 1) _ _ u).comp
    (approxMeasurable_normalizedNodesVec hN s mesh i)).const_smul (_ : ℝ)

/-- The retained correction `𝒰 f (u)` is measurable in the nodal data. -/
theorem approxMeasurable_correction (u : ℝ) :
    Measurable (fun d : Fin M → Fin (N + 1) → E => retainedCorrection hN s mesh d u) := by
  unfold retainedCorrection piecewisePrimitive
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (approxMeasurable_piece hN s mesh i _).sub (approxMeasurable_piece hN s mesh i _)

theorem approxMeasurable_lobattoDeriv (a b u : ℝ) :
    Measurable (fun v : Fin (N + 1) → E => retainedLobattoDeriv hN a b v u) := by
  unfold retainedLobattoDeriv
  refine Finset.measurable_sum _ fun j _ => ?_
  exact ((@measurable_pi_apply _ (fun _ : Fin (N + 1) => E) _ j)).const_smul (_ : ℝ)

/-- The derivative of the computed candidate on `I_ι` is measurable in the nodal data. -/
theorem approxMeasurable_pieceDeriv (i : Fin M) (u : ℝ) :
    Measurable (fun d : Fin M → Fin (N + 1) → E => retainedPieceDeriv hN s mesh d i u) := by
  unfold retainedPieceDeriv
  have h1 := (approxMeasurable_lobattoInterpolate (ι := ι) (by omega : 2 ≤ N + 1) (mesh i.castSucc)
    (mesh i.succ) u).comp (approxMeasurable_normalizedNodesVec hN s mesh i)
  have h2 := (approxMeasurable_lobattoDeriv (ι := ι) hN (mesh i.castSucc) (mesh i.succ) u).comp
    (approxMeasurable_normalizedNodesVec hN s mesh i)
  exact (h1.const_smul (_ : ℝ)).add (h2.const_smul (_ : ℝ))

theorem approxMeasurable_coefficient (i : Fin M) (r : Fin (N + 1)) :
    Measurable (fun d : Fin M → Fin (N + 1) → E => retainedCoefficient hN s mesh d i r) := by
  unfold retainedCoefficient
  have hl : Measurable (fun v : Fin (N + 1) → E => lobattoChebyshevCoefficient N v r) :=
    (@measurable_pi_apply _ (fun _ : Fin (N + 1) => E) _ r).comp
      ((lobattoChebyshevCoefficientLinear N :
        (Fin (N + 1) → E) →ₗ[ℝ] (Fin (N + 1) → E)).continuous_of_finiteDimensional.measurable)
  exact hl.comp (approxMeasurable_normalizedNodesVec hN s mesh i)

/-- The auxiliary points `x^{aux}_{ι,r,±}` are measurable in the nodal data. -/
theorem approxMeasurable_auxPoint (Cstar ρ ωp σ : ℝ) (zE : E) (i : Fin M) (r : Fin (N + 1)) :
    Measurable (fun d : Fin M → Fin (N + 1) → E =>
      retainedAuxPoint hN s mesh d Cstar ρ ωp σ zE i r) := by
  unfold retainedAuxPoint retainedScaledCoefficient
  exact measurable_const.add (((approxMeasurable_coefficient hN s mesh i r).const_smul (_ : ℝ)).const_smul
    (_ : ℝ))

end Operator

/-! ### Stored curves and the iterates -/

/-- The σ-algebra of stored curves: the Euler tag or the finite nodal data (as `FineStored`). -/
instance approxStoredSpace (N M : ℕ) : MeasurableSpace (ApproxStored N M ι) :=
  MeasurableSpace.comap
    (Equiv.optionEquivSumPUnit.{0, u} (Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)) inferInstance

theorem approxMeasurable_some {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {d : Ω → Fin M → Fin (N + 1) → E} (hd : Measurable d) :
    Measurable (fun ω => (some (d ω) : ApproxStored N M ι)) := by
  apply measurable_comap_iff.2
  exact measurable_inl.comp hd

variable {N M : ℕ} (hN : 0 < N) (s : ℝ) (mesh : Fin (M + 1) → ℝ)
  {Ω : Type*} [MeasurableSpace Ω]

/-- Reading the stored curve at a time is measurable in the stored data, the starting point and
the cache. -/
theorem approxMeasurable_storedEval {z m : Ω → EuclideanSpace ℝ ι}
    {st : Ω → ApproxStored N M ι} (hz : Measurable z) (hm : Measurable m) (hst : Measurable st)
    (u : ℝ) :
    Measurable (fun ω => approxStoredEval hN s mesh (z ω) (m ω) (st ω) u) := by
  have hequiv : Measurable
      (Equiv.optionEquivSumPUnit.{0, u} (Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)) :=
    Measurable.of_comap_le le_rfl
  have hcorr : Measurable (fun st : ApproxStored N M ι =>
      (match st with
       | none => (0 : EuclideanSpace ℝ ι)
       | some d => retainedCorrection hN s mesh d u)) := by
    have hsum : Measurable (Sum.elim
        (fun d : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι => retainedCorrection hN s mesh d u)
        (fun _ : PUnit => (0 : EuclideanSpace ℝ ι))) :=
      Measurable.sumElim (approxMeasurable_correction hN s mesh u) measurable_const
    have : (fun st : ApproxStored N M ι =>
        (match st with
         | none => (0 : EuclideanSpace ℝ ι)
         | some d => retainedCorrection hN s mesh d u)) =
        Sum.elim (fun d : Fin M → Fin (N + 1) → EuclideanSpace ℝ ι =>
          retainedCorrection hN s mesh d u) (fun _ : PUnit => (0 : EuclideanSpace ℝ ι)) ∘
          (Equiv.optionEquivSumPUnit.{0, u} (Fin M → Fin (N + 1) → EuclideanSpace ℝ ι)) := by
      funext st
      cases st <;> rfl
    rw [this]
    exact hsum.comp hequiv
  have heul : Measurable (fun ω => directEulerCurve s (z ω) (m ω) u) := by
    unfold directEulerCurve
    exact hz.add (hm.const_smul (Real.exp (u - s) - 1))
  exact heul.add (hcorr.comp hst)

/-! ### The estimates and the Picard recurrence -/

section Predictor

variable (branch : Oracle.EstimateBranch) (a : ℝ)
  (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (hscore : Measurable (Function.uncurry score))

include hscore

/-- The value of a posterior mean estimate is measurable in its nominal point and draws. -/
theorem approxMeasurable_estimateValue (u : ℝ) {x g0 g1 : Ω → EuclideanSpace ℝ ι}
    (hx : Measurable x) (hg0 : Measurable g0) (hg1 : Measurable g1) :
    Measurable (fun ω =>
      (Oracle.runEstimate branch (Oracle.normalizedField score) u a (x ω) (g0 ω) (g1 ω)).value) :=
  (Oracle.measurable_runEstimate_value branch (Oracle.measurable_normalizedField hscore)).comp
    ((measurable_const.prodMk measurable_const).prodMk (hx.prodMk (hg0.prodMk hg1)))

variable {z m : Ω → EuclideanSpace ℝ ι}
  {g : Ω → Fin M → Fin (N + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- Every centered nodal estimate of a round is measurable. -/
theorem approxMeasurable_slotValue {st : Ω → ApproxStored N M ι} (hz : Measurable z)
    (hm : Measurable m) (hst : Measurable st)
    (hg : ∀ i j, Measurable (fun ω => g ω i j)) (i : Fin M) (j : Fin (N + 1)) :
    Measurable (fun ω => approxSlotValue hN s mesh (z ω) (m ω) branch a score (st ω) (g ω i j) i j) := by
  unfold approxSlotValue
  have he := approxMeasurable_estimateValue branch a score hscore (retainedNode hN mesh i j)
    (approxMeasurable_storedEval hN s mesh hz hm hst (retainedNode hN mesh i j))
    (measurable_fst.comp (hg i j)) (measurable_snd.comp (hg i j))
  exact he.sub (hm.const_smul (Real.exp (retainedNode hN mesh i j - s)))

/-- The nodal data of a round are measurable (entrywise, hence as a finite array). -/
theorem approxMeasurable_roundData {st : Ω → ApproxStored N M ι} (hz : Measurable z)
    (hm : Measurable m) (hst : Measurable st)
    (hg : ∀ i j, Measurable (fun ω => g ω i j)) :
    Measurable (fun ω => approxRoundData hN s mesh (z ω) (m ω) branch a score (st ω) (g ω)) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
  unfold approxRoundData
  exact approxMeasurable_slotValue hN s mesh branch a score hscore hz hm hst hg _ _

variable {g : Ω → ℕ → Fin M → Fin (N + 1) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- **The stored curve after `K` rounds is measurable** in the starting point, the cache and the
Gaussian arrays. -/
theorem approxMeasurable_storedRecurrence (hz : Measurable z) (hm : Measurable m)
    (hg : ∀ k i j, Measurable (fun ω => g ω k i j)) (K : ℕ) :
    Measurable (fun ω => approxStoredRecurrence hN s mesh (z ω) (m ω) branch a score (g ω) K) := by
  induction K with
  | zero => exact measurable_const
  | succ K ih =>
    exact approxMeasurable_some (approxMeasurable_roundData hN s mesh branch a score hscore hz hm ih
      (fun i j => hg K i j))

/-- The iterate `Z^{[K]}(u)` is measurable. -/
theorem approxMeasurable_picardCurve (hz : Measurable z) (hm : Measurable m)
    (hg : ∀ k i j, Measurable (fun ω => g ω k i j)) (K : ℕ) (u : ℝ) :
    Measurable (fun ω => approxPicardCurve hN s mesh (z ω) (m ω) branch a score (g ω) K u) :=
  approxMeasurable_storedEval hN s mesh hz hm
    (approxMeasurable_storedRecurrence hN s mesh branch a score hscore hz hm hg K) u

variable {gc : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι}

/-- The cached estimate `m̂_s^cache` is measurable in the starting point and its draws. -/
theorem approxMeasurable_cacheValue (hz : Measurable z) (hgc : Measurable gc) :
    Measurable (fun ω => (approxCacheRun s (z ω) branch a score (gc ω)).value) :=
  approxMeasurable_estimateValue branch a score hscore s hz (measurable_fst.comp hgc)
    (measurable_snd.comp hgc)

/-- **The returned record of the predictor program is measurable**: the interpreted result of
`approxPredictorProgram` is the cached estimate together with the stored curve after `K` rounds,
jointly measurable in the starting point and the Gaussian arrays. -/
theorem approxMeasurable_predictorResult (hz : Measurable z) (hgc : Measurable gc)
    (hg : ∀ k i j, Measurable (fun ω => g ω k i j)) (K : ℕ) :
    Measurable (fun ω =>
      ((run score (approxPredictorProgram hN s mesh (z ω) branch a (gc ω) (g ω) K)).1.1.value,
        (run score (approxPredictorProgram hN s mesh (z ω) branch a (gc ω) (g ω) K)).1.2)) := by
  have hc := approxMeasurable_cacheValue s branch a score hscore hz hgc
  simp only [run_approxPredictorProgram]
  exact hc.prodMk (approxMeasurable_storedRecurrence hN s mesh branch a score hscore hz hc hg K)

/-- The curve returned by the predictor program, read at any real time, is measurable. -/
theorem approxMeasurable_predictorCurve (hz : Measurable z) (hgc : Measurable gc)
    (hg : ∀ k i j, Measurable (fun ω => g ω k i j)) (K : ℕ) (u : ℝ) :
    Measurable (fun ω =>
      approxStoredEval hN s mesh (z ω)
        (run score (approxPredictorProgram hN s mesh (z ω) branch a (gc ω) (g ω) K)).1.1.value
        (run score (approxPredictorProgram hN s mesh (z ω) branch a (gc ω) (g ω) K)).1.2 u) := by
  have hc := approxMeasurable_cacheValue s branch a score hscore hz hgc
  simp only [run_approxPredictorProgram]
  exact approxMeasurable_storedEval hN s mesh hz hc
    (approxMeasurable_storedRecurrence hN s mesh branch a score hscore hz hc hg K) u

end Predictor

end SqrtDiffusion.Algorithm.Execution
