import SqrtDiffusion.Simulation.DriftEstimatorProperties
import SqrtDiffusion.Simulation.SharedEndpointIncrements

/-! Adapted reconstruction of the actual guarded drift terms. -/
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace SqrtDiffusion.Simulation

lemma sum_fin_adjacent_sub {E : Type*} [AddCommGroup E] (m : ℕ) (v : Fin (m+1) → E) :
    ∑ k : Fin m, (v k.succ - v k.castSucc) = v (Fin.last m) - v 0 := by
  have h₁ := Fin.sum_univ_succ v
  have h₂ := Fin.sum_univ_castSucc v
  rw [Finset.sum_sub_distrib]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [add_comm] using h₁.symm.trans h₂

/-- A query point from precisely the increments preceding its forward factor. -/
def driftPrefixPoint (d n : ℕ) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (t : Fin n → ℝ) (j : Fin n) (K : Fin (j.val+1) → EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x + ∑ k : Fin (j.val+1),
    let l : Fin (n+1) := ⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ j.isLt)⟩
    Real.sqrt (2 * (bridgeGrid n h t l.succ - bridgeGrid n h t l.castSucc)) • K k

lemma bridgeCompletePoints_prefix (d n : ℕ) {h : ℝ} (hh : 0 < h)
    (x y : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) (ht : t ∈ orderedTimes n h)
    (z : BridgePoints d n) (j : Fin n) :
    driftPrefixPoint d n h x t j (fun k =>
      let l : Fin (n+1) := ⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ j.isLt)⟩
      (Real.sqrt (2 * (bridgeGrid n h t l.succ - bridgeGrid n h t l.castSucc)))⁻¹ •
        (bridgeCompletePoints n x y z l.succ - bridgeCompletePoints n x y z l.castSucc)) = z j := by
  unfold driftPrefixPoint
  simp only
  have hc (k : Fin (j.val+1)) :
      Real.sqrt (2 * (bridgeGrid n h t (⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ j.isLt)⟩ : Fin (n+1)).succ -
          bridgeGrid n h t (⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ j.isLt)⟩ : Fin (n+1)).castSucc)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (mul_pos zero_lt_two (bridgeGrid_gap_pos n hh ht _)))
  simp_rw [smul_smul, mul_inv_cancel₀ (hc _), one_smul]
  have hs := sum_fin_adjacent_sub (j.val+1)
    (fun k : Fin (j.val+2) => bridgeCompletePoints n x y z
      ⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ (Nat.succ_lt_succ j.isLt))⟩)
  convert congrArg (fun w => x + w) hs using 1 <;>
    simp [bridgeCompletePoints, Fin.cons, Fin.snoc]

lemma measurable_driftPrefixPoint {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    (j : Fin n) {h : Ω → ℝ} {x : Ω → EuclideanSpace ℝ (Fin d)}
    {t : Ω → Fin n → ℝ} {K : Ω → Fin (j.val+1) → EuclideanSpace ℝ (Fin d)}
    (hh : Measurable h) (hx : Measurable x) (ht : Measurable t) (hK : Measurable K) :
    Measurable (fun ω => driftPrefixPoint d n (h ω) (x ω) (t ω) j (K ω)) := by
  apply hx.add
  apply Finset.measurable_sum
  intro k _
  exact ((((measurable_pi_apply _).comp (measurable_bridgeGrid_joint n hh ht)).sub
    ((measurable_pi_apply _).comp (measurable_bridgeGrid_joint n hh ht))).const_mul 2).sqrt.smul
      ((measurable_pi_apply k).comp hK)

/-- Coefficient on initial Gaussian and the strict prefix of the remaining Gaussians. -/
def driftPrefixCoefficient (d n : ℕ) (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin n)
    (q : ((Fin n → ℝ) × EuclideanSpace ℝ (Fin d)) ×
      (Fin j.val → EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  f (q.1.1 j) (driftPrefixPoint d n h x q.1.1 j (Fin.cons q.1.2 q.2))

lemma sharedBatch_point_eq_prefix {d r : ℕ} {ν : Fin r → ℕ} {h : ℝ}
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) (i : Fin r) (j : Fin (ν i)) :
    ((sharedBatch d ν h x F s).2 i).2 j =
      driftPrefixPoint d (ν i) h x ((sharedBatch d ν h x F s).2 i).1 j
        (fun k => sharedBatchIncrements d ν h x F i s ⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ j.isLt)⟩) := by
  exact (bridgeCompletePoints_prefix d (ν i) hs.1 x _ _
    (sharedBatch_times_mem_orderedTimes x F hs i) _ j).symm

/-- The algebraic product uses only the selected order's earlier Gaussian coordinates. -/
def driftPrefixProduct (d n : ℕ) (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ)
    (K : BridgeVectorSeed d (n+1)) : ℝ :=
  ∏ j : Fin n, ⟪f (t j) (driftPrefixPoint d n h x t j
    (fun k => K ⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ j.isLt)⟩)), K j.succ⟫ / Real.sqrt 2

lemma driftBaseTerm_eq_prefix_of_valid {d r : ℕ} {ν : Fin r → ℕ} (f : DriftFunction d)
    {h : ℝ} (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) {s : SharedSeed d ν}
    (hs : sharedValid d ν h s.2) (i : Fin r) :
    driftBaseTerm d ν f h x F s i = simplexNormalizer (ν i) h *
      driftPrefixProduct d (ν i) f h x ((sharedBatch d ν h x F s).2 i).1
        (sharedBatchIncrements d ν h x F i s) := by
  rw [driftBaseTerm_eq, ite_eq_left hs, driftOrderEval_formula]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [sharedBatch_point_eq_prefix x F hs i j]
  rfl

lemma driftBaseTerm_ae_eq_prefix (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (f : DriftFunction d)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν)
    (i : Fin r) :
    (fun s => driftBaseTerm d ν f h x F s i) =ᵐ[sharedSeedLaw d ν]
      (fun s => simplexNormalizer (ν i) h *
        driftPrefixProduct d (ν i) f h x ((sharedBatch d ν h x F s).2 i).1
          (sharedBatchIncrements d ν h x F i s)) := by
  filter_upwards [sharedSeed_valid_ae d ν hh] with s hs
  exact driftBaseTerm_eq_prefix_of_valid f x F hs i

lemma measurable_driftPrefixCoefficient (d n : ℕ) (f : DriftFunction d)
    (hf : Measurable (Function.uncurry f)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin n) :
    Measurable (driftPrefixCoefficient d n f h x j) := by
  unfold driftPrefixCoefficient
  apply hf.comp (f := fun q : ((Fin n → ℝ) × EuclideanSpace ℝ (Fin d)) ×
      (Fin j.val → EuclideanSpace ℝ (Fin d)) =>
    (q.1.1 j, driftPrefixPoint d n h x q.1.1 j (Fin.cons q.1.2 q.2)))
  apply Measurable.prodMk
  · exact (measurable_pi_apply j).comp measurable_fst.fst
  · apply measurable_driftPrefixPoint d n j measurable_const measurable_const
      measurable_fst.fst
    apply Measurable.of_eval
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact measurable_fst.snd
    · exact (measurable_pi_apply l).comp measurable_snd

lemma norm_driftPrefixCoefficient_le (d n : ℕ) (f : DriftFunction d) {β : ℝ}
    (hf : ∀ t z, ‖f t z‖ ≤ β) (h : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (j : Fin n) (q : ((Fin n → ℝ) × EuclideanSpace ℝ (Fin d)) ×
      (Fin j.val → EuclideanSpace ℝ (Fin d))) :
    ‖driftPrefixCoefficient d n f h x j q‖ ≤ β := hf _ _

lemma driftPrefixProduct_eq_adapted (d n : ℕ) (f : DriftFunction d) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ)
    (K : BridgeVectorSeed d (n+1)) :
    driftPrefixProduct d n f h x t K =
      ∏ j : Fin n, ⟪driftPrefixCoefficient d n f h x j
        ((t, K 0), fun k => K (⟨k.val, Nat.lt_trans k.isLt j.isLt⟩ : Fin n).succ),
        K j.succ⟫ / Real.sqrt 2 := by
  apply Finset.prod_congr rfl
  intro j _
  unfold driftPrefixCoefficient
  have he : (fun k : Fin (j.val+1) =>
      K ⟨k.val, Nat.lt_trans k.isLt (Nat.succ_lt_succ j.isLt)⟩) =
      Fin.cons (K 0) (fun k : Fin j.val =>
        K (⟨k.val, Nat.lt_trans k.isLt j.isLt⟩ : Fin n).succ) := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k <;> rfl
  rw [he]

/-- Actual selected time data and the initial Gaussian form the base of the adapted product. -/
def sharedBatchAdaptedCoordinates (d : ℕ) {r : ℕ} (ν : Fin r → ℕ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν) (i : Fin r)
    (s : SharedSeed d ν) :
    ((Fin (ν i) → ℝ) × EuclideanSpace ℝ (Fin d)) × BridgeVectorSeed d (ν i) :=
  ((((sharedBatch d ν h x F s).2 i).1, sharedBatchIncrements d ν h x F i s 0),
    Fin.tail (sharedBatchIncrements d ν h x F i s))

lemma sharedBatchAdaptedCoordinates_preserving (d : ℕ) {r : ℕ} (ν : Fin r → ℕ)
    {h : ℝ} (hh : 0 < h) (x : EuclideanSpace ℝ (Fin d)) (F : SharedOutput d ν)
    (i : Fin r) :
    MeasurePreserving (sharedBatchAdaptedCoordinates d ν h x F i) (sharedSeedLaw d ν)
      (((simplexMeasure (ν i) h).prod (stdGaussian (EuclideanSpace ℝ (Fin d)))).prod
        (bridgeVectorLaw d (ν i))) := by
  let (j : Fin r) : IsProbabilityMeasure (simplexMeasure (ν j) h) :=
    isProbabilityMeasure_simplexMeasure (ν j) hh
  have hq : MeasurePreserving (fun s : SharedSeed d ν =>
      ((fun j => ((sharedBatch d ν h x F s).2 j).1), sharedBatchIncrements d ν h x F i s))
      (sharedSeedLaw d ν)
      ((Measure.pi fun j => simplexMeasure (ν j) h).prod (bridgeVectorLaw d (ν i+1))) := by
    refine ⟨?_, sharedBatch_all_times_increments_law d ν hh x F i⟩
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      exact ((measurable_pi_apply j).comp
        (measurable_sharedBatch d ν measurable_const measurable_const measurable_const
          measurable_id).snd).fst
    · exact measurable_sharedBatchIncrements d ν i measurable_const measurable_const
        measurable_const measurable_id
  have he := (measurePreserving_eval (fun j => simplexMeasure (ν j) h) i).prod
    (bridgeVector_head_tail_preserving d (ν i))
  have ha := (measurePreserving_prodAssoc (simplexMeasure (ν i) h)
    (stdGaussian (EuclideanSpace ℝ (Fin d))) (bridgeVectorLaw d (ν i))).symm
  exact ha.comp (he.comp hq)

end SqrtDiffusion.Simulation
