import SqrtDiffusion.Diffusion.BrownianPredictableVariance

/-! # Actual finite predictable scalar sums and their energy

The prefix index includes zero and the terminal node. Original absolute times,
full labels and repeated nodes are retained.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian
open scoped RealInnerProductSpace ENNReal

/-- Scalar prefix sum over the original finite draw ordinals. -/
def brownianScalarPrefix {Ω : Type*} {N : ℕ} (U : Fin N → Ω → ℝ) (k : Fin (N+1)) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.val<k.val),U j ω

private theorem scalarPrefix_succ {Ω : Type*} {N : ℕ} (U : Fin N → Ω → ℝ) (j : Fin N) (ω : Ω) :
    brownianScalarPrefix U j.succ ω=brownianScalarPrefix U j.castSucc ω+U j ω := by
  classical
  have he : Finset.univ.filter (fun i : Fin N => i.val<j.succ.val)=
      insert j (Finset.univ.filter (fun i : Fin N => i.val<j.castSucc.val)) := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Fin.val_succ,Fin.val_castSucc]
    constructor
    · intro hi
      by_cases hij : i=j
      · exact Or.inl hij
      · exact Or.inr (by have hn : i.val≠j.val := fun e => hij (Fin.ext e); omega)
    · intro hi
      rcases hi with rfl|hi <;> omega
  have hj : j∉Finset.univ.filter (fun i : Fin N => i.val<j.castSucc.val) := by simp
  simp only [brownianScalarPrefix,he,Finset.sum_insert hj]
  exact add_comm _ _

variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ} {N : ℕ}
variable (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
variable (times : Fin (N+1) → Icc a b) (htimes : Monotone times)
variable (theta : Fin N → H × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (htheta : ∀ j,Measurable[brownianHistoryFiltration hab (times j.castSucc)] (theta j))
variable (K : ℝ) (hK : 0≤K) (hbound : ∀ j ω,‖theta j ω‖≤K)

def brownianPredictableSum (k : Fin (N+1)) : H × VectorPath a b ι → ℝ :=
  brownianScalarPrefix (fun j => brownianPredictableIncrement (times j.castSucc) (times j.succ) (theta j)) k

def brownianPredictableEnergy (k : Fin (N+1)) : H × VectorPath a b ι → ℝ :=
  brownianScalarPrefix (fun j ω => ‖theta j ω‖^2*((times j.succ).val-(times j.castSucc).val)) k

omit [MeasurableSpace H] in
@[simp] theorem brownianPredictableSum_zero (ω : H × VectorPath a b ι) :
    brownianPredictableSum times theta 0 ω=0 := by simp [brownianPredictableSum,brownianScalarPrefix]

omit [MeasurableSpace H] in
@[simp] theorem brownianPredictableEnergy_zero (ω : H × VectorPath a b ι) :
    brownianPredictableEnergy times theta 0 ω=0 := by simp [brownianPredictableEnergy,brownianScalarPrefix]

omit [MeasurableSpace H] in
theorem brownianPredictableSum_succ (j : Fin N) (ω : H × VectorPath a b ι) :
    brownianPredictableSum times theta j.succ ω=brownianPredictableSum times theta j.castSucc ω+
      brownianPredictableIncrement (times j.castSucc) (times j.succ) (theta j) ω := scalarPrefix_succ _ j ω

omit [MeasurableSpace H] in
theorem brownianPredictableEnergy_succ (j : Fin N) (ω : H × VectorPath a b ι) :
    brownianPredictableEnergy times theta j.succ ω=brownianPredictableEnergy times theta j.castSucc ω+
      ‖theta j ω‖^2*((times j.succ).val-(times j.castSucc).val) := scalarPrefix_succ _ j ω

include htimes htheta in
theorem measurable_brownianPredictableSum_at (k : Fin (N+1)) :
    Measurable[brownianHistoryFiltration hab (times k)] (brownianPredictableSum times theta k) := by
  unfold brownianPredictableSum brownianScalarPrefix
  apply Finset.measurable_sum
  intro j hj
  have hjk : j.succ≤k := by have := (Finset.mem_filter.mp hj).2; change j.val+1≤k.val; omega
  exact (measurable_brownianPredictableIncrement_at hab (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _))
    (theta j) (htheta j)).mono ((brownianHistoryFiltration hab).mono (htimes hjk)) le_rfl

include htimes htheta in
theorem measurable_brownianPredictableEnergy_at (k : Fin (N+1)) :
    Measurable[brownianHistoryFiltration hab (times k)] (brownianPredictableEnergy times theta k) := by
  let : MeasurableSpace (H × VectorPath a b ι) := brownianHistoryFiltration hab (times k)
  unfold brownianPredictableEnergy brownianScalarPrefix
  apply Finset.measurable_sum
  intro j hj
  have hjk : j.castSucc≤k := by have := (Finset.mem_filter.mp hj).2; change j.val≤k.val; omega
  exact (((htheta j).mono ((brownianHistoryFiltration hab).mono (htimes hjk)) le_rfl).norm.pow_const 2).mul_const _

include htheta hK hbound in
theorem memLp_brownianPredictableSum_two (k : Fin (N+1)) :
    MemLp (brownianPredictableSum times theta k) 2 (μ.prod (vectorPathLaw hab ι)) := by
  unfold brownianPredictableSum brownianScalarPrefix
  exact memLp_finsetSum _ (fun j _ => memLp_brownianPredictableIncrement_two (t := times j.succ)
    hab μ (theta j) (htheta j) K hK (hbound j))

include htheta hbound in
theorem integrable_brownianPredictableEnergy (k : Fin (N+1)) :
    Integrable (brownianPredictableEnergy times theta k) (μ.prod (vectorPathLaw hab ι)) := by
  unfold brownianPredictableEnergy brownianScalarPrefix
  apply integrable_finsetSum
  intro j _
  have hm := (htheta j).mono ((brownianHistoryFiltration hab).le (times j.castSucc)) le_rfl
  have hL : MemLp (theta j) 2 (μ.prod (vectorPathLaw hab ι)) :=
    MemLp.of_bound hm.aestronglyMeasurable K (Filter.Eventually.of_forall (hbound j))
  exact (hL.integrable_norm_pow (by decide : 2≠0)).mul_const _

include htimes htheta hK hbound in
theorem integral_brownianPredictableSum (k : Fin (N+1)) :
    (∫ ω,brownianPredictableSum times theta k ω ∂μ.prod (vectorPathLaw hab ι))=0 := by
  unfold brownianPredictableSum brownianScalarPrefix
  rw [integral_finsetSum _ (fun j _ =>
    (memLp_brownianPredictableIncrement_two (t := times j.succ) hab μ (theta j) (htheta j) K hK (hbound j)).integrable (by norm_num))]
  apply Finset.sum_eq_zero
  intro j _
  have hc := (brownianHistory_predictable_crossTerm hab μ (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _))
    (theta j) (htheta j) K hK (hbound j) (fun _=>1) measurable_const (memLp_const 1)).2
  simpa only [one_mul] using hc

omit [MeasurableSpace H] in
include htimes hK hbound in
theorem brownianPredictableEnergy_bounds (hfirst : (times 0).val=a) (k : Fin (N+1))
    (ω : H × VectorPath a b ι) :
    0≤brownianPredictableEnergy times theta k ω ∧
    brownianPredictableEnergy times theta k ω≤K^2*((times k).val-a) := by
  refine Fin.induction ?_ (fun j ih => ?_) k
  · simp [brownianPredictableEnergy,brownianScalarPrefix,hfirst]
  · change 0≤brownianScalarPrefix _ j.succ ω ∧ brownianScalarPrefix _ j.succ ω≤_
    rw [scalarPrefix_succ]
    have hgap : 0≤(times j.succ).val-(times j.castSucc).val :=
      sub_nonneg.mpr (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _))
    have hs : ‖theta j ω‖^2≤K^2 := (sq_le_sq₀ (norm_nonneg _) hK).mpr (hbound j ω)
    refine ⟨add_nonneg ih.1 (mul_nonneg (sq_nonneg _) hgap),?_⟩
    calc
      _ ≤ K^2*((times j.castSucc).val-a)+K^2*((times j.succ).val-(times j.castSucc).val) :=
        add_le_add ih.2 (mul_le_mul_of_nonneg_right hs hgap)
      _ = _ := by ring

include htimes htheta hK hbound in
/-- Exact prefix isometry, from actual full earlier-L2 orthogonality and one-step covariance. -/
theorem integral_brownianPredictableSum_sq (k : Fin (N+1)) :
    (∫ ω,(brownianPredictableSum times theta k ω)^2 ∂μ.prod (vectorPathLaw hab ι))=
      ∫ ω,brownianPredictableEnergy times theta k ω ∂μ.prod (vectorPathLaw hab ι) := by
  refine Fin.induction ?_ (fun j ih => ?_) k
  · simp [brownianPredictableSum,brownianPredictableEnergy,brownianScalarPrefix]
  · let I := brownianPredictableSum times theta j.castSucc
    let X := brownianPredictableIncrement (times j.castSucc) (times j.succ) (theta j)
    have hI := memLp_brownianPredictableSum_two hab μ times theta htheta K hK hbound j.castSucc
    have hX := memLp_brownianPredictableIncrement_two (t := times j.succ) hab μ (theta j) (htheta j) K hK (hbound j)
    have hIsq : Integrable (fun ω => I ω^2) (μ.prod (vectorPathLaw hab ι)) :=
      (memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
    have hXsq : Integrable (fun ω => X ω^2) (μ.prod (vectorPathLaw hab ι)) :=
      (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX
    have hprod : Integrable (fun ω => I ω*X ω) (μ.prod (vectorPathLaw hab ι)) := hI.integrable_mul hX
    have hc := (brownianHistory_predictable_crossTerm hab μ
      (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _)) (theta j) (htheta j) K hK (hbound j)
      I (measurable_brownianPredictableSum_at hab times htimes theta htheta j.castSucc) hI).2
    have hv := integral_brownianPredictableIncrement_sq hab μ
      (htimes (show j.castSucc≤j.succ by exact Nat.le_succ _)) (theta j) (htheta j) K hK (hbound j)
    have hthetaL : MemLp (theta j) 2 (μ.prod (vectorPathLaw hab ι)) :=
      MemLp.of_bound ((htheta j).mono ((brownianHistoryFiltration hab).le (times j.castSucc)) le_rfl).aestronglyMeasurable
        K (Filter.Eventually.of_forall (hbound j))
    have he : (fun ω => (brownianPredictableSum times theta j.succ ω)^2)=
        fun ω => I ω^2+2*(I ω*X ω)+X ω^2 := by
      funext ω
      unfold brownianPredictableSum
      rw [scalarPrefix_succ]
      change (I ω+X ω)^2=_
      ring
    rw [he,integral_add (f := fun ω => I ω^2+2*(I ω*X ω)) (g := fun ω => X ω^2)
      (hIsq.add (hprod.const_mul 2)) hXsq,
      integral_add (f := fun ω => I ω^2) (g := fun ω => 2*(I ω*X ω)) hIsq (hprod.const_mul 2),
      integral_const_mul,hc,mul_zero,add_zero,ih,hv]
    have hE : (fun ω => brownianPredictableEnergy times theta j.succ ω)=
        fun ω => brownianPredictableEnergy times theta j.castSucc ω+
          ‖theta j ω‖^2*((times j.succ).val-(times j.castSucc).val) := by
      funext ω
      exact scalarPrefix_succ _ j ω
    rw [hE,integral_add (integrable_brownianPredictableEnergy hab μ times theta htheta K hbound j.castSucc)
      ((hthetaL.integrable_norm_pow (by decide : 2≠0)).mul_const _),integral_mul_const]
    ring

end SqrtDiffusion.Diffusion
