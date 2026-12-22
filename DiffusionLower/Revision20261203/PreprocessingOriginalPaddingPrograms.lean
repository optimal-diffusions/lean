import DiffusionLower.Revision20261203.PreprocessingOriginalPaddingData
import DiffusionLower.Revision20261203.PreprocessingUnitDilationPrograms

/-! Exact original-query simulation when the last block of the target
is deterministically zero. The perpendicular score is algebraic; no
additional calls are made. The extra observed data is kept in the
saved state, so no synthetic observation is silently redrawn. -/
open MeasureTheory ProbabilityTheory Set SqrtDiffusion
open scoped ENNReal
namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2700000

variable {m p N : ℕ} {esc : ℝ} {Ω Λ S : Type*}
  [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]

def originalPadPrepObserve :
    PairData m N × (PairData p N × Ω) → PairData (m+p) N × Ω :=
  fun x => (originalPadDataset m p N (x.1,x.2.1),x.2.2)

theorem originalPadPrepObserve_measurable :
    Measurable (originalPadPrepObserve (m:=m) (p:=p) (N:=N) (Ω:=Ω)) :=
  ((originalPadDataset_measurable m p N).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)

def originalPadFreshObserve :
    (PairData m N × (PairData (m+p) N × S)) × Λ → (PairData (m+p) N × S) × Λ :=
  fun x => (x.1.2,x.2)

theorem originalPadFreshObserve_measurable :
    Measurable (originalPadFreshObserve (m:=m) (p:=p) (N:=N) (Λ:=Λ) (S:=S)) :=
  (measurable_snd.comp measurable_fst).prodMk measurable_snd

private def tagSavedData (A : Algorithm (PairData (m+p) N × Ω) (PositiveQuery m) (Euc m) S) :
    Algorithm (PairData (m+p) N × Ω) (PositiveQuery m) (Euc m) (PairData (m+p) N × S) where
  query := A.query
  stop := A.stop
  out n v a := (v.1,A.out n v a)
  measurable_query := A.measurable_query
  measurable_stop := A.measurable_stop
  measurable_out n := (measurable_fst.comp measurable_fst).prodMk (A.measurable_out n)

private theorem tagSavedData_count (A : Algorithm (PairData (m+p) N × Ω) (PositiveQuery m) (Euc m) S)
    (f : PositiveQuery m → Euc m) (u : PairData (m+p) N × Ω) :
    (tagSavedData A).queryCount f u=A.queryCount f u := rfl

private theorem tagSavedData_result (A : Algorithm (PairData (m+p) N × Ω) (PositiveQuery m) (Euc m) S)
    (f : PositiveQuery m → Euc m) (u : PairData (m+p) N × Ω) :
    (tagSavedData A).result f u=(u.1,A.result f u) := rfl

def originalPadNativePrep (A : OriginalPrep (m+p) N Ω S) :
    OriginalPrep m N (PairData p N × Ω) (PairData (m+p) N × S) :=
  pullbackAlgorithmSeed
    (tagSavedData (A.simulate (fun q => originalPadReply m p q.1 q.2) (originalPadQuery m p)
      (originalPadQuery_measurable m p) (originalPadReply_measurable m p) id measurable_id))
    originalPadPrepObserve originalPadPrepObserve_measurable

def originalPadNativeFresh (F : OriginalFresh (m+p) N S Λ) :
    OriginalFresh m N (PairData (m+p) N × S) Λ :=
  pullbackAlgorithmSeed
    (F.simulate (fun q => originalPadReply m p q.1 q.2) (originalPadQuery m p)
      (originalPadQuery_measurable m p) (originalPadReply_measurable m p)
      (Dense.projection (originalPadDim m p)) (Dense.projection (originalPadDim m p)).measurable)
    originalPadFreshObserve originalPadFreshObserve_measurable

private theorem count_simulate_exact {D Q' Q R' R U V : Type*}
    [MeasurableSpace D] [MeasurableSpace Q'] [MeasurableSpace Q] [MeasurableSpace R'] [MeasurableSpace R]
    [MeasurableSpace U] [MeasurableSpace V]
    (A : Algorithm D Q R U) (d : Q × R' → R) (r : Q → Q') (hr : Measurable r) (hd : Measurable d)
    (o : U → V) (ho : Measurable o) (f : Q' → R') (u : D) :
    (A.simulate d r hr hd o ho).queryCount f u=A.queryCount (fun q => d (q,f (r q))) u := by
  classical
  unfold Algorithm.queryCount
  apply tsum_congr
  intro n
  have h : (A.simulate d r hr hd o ho).Active f u n↔A.Active (fun q => d (q,f (r q))) u n := by
    simp only [Algorithm.Active,Algorithm.stopped_simulate]
  simp only [h]

theorem originalPad_counts_and_output (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc)
    (A : OriginalPrep (m+p) N Ω S) (F : OriginalFresh (m+p) N S Λ)
    (x : PairData m N × (PairData p N × Ω)) (l : Λ) :
    let J := originalPadUnitInput hm I
    let y := originalPadPrepObserve x
    let A' := originalPadNativePrep A
    let F' := originalPadNativeFresh F
    let U := A.result J.positiveOracle y
    let W := A'.result I.positiveOracle x
    W=(y.1,U) ∧
      A'.queryCount I.positiveOracle x=A.queryCount J.positiveOracle y ∧
      F'.queryCount I.positiveOracle ((x.1,W),l)=F.queryCount J.positiveOracle ((y.1,U),l) ∧
      F'.result I.positiveOracle ((x.1,W),l)=
        Dense.projection (originalPadDim m p) (F.result J.positiveOracle ((y.1,U),l)) := by
  intro J y A' F' U W
  have hJ : J.positiveOracle=fun q => originalPadReply m p q (I.positiveOracle (originalPadQuery m p q)) :=
    originalPadUnitInput_oracle hm I
  have hW : W=(y.1,U) := by
    unfold W A' originalPadNativePrep U
    simp only [pullbackAlgorithmSeed_result,tagSavedData_result,Algorithm.result_simulate,id_eq,hJ]
    rfl
  refine ⟨hW,?_,?_,?_⟩
  · unfold A' originalPadNativePrep
    simp only [pullbackAlgorithmSeed_count,tagSavedData_count,count_simulate_exact,hJ]
    rfl
  · rw [hW]
    unfold F' originalPadNativeFresh
    simp only [pullbackAlgorithmSeed_count,count_simulate_exact,hJ]
    rfl
  · rw [hW]
    unfold F' originalPadNativeFresh
    simp only [pullbackAlgorithmSeed_result,Algorithm.result_simulate,hJ]
    rfl

theorem originalPad_target_projection (hm : 0<m) (I : OriginalPaddableUnitInput m (m+p) esc) :
    ((originalPadUnitInput hm I).target).map (Dense.projection (originalPadDim m p))=smoothed I.prior 1 := by
  have h := Dense.smoothed_map_localPoint (originalPadDim m p) (lambda:=1) (t:=1)
    zero_lt_one zero_lt_one I.prior
  change (smoothed (Dense.embeddedPrior (originalPadDim m p) 1 I.prior) 1).map _=_
  have he : Dense.localPoint (originalPadDim m p) 1=(Dense.projection (originalPadDim m p) : Euc (m+p) → Euc m) := by
    funext x
    simp only [Dense.localPoint,inv_one,one_smul]
  rw [he] at h
  simpa only [Dense.localVariance,one_pow,div_one] using h

end
end DiffusionLower.Revision20261203
