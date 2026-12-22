import SqrtDiffusion.CurrentUpper.SourceNativePredictor
import SqrtDiffusion.CurrentUpper.CorrectorCurveMean

/-! The actual retained raw predictor table determines the complete
right-cell correction force and the original source reference mean. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Digestion SqrtDiffusion.Corrector.November
open SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Algorithm.Execution ScoreProgram
variable {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem source_cachedTable_datum (m : NodalMesh r) (z cache : E)
    (O : ℕ → E → E) (tab : ℕ → E) (N : ℕ)
    (htab : ∀ k < N,tab k=datum m cache O (history m z cache O N) k)
    {i k : ℕ} (hi : i < N) (hk : k ≤ i) (live : ℕ → E) :
    datum m cache (cachedTableOracle m cache tab) live k=datum m cache O (history m z cache O i) k := by
  by_cases h0 : k=0
  · subst k; rfl
  · simp only [datum,h0,ite_false,cachedTableOracle,add_sub_cancel_right]
    rw [htab k (hk.trans_lt hi)]
    simp only [datum,h0,ite_false,history_eq_position m z cache O (hk.trans hi.le),history_eq_position m z cache O hk]

theorem source_cachedTable_history (m : NodalMesh r) (z cache : E)
    (O : ℕ → E → E) (tab : ℕ → E) (N : ℕ)
    (htab : ∀ k < N,tab k=datum m cache O (history m z cache O N) k)
    {i : ℕ} (hi : i ≤ N) :
    history m z cache (cachedTableOracle m cache tab) i=history m z cache O i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hlt : i < N:=by omega
    simp only [history]
    rw [ih hlt.le]
    by_cases hs : i < m.startup
    · simp only [hs,ite_true]
    · simp only [hs,ite_false]
      simp_rw [source_cachedTable_datum m z cache O tab N htab hlt (m.prior i _) (history m z cache O i)]

theorem source_cachedTable_cells (m : NodalMesh r) (w : CellWeights m) (z cache : E)
    (O : ℕ → E → E) (tab : ℕ → E) (N : ℕ)
    (htab : ∀ k < N,tab k=datum m cache O (history m z cache O N) k)
    {i : ℕ} (hi : i < N) :
    causalPoint m w z cache (cachedTableOracle m cache tab) i=causalPoint m w z cache O i ∧
      causalVelocity m w z cache (cachedTableOracle m cache tab) i=causalVelocity m w z cache O i := by
  have hp : position m z cache (cachedTableOracle m cache tab) i=position m z cache O i:=
    congrFun (source_cachedTable_history m z cache O tab N htab hi.le) i
  have hd (j : Fin (r+1)):=source_cachedTable_datum m z cache O tab N htab hi (m.prior i j)
    (history m z cache (cachedTableOracle m cache tab) i)
  constructor
  · funext t
    simp only [causalPoint,cellPosition]
    simp_rw [hp,hd]
  · funext t
    simp only [causalVelocity,cellVelocity]
    simp_rw [hd]

theorem source_nativeRightGlue_congr (clock : ℕ → ℝ) (a b : ℕ → ℝ → E) (z : E) (N : ℕ)
    (he : ∀ i < N,a i=b i) : rightGlue clock a z N=rightGlue clock b z N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    funext t
    simp only [rightGlue,ih (fun i hi => he i (by omega)),he N (Nat.lt_succ_self N)]

theorem source_cachedTable_force (m : NodalMesh r) (w : CellWeights m) (z cache : E)
    (O : ℕ → E → E) (tab : ℕ → E) (N : ℕ) (eta : ℝ)
    (htab : ∀ k < N,tab k=datum m cache O (history m z cache O N) k) :
    computedGuideForceRight m w z cache (cachedTableOracle m cache tab) N eta=
      computedGuideForceRight m w z cache O N eta := by
  have hv:=source_nativeRightGlue_congr m.time
    (causalVelocity m w z cache (cachedTableOracle m cache tab)) (causalVelocity m w z cache O) 0 N
    (fun i hi => (source_cachedTable_cells m w z cache O tab N htab hi).2)
  unfold computedGuideForceRight
  rw [hv]

theorem source_computedMean_eq_curve (m : NodalMesh r) (w : CellWeights m) (z cache : E)
    (O : ℕ → E → E) (N : ℕ) (eta : ℝ) (hzero : m.time 0=0) (hclock : ∀ i,m.time i<m.time (i+1)) :
    computedGuideMean m w z cache O N eta=
      sourceCurveMean eta cache (sourceRightGlue m.time (causalPoint m w z cache O) z N) := by
  have hp : sourceRightGlue m.time (causalPoint m w z cache O) z N=
      glue m.time (causalPoint m w z cache O) z N:=
    (sourceRightGlue_eq_native _ _ _ _).trans (rightGlue_causalPoint_eq m w z cache O hzero hclock N)
  funext t
  have he : Real.exp (-eta*t)*Real.exp (lag eta t)=Real.exp ((1-2*eta)*t):=by
    rw [←Real.exp_add]
    unfold lag
    congr 1
    ring
  unfold computedGuideMean guidingMeanFromDisplacement gaussianReferenceMean sourceCurveMean euler
  rw [hp]
  simp only [smul_add,smul_sub,smul_smul,sub_smul]
  rw [he]
  module

theorem sourceNativeTable_represents_force_mean (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (s a eta : ℝ) (z cache : E) (tape : ℕ → E) (score : ℝ → E → E)
    (hzero : m.time 0=0) (hclock : ∀ i,m.time i<m.time (i+1)) :
    let O:=sourceOracle m cache (sourceGaussianValue m s a cache tape (SqrtDiffusion.Oracle.normalizedField score))
    let res:=(ScoreProgram.run score (digestionPredictorTree m z cache
      (paidGaussianNode m s a cache (sourcePhysicalNodeNoise m tape)) N)).1
    computedGuideForceRight m w z cache (cachedTableOracle m cache res.2) N eta=
        boundedGuideForce eta cache (sourceRightGlue m.time (causalVelocity m w z cache O) 0 N) ∧
      computedGuideMean m w z cache (cachedTableOracle m cache res.2) N eta=
        sourceCurveMean eta cache (sourceRightGlue m.time (causalPoint m w z cache O) z N) := by
  intro O res
  have ht:=(sourceNativePredictor_represents m s a z cache tape score N).2
  refine ⟨?_,?_⟩
  · rw [source_cachedTable_force m w z cache O res.2 N eta ht]
    unfold computedGuideForceRight boundedGuideForce
    rw [sourceRightGlue_eq_native]
  · exact (paidTable_represents_guides m w z cache O res.2 N eta ht).1.trans
      (source_computedMean_eq_curve m w z cache O N eta hzero hclock)

end SqrtDiffusion.CurrentUpper
