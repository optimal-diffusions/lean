import SqrtDiffusion.Algorithm.DigestionRightProgram
import SqrtDiffusion.Algorithm.DigestionNativePaidLaw

/-! Joint Borel measurability of the literal right-cell tape, including its
values on the exceptional seams (not replaced by a left-cell modification). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Corrector.November SqrtDiffusion.Corrector.RemainingDrift
open SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
namespace SqrtDiffusion.Algorithm.Digestion

local notation "V[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "Seed" => OneCoin.Seed

theorem measurable_rightGlue_label {L V : Type} [MeasurableSpace L] [MeasurableSpace V]
    (clock : ℕ → ℝ) (cell : L → ℕ → ℝ → V) (initial : L → V) (hi : Measurable initial)
    (hj : ∀ j, Measurable (fun q : L × ℝ => cell q.1 j q.2)) (N : ℕ) :
    Measurable (fun q : L × ℝ => rightGlue clock (cell q.1) (initial q.1) N q.2) := by
  induction N with
  | zero => exact hi.comp measurable_fst
  | succ i ih => exact ih.ite (measurable_snd measurableSet_Iio) (hj i)

theorem ReadyVisit.forceRight_measurable
    {L : Type} [MeasurableSpace L] {d r : ℕ} (x : ReadyVisit d r L)
    (score : ℝ → V[d] → V[d]) (hs : Measurable (Function.uncurry score)) (η : ℝ) :
    Measurable (fun q : L × ℝ =>
      computedGuideForceRight x.mesh x.weights (x.z q.1) (x.cache q.1) (x.node score q.1) x.cells η q.2) := by
  have hj := measurable_computedCellFields x.mesh x.z x.cache (x.node score)
    x.mz x.mc (x.node_measurable score hs) x.weights x.mweight
  have hLag : Measurable (fun q : L × ℝ => lag η q.2) := measurable_const.mul measurable_snd
  have hv := (measurable_rightGlue_label x.mesh.time
    (fun l => causalVelocity x.mesh x.weights (x.z l) (x.cache l) (x.node score l))
    (fun _ => 0) measurable_const (fun i => (hj i).2) x.cells).comp (measurable_fst.prodMk hLag)
  have hcache : Measurable (fun q : L × ℝ => x.cache q.1) := x.mc.comp measurable_fst
  have hExp : Measurable (fun q : L × ℝ => Real.exp q.2) := Real.measurable_exp.comp measurable_snd
  have hscale : Measurable (fun q : L × ℝ => scale η q.2) :=
    Real.measurable_exp.comp (measurable_const.mul measurable_snd)
  exact ((measurable_const.mul hExp).smul hcache).add
    ((measurable_const.mul hscale.inv).smul (hv.sub ((Real.measurable_exp.comp hLag).smul hcache)))

theorem rightGlue_eq_on_prefix {V : Type} (clock : ℕ → ℝ)
    (a b : ℕ → ℝ → V) (z : V) (n : ℕ) (h : ∀ i < n, a i = b i) :
    rightGlue clock a z n = rightGlue clock b z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext t
    simp only [rightGlue,ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n))),
      h n (Nat.lt_succ_self n)]

theorem right_table_force
    {d r : ℕ} (m : NodalMesh r) (w : CellWeights m) (z c : V[d])
    (O : ℕ → V[d] → V[d]) (tab : ℕ → V[d]) (N : ℕ) (η : ℝ)
    (htab : ∀ k < N, tab k = datum m c O (history m z c O N) k) :
    computedGuideForceRight m w z c (cachedTableOracle m c tab) N η =
      computedGuideForceRight m w z c O N η := by
  let A := cachedTableOracle m c tab
  have hd (i k : ℕ) (hi : i < N) (hk : k ≤ i) :
      datum m c A (history m z c A i) k = datum m c O (history m z c O i) k := by
    by_cases h0 : k = 0
    · subst k
      simp [datum]
    · have he : datum m c A (history m z c A i) k = tab k := by
        simp [datum,h0,A,cachedTableOracle]
      rw [he,htab _ (hk.trans_lt hi)]
      simp only [datum,history_eq_position m z c O (hk.trans hi.le),history_eq_position m z c O hk]
  have vEq (i : ℕ) (hi : i < N) :
      causalVelocity m w z c A i = causalVelocity m w z c O i := by
    funext t
    simp only [causalVelocity,cellVelocity]
    simp_rw [hd i _ hi (m.prior i _)]
  have hG := rightGlue_eq_on_prefix m.time (causalVelocity m w z c A)
    (causalVelocity m w z c O) 0 N vEq
  unfold computedGuideForceRight
  exact congrArg (fun g => fun t => forcing η t c (g (lag η t)-Real.exp (lag η t) • c)) hG

end SqrtDiffusion.Algorithm.Digestion
