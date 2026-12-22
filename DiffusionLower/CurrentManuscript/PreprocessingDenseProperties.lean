import DiffusionLower.CurrentManuscript.PreprocessingDenseFamily
import DiffusionLower.CurrentManuscript.PreprocessingConditionalHit

/-! The separate arbitrary-beta,K preprocessing proposition, including actual conditional output mass. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
namespace DiffusionLower.CurrentManuscript
open Revision20261203 Dense.Revised
universe u v w

def CurrentDensePreprocessingOutputBound (m r : ℕ) (β K ω : ℝ) (c : CalibratedLabel m → Euc r) : Prop :=
  ∀ (N : ℕ) (Ω : Type u) (Λ : Type v) (S : Type w)
    [MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace S]
    (A : Algorithm ((Fin N → Euc (r+m)) × Ω) (Query (r+m)) (Euc (r+m)) S)
    (F : Algorithm (((Fin N → Euc (r+m)) × S) × Λ) (Query (r+m)) (Euc (r+m)) (Euc (r+m)))
    (offline : Measure Ω) (fresh : Measure Λ) [IsProbabilityMeasure offline] [IsProbabilityMeasure fresh]
    (time : Fin N → ℝ),
    let E := Dense.Revised.budget m A₀ β K
    let P := Measure.pi (fun _ : (CalibratedLabel m) =>
      retainedBookLaw (Dense.Revised.bookLaw m (cloudCount κ m)) (denseBookRetentionEvent m (cloudCount κ m) labeledAbsT β labeledAbsB))
    let σ := (Measure.pi (fun _ : Fin N => denseTrainingRowSeedLaw (CalibratedLabel m) r m (cloudCount κ m) β)).prod offline
    let oracle := denseMaskedBorel Finset.univ c labeledAbsT β K E concreteLabeledSpatialGate (concreteLabeledTimeGate labeledAbsT)
    let H := DenseBookArray (CalibratedLabel m) m (cloudCount κ m) × (DenseLatentTraining (CalibratedLabel m) r m (cloudCount κ m) N × Ω)
    let data := fun p : H => actualDenseDataset c time p.2.1 p.1
    let pick := fun q : Query (r+m) => denseLabelSelected c labeledAbsT (physicalBlockSplit r m q.2).1
    let expose := fun p : H => exposedThroughOffline A (fun i => (p.2.1 i).1.1)
      p.2.2 (data p) (oracle p.1) pick
    let seed := fun p : H => (data p,A.result (oracle p.1) (data p,p.2.2))
    let Q := fun p : H => fresh.map (fun l => F.result (oracle p.1) (seed p,l))
    let count := fun p : H × Λ => F.queryCount (oracle p.1.1) (seed p.1,p.2)
    (∀ p : H, A.queryCount (oracle p.1) (data p,p.2.2)=N → (expose p).card≤2*N) ∧
    (∫⁻ p, Q p (denseUnseenTest c p.1 (Finset.univ \ expose p)) ∂(P.prod σ)) ≤
      ENNReal.ofReal (4*min 1 (3/K))*(∫⁻ p, count p ∂((P.prod σ).prod fresh))+
        ENNReal.ofReal ω

theorem current_preprocessing_dense_output {m r : ℕ}
    (hm : 1≤m) (hMr : m≤r) (hRm : r≤m+1)
    (H : LabeledModerateFiniteBounds m r (1/64) (exp (-labeledAbsRate*(r+m:ℕ))))
    (hσ : exp (-labeledAbsRate*(r+m:ℕ))≤1/64)
    (hD : 8*log 2≤κ*(m:ℝ))
    (hsize : 16*(24*cloudRatio)^2*(m:ℝ)^2≤A₀^2*exp (κ*(m:ℝ)/16))
    (hTail : exp (-labeledAbsB*m/4)≤1/2)
    (c : CalibratedLabel m → Euc r) {β K : ℝ}
    (hβ0 : (2:ℝ)^(-(cloudCount κ m:ℝ)/4)≤β) (hβ' : β≤1/2) (hK : 1≤K) :
    CurrentDensePreprocessingOutputBound.{u,v,w} m r β K (exp (-currentPreprocessingTailRate*m)) c := by
  intro N Ω Λ S _ _ _ A F offline fresh _ _ time E P σ oracle Hdata data pick expose seed Q count
  let _ : Nonempty (CalibratedLabel m) := Fin.pos_iff_nonempty.mp H.positiveL
  have hmpos : 0<m := by omega
  have hβ : 0<β := (by positivity : (0:ℝ)<(2:ℝ)^(-(cloudCount κ m:ℝ)/4)).trans_le hβ0
  have hMass := labeled_calibrated_private_book_retention hmpos hD hβ (by linarith : β≤1) hTail
  have hh := current_labeled_average_conditional_hit A F offline fresh time c hmpos
    (cloudCount_pos kappa_pos hD) hβ hβ' hK A₀_pos (mean_budget_choice hD)
    (variance_size_of_threshold hD hsize hβ0) H.card hMass concreteLabeledSpatialGate
    (concreteLabeledTimeGate labeledAbsT) concreteLabeledSpatialGate_smooth.continuous.measurable
    (concreteLabeledTimeGate_smooth labeledAbsT).continuous.measurable (fun _ => concreteLabeledSpatialGate_zero)
  have hExp := current_preprocessing_exponential_bounds hm hMr hRm H hσ
  refine ⟨?_,hh.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hExp.2.1))⟩
  intro p hp
  exact current_offline_exposed_count A (fun i => (p.2.1 i).1.1) p.2.2 (data p) (oracle p.1) pick hp

end DiffusionLower.CurrentManuscript
