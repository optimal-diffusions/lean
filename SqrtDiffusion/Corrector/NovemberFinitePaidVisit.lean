import SqrtDiffusion.Corrector.NovemberMeasurablePaidVisit
import SqrtDiffusion.Predictor.NovemberCausalFiniteTape

/-! Identify the paid predictor/corrector kernel with the *chronological
finite Gaussian tape* used by the existing preceding-success analysis.
Paid node j+1 consumes coordinate j. Neither the cache nor the endpoint is
a tape coordinate. -/
open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def finitePaidNoise {M : ℕ} (g : Fin M→E) (k : ℕ) : E :=
  if hk : k-1<M then g ⟨k-1,hk⟩ else 0

theorem paidGaussianNode_eq_finiteNodalValue (m : NodalMesh r) (s a : ℝ) (c : E)
    {M : ℕ} (g : Fin M→E) (score : ℝ→E→E) (j : Fin M) (x : E) :
    (run score (paidGaussianNode m s a c (finitePaidNoise g) (j.val+1) x)).1 =
      finiteNodalValue m s a c (Oracle.normalizedField score) g (j.val+1) x := by
  exact (finiteNodalValue_eq_gaussian m s a c (Oracle.normalizedField score) g j x).symm

private theorem histories_agree_on_paid (m : NodalMesh r) (z c : E) (O O' : ℕ→E→E) (n : ℕ)
    (hO : ∀ j,0<j → j<n → ∀ x,O j x=O' j x) :
    history m z c O n=history m z c O' n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    have hi := ih (fun j hj hji => hO j hj (by omega))
    have hd {k : ℕ} (hk : k ≤ i) :
        datum m c O (history m z c O' i) k=datum m c O' (history m z c O' i) k := by
      by_cases h0 : k=0
      · subst k; rfl
      · simp only [datum,h0,ite_false,hO k (by omega) (by omega)]
    simp only [history]
    rw [hi]
    simp_rw [show ∀ j,datum m c O (history m z c O' i) (m.stencil i j) =
      datum m c O' (history m z c O' i) (m.stencil i j) from fun j => hd (m.prior i j)]

/-- The unneeded zero-index and post-terminal defaults of a total nodal
oracle have no influence even on the full on- and between-node guide. -/
theorem guide_congr_live_paid (m : NodalMesh r) (w : CellWeights m) (z c : E)
    (O O' : ℕ→E→E) (N : ℕ) (η : ℝ) (hO : ∀ j,0<j → j<N → ∀ x,O j x=O' j x) :
    computedGuideMean m w z c O N η=computedGuideMean m w z c O' N η ∧
    computedGuideForce m w z c O N η=computedGuideForce m w z c O' N η := by
  let tab := fun k => datum m c O (history m z c O N) k
  have htab (k : ℕ) (_ : k<N) : tab k=datum m c O (history m z c O N) k := rfl
  have hh := histories_agree_on_paid m z c O O' N hO
  have htab' (k : ℕ) (hk : k<N) : tab k=datum m c O' (history m z c O' N) k := by
    rw [htab k hk,hh]
    by_cases h0 : k=0
    · subst k; rfl
    · simp only [datum,h0,ite_false,hO k (by omega) hk]
  have hv := paidTable_represents_guides m w z c O tab N η htab
  have hv' := paidTable_represents_guides m w z c O' tab N η htab'
  exact ⟨hv.1.symm.trans hv'.1,hv.2.symm.trans hv'.2⟩

theorem finitePaid_guides (m : NodalMesh r) (w : CellWeights m) (z c : E) (s a η : ℝ)
    (N : ℕ) (g : Fin (N-1)→E) (score : ℝ→E→E) :
    let O := fun k x => (run score (paidGaussianNode m s a c (finitePaidNoise g) k x)).1
    let F := finiteNodalValue m s a c (Oracle.normalizedField score) g
    computedGuideMean m w z c O N η=computedGuideMean m w z c F N η ∧
    computedGuideForce m w z c O N η=computedGuideForce m w z c F N η := by
  intro O F
  apply guide_congr_live_paid
  intro k h0 hk x
  cases k with
  | zero => omega
  | succ j =>
    have hj : j<N-1 := by omega
    exact paidGaussianNode_eq_finiteNodalValue m s a c g score ⟨j,hj⟩ x

/-- Program-to-kernel equality on exactly N−1 predictor Gaussian coordinates,
no full infinite tape or supplied seed/row compatibility premise. -/
theorem finitePaidVisitAfterCache_law (m : NodalMesh r) (w : CellWeights m) (N : ℕ) (hN : 0<N)
    (s a : ℝ) (z c : E) (g : Fin (N-1)→E) (score : ℝ→E→E) (η R h C p : ℝ) (hh : 0≤h)
    (hzero : m.time 0=0) (hstep : ∀ i,m.time i < m.time (i+1)) (hw : ∀ j,Continuous (w.weight j))
    (hη : 0≤η) (hη1 : η≤1) (hhN : h≤m.time N) (μ : Measure (Unit × PhysPrescribedSeeds d C R η h p)) :
    let F := finiteNodalValue m s a c (Oracle.normalizedField score) g
    let force := computedGuideForce m w z c F N η
    let mean := computedGuideMean m w z c F N η
    let gamma := extendedGuidePrimitive z (extendedGuideDerivative η h mean force)
    μ.map (fun v => (run score (paidVisitAfterCache m w N s a z c (finitePaidNoise g) η R h C p hh v.2)).1.1) =
      μ.map (fun v => (run score (physPrescribedProgram d (physicalLearnedResidualProgram s η R force)
        η η gamma C R h p z v.2)).1.1) := by
  have hg := finitePaid_guides m w z c s a η N g score
  dsimp only at hg ⊢
  have he := paidVisitAfterCache_law m w N hN s a z c (finitePaidNoise g) score η R h C p hh
    hzero hstep hw hη hη1 hhN μ
  dsimp only at he
  rw [hg.1,hg.2] at he
  exact he

theorem measurable_finitePaidNoise {L : Type} [MeasurableSpace L] {M : ℕ}
    (g : L→Fin M→E) (hg : Measurable g) (k : ℕ) : Measurable (fun l=>finitePaidNoise (g l) k) := by
  by_cases h : k-1<M
  · simp only [finitePaidNoise,h, dite_true]
    exact (measurable_pi_apply (⟨k-1,h⟩ : Fin M)).comp hg
  · simp only [finitePaidNoise,h, dite_false]
    exact measurable_const

end SqrtDiffusion.Corrector.November
