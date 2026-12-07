import SqrtDiffusion.Corrector.NovemberPaidTableGuide

/-! A single physical score-program tree for a November local visit after
selection. The selector's cache can be reused: only N-1 noncached Gaussian
nodal evaluations are charged. A second entry point pays the cache once. -/
open MeasureTheory Set SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Algorithm.Execution ScoreProgram SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime
noncomputable section
namespace SqrtDiffusion.Corrector.November
variable {d r : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def paidVisitAfterCache (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (s a : ℝ) (z c : E) (noise : ℕ → E) (η R h C p : ℝ) (hh : 0 ≤ h)
    (q : PhysPrescribedSeeds d C R η h p) : ScoreProgram (Fin d) (SubdivisionResult d) :=
  (paidPredictorTree m z c (paidGaussianNode m s a c noise) N).bind (fun res =>
    let table := cachedTableOracle m c res.2
    let force := computedGuideForce m w z c table N η
    let mean := computedGuideMean m w z c table N η
    let gamma := fun u => mean (projIcc 0 h hh u)
    physPrescribedProgram d (physicalLearnedResidualProgram s η R force) η η gamma C R h p z q)

def paidVisitWithCache (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (s a : ℝ) (z : E) (noise : ℕ → E) (η R h C p : ℝ) (hh : 0 ≤ h)
    (q : PhysPrescribedSeeds d C R η h p) : ScoreProgram (Fin d) (SubdivisionResult d) :=
  (normalizedAsk ⟨s,z⟩).bind (fun c => paidVisitAfterCache m w N s a z c noise η R h C p hh q)

/-- Pointwise (all tapes) equality to the mathematical corrector used for
the learned endpoint estimate. Unlike the right side, the *left program*
knows no score function as a parameter and must pay for every queried value. -/
theorem paidVisitAfterCache_value (m : NodalMesh r) (w : CellWeights m) (N : ℕ) (hN : 0<N)
    (s a : ℝ) (z c : E) (noise : ℕ → E) (score : ℝ → E → E) (η R h C p : ℝ) (hh : 0 ≤ h)
    (hzero : m.time 0=0) (hstep : ∀ i,m.time i < m.time (i+1)) (hw : ∀ j,Continuous (w.weight j))
    (hη : 0≤η) (hη1 : η≤1) (hhN : h≤m.time N) (q : PhysPrescribedSeeds d C R η h p) :
    let oracle := fun i x => (run score (paidGaussianNode m s a c noise i x)).1
    let force := computedGuideForce m w z c oracle N η
    let mean := computedGuideMean m w z c oracle N η
    let gamma := extendedGuidePrimitive z (extendedGuideDerivative η h mean force)
    (run score (paidVisitAfterCache m w N s a z c noise η R h C p hh q)).1 =
      (run score (physPrescribedProgram d (physicalLearnedResidualProgram s η R force)
        η η gamma C R h p z q)).1 := by
  intro oracle force mean gamma
  let op := paidGaussianNode m s a c noise
  let res := (run score (paidPredictorTree m z c op N)).1
  let table := cachedTableOracle m c res.2
  have htab := actualNodalTable_represents_guides m w z c op score N η
  obtain ⟨hm,hf⟩ := htab
  change computedGuideMean m w z c table N η = mean at hm
  change computedGuideForce m w z c table N η = force at hf
  rw [paidVisitAfterCache,run_bind]
  change (run score (physPrescribedProgram d (physicalLearnedResidualProgram s η R (computedGuideForce m w z c table N η))
    η η (fun u => computedGuideMean m w z c table N η (projIcc 0 h hh u)) C R h p z q)).1 = _
  rw [hm,hf]
  have hg : gamma = fun u => mean (projIcc 0 h hh u) :=
    computedGuide_globalPrimitive_eq_clamped m w z c oracle hzero hstep hw hN hη hη1 hh hhN
  rw [hg]

/-- The optional cache instruction recovers the same cache as the manuscript;
this version pays for that instruction once. -/
theorem paidVisitWithCache_value (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (s a : ℝ) (z : E) (noise : ℕ → E) (score : ℝ → E → E) (η R h C p : ℝ) (hh : 0≤h)
    (q : PhysPrescribedSeeds d C R η h p) :
    (run score (paidVisitWithCache m w N s a z noise η R h C p hh q)).1 =
    (run score (paidVisitAfterCache m w N s a z (Oracle.normalizedField score s z) noise η R h C p hh q)).1 := by
  rw [paidVisitWithCache,run_bind]; rfl

/-- The endpoint pushforward of the single prepaid-cache program equals the
analytic fixed-history kernel, on every seed law. The corrector's standard
fresh-tape law is the special case used by the Hellinger theorem. -/
theorem paidVisitAfterCache_law (m : NodalMesh r) (w : CellWeights m) (N : ℕ) (hN : 0<N)
    (s a : ℝ) (z c : E) (noise : ℕ → E) (score : ℝ → E → E) (η R h C p : ℝ) (hh : 0≤h)
    (hzero : m.time 0=0) (hstep : ∀ i,m.time i < m.time (i+1)) (hw : ∀ j,Continuous (w.weight j))
    (hη : 0≤η) (hη1 : η≤1) (hhN : h≤m.time N)
    (μ : Measure (Unit × PhysPrescribedSeeds d C R η h p)) :
    let oracle := fun i x => (run score (paidGaussianNode m s a c noise i x)).1
    let force := computedGuideForce m w z c oracle N η
    let mean := computedGuideMean m w z c oracle N η
    let gamma := extendedGuidePrimitive z (extendedGuideDerivative η h mean force)
    μ.map (fun v => (run score (paidVisitAfterCache m w N s a z c noise η R h C p hh v.2)).1.1) =
      μ.map (fun v => (run score (physPrescribedProgram d (physicalLearnedResidualProgram s η R force)
        η η gamma C R h p z v.2)).1.1) := by
  congr 1
  funext v
  exact congrArg Prod.fst (paidVisitAfterCache_value m w N hN s a z c noise score η R h C p hh hzero hstep
    hw hη hη1 hhN v.2)

/-- Worst-case complete raw-reply budget, with no charge for reading the
already paid cache supplied by the selector. -/
theorem paidVisitAfterCache_replies_bound (m : NodalMesh r) (w : CellWeights m) (N : ℕ)
    (s a : ℝ) (z c : E) (noise : ℕ → E) (η R h C ε : ℝ) (hη : 0<η) (hh : 0<h)
    (hC : 512≤C) (hε : 0<ε) (hεhi : ε<1/4)
    (q : PhysPrescribedSeeds d C R η h (physMomentOrder C R η h ε))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (paidVisitAfterCache m w N s a z c noise η R h C (physMomentOrder C R η h ε) hh.le q) out trace) :
    let p := physMomentOrder C R η h ε
    (trace.length : ℝ) ≤ ((N-1 : ℕ) : ℝ) + ((C+1)*p+C*(C+1)*(R^2*h/η)*p^2) := by
  obtain ⟨res,t₀,t₁,hn,hs,rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
  have he := (paidPredictorTree_exactCalls m z c (paidGaussianNode m s a c noise)
    (paidGaussianNode_exactCalls m s a c noise) N).replies_length hn
  have hb := source_physPrescribed_replies_bound d (physicalLearnedResidualProgram s η R _) η η _
    C R h ε z q hC hη hh hε hεhi (fun u _ y => physicalLearnedResidualProgram_exactCalls s η R _ u y) hs
  rw [List.length_append, Nat.cast_add,he]
  exact add_le_add le_rfl hb

theorem paidVisitWithCache_replies_bound (m : NodalMesh r) (w : CellWeights m) (N : ℕ) (hN : 0<N)
    (s a : ℝ) (z : E) (noise : ℕ → E) (η R h C ε : ℝ) (hη : 0<η) (hh : 0<h)
    (hC : 512≤C) (hε : 0<ε) (hεhi : ε<1/4)
    (q : PhysPrescribedSeeds d C R η h (physMomentOrder C R η h ε))
    {out : SubdivisionResult d} {trace : List (ScoreEvent (Fin d))}
    (hr : Replies (paidVisitWithCache m w N s a z noise η R h C (physMomentOrder C R η h ε) hh.le q) out trace) :
    let p := physMomentOrder C R η h ε
    (trace.length : ℝ) ≤ (N : ℝ)+ ((C+1)*p+C*(C+1)*(R^2*h/η)*p^2) := by
  obtain ⟨c,t₀,t₁,hc,hs,rfl⟩ := (replies_bind_iff _ _ _ _).mp hr
  have h1 := (normalizedAsk_exactCalls _).replies_length hc
  have h2 := paidVisitAfterCache_replies_bound m w N s a z c noise η R h C ε hη hh hC hε hεhi q hs
  have hnum : 1+(N-1)=N := by omega
  have hreal : (1:ℝ)+((N-1 : ℕ):ℝ) = (N:ℝ) := by exact_mod_cast hnum
  rw [List.length_append,Nat.cast_add,h1,Nat.cast_one,← hreal]
  linarith

end SqrtDiffusion.Corrector.November
