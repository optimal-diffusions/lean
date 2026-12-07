import SqrtDiffusion.Algorithm.DigestionPaidRows
import SqrtDiffusion.Algorithm.NovemberCappedScoreTrace
import SqrtDiffusion.Algorithm.NovemberGridUniformInput
import SqrtDiffusion.Predictor.NovemberCausalSquareAdapter
import SqrtDiffusion.Corrector.NovemberPhysicalOneScore
import SqrtDiffusion.Simulation.PhysicalTimeNestedProgram

/-!
# Algorithm 6.2 of `digestion.pdf`, on explicit random tapes

The row uses one selector anchor, fixed-precision covariance probes, zero
Euler-startup data, and one physical E.2 corrector (not the generic November
subdivision). The trace includes all clipped-drift evaluations even when
the final coin rejects. The only oracle input is a raw score reply.

The theorems here are deterministic query statements; no stochastic accuracy
or high-probability visit-panel theorem is inherited from November.
-/

noncomputable section
open Set
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open SqrtDiffusion.Simulation.PhysicalTime

namespace SqrtDiffusion.Algorithm.Digestion

attribute [local instance] Classical.propDecidable

variable {d r n N J q : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin d)

/-- Exactly one Appendix E.2 physical corrector, with both damping and
diffusion parameter `η`. Its fallback uses the independent Gaussian
coordinate already provided in the physical seed type. -/
def visitAfterCache (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z c : X) (noise : ℕ → X) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : SqrtDiffusion.Simulation.OneCoin.Seed d n) : ScoreProgram (Fin d) X :=
  (digestionPredictorTree m z c (paidGaussianNode m s a c noise) cells).bind fun res =>
    let table := cachedTableOracle m c res.2
    let force := computedGuideForce m w z c table cells η
    let mean := computedGuideMean m w z c table cells η
    let gamma := fun u => mean (projIcc 0 h hh u)
    (executeOracle d n (physicalLearnedResidualProgram s η R force) η η h gamma tape).map
      (fun out => out.2.1)

theorem visitAfterCache_exactCalls (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z c : X) (noise : ℕ → X) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : SqrtDiffusion.Simulation.OneCoin.Seed d n) :
    ExactCalls ((cells-max 1 m.startup) +
        (if SqrtDiffusion.Simulation.OneCoin.valid d h (List.ofFn tape.1) ∧
          SqrtDiffusion.Simulation.gaussianCoinValid tape.2.2.1 then n else 0))
      (visitAfterCache m w cells s a z c noise η R h hh tape) := by
  classical
  apply (digestionPredictorTree_exactCalls m z c (paidGaussianNode m s a c noise)
    (paidGaussianNode_exactCalls m s a c noise) cells).bind
  intro res
  apply ExactCalls.map
  exact executeOracle_exactCalls d n _ η η h _ tape
    (fun u _ y => physicalLearnedResidualProgram_exactCalls s η R _ u y)

theorem visitAfterCache_replies_le (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z c : X) (noise : ℕ → X) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : SqrtDiffusion.Simulation.OneCoin.Seed d n)
    {y tr} (ht : Replies (visitAfterCache m w cells s a z c noise η R h hh tape) y tr) :
    tr.length ≤ (cells-max 1 m.startup) + n := by
  classical
  rw [(visitAfterCache_exactCalls m w cells s a z c noise η R h hh tape).replies_length ht]
  split <;> omega

/-- On each fixed tape, the corrector uses the computed guide from the
genuine masked nodal oracle. In particular no additional anchor score is
implicit in the corrector's drift or mean readout. -/
theorem visitAfterCache_run (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z c : X) (noise : ℕ → X) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : SqrtDiffusion.Simulation.OneCoin.Seed d n) (score : ℝ → X → X) :
    let oracle := fun i x => (run score (zeroStartupOracle m c (paidGaussianNode m s a c noise) i x)).1
    let force := computedGuideForce m w z c oracle cells η
    let mean := computedGuideMean m w z c oracle cells η
    let gamma := fun u => mean (projIcc 0 h hh u)
    (run score (visitAfterCache m w cells s a z c noise η R h hh tape)).1 =
      (execute d n (fun u y => (run score (physicalLearnedResidualProgram s η R force u y)).1)
        η η h gamma tape).2.1 := by
  intro oracle force mean gamma
  let op := zeroStartupOracle m c (paidGaussianNode m s a c noise)
  let res := (run score (paidPredictorTree m z c op cells)).1
  let table := cachedTableOracle m c res.2
  obtain ⟨hm,hf⟩ := actualNodalTable_represents_guides m w z c op score cells η
  change computedGuideMean m w z c table cells η = mean at hm
  change computedGuideForce m w z c table cells η = force at hf
  rw [visitAfterCache,run_bind]
  change (run score ((executeOracle d n
    (physicalLearnedResidualProgram s η R (computedGuideForce m w z c table cells η))
    η η h (fun u => computedGuideMean m w z c table cells η (projIcc 0 h hh u)) tape).map
      (fun out => out.2.1))).1 = _
  rw [hm,hf,run_map,run_executeOracle]

/-- Common Section 6 calibration; `a` and `b` are the normalized clock
endpoints, not the precision or its square root. -/
structure ProgramConfig where
  a : ℝ
  b : ℝ
  eta : ℝ
  sigma : ℝ
  ell : ℝ
  D : ℝ
  ds : ℝ
  CK : ℝ
  CO : ℝ
  Ca : ℝ
  Cclip : ℝ
  m : ℕ
  Jp : ℕ
  r : ℕ

def ProgramConfig.hf (c : ProgramConfig) (N : ℕ) : ℝ := (c.b-c.a)/(N : ℝ)

def ProgramConfig.stepAt (c : ProgramConfig) (N : ℕ) {J : ℕ} (j : Level J) : ℝ :=
  SqrtDiffusion.Algorithm.UniformDyadicSelector.step (c.hf N) j.val

theorem ProgramConfig.stepAt_pos (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (j : Level J) : 0 < c.stepAt N j :=
  SqrtDiffusion.Algorithm.UniformDyadicSelector.step_pos
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)) j.val

def ProgramConfig.hc (c : ProgramConfig) (N J : ℕ) : ℝ :=
  SqrtDiffusion.Algorithm.UniformDyadicSelector.step (c.hf N) J

def ProgramConfig.cap (c : ProgramConfig) (N J : ℕ) : ℕ :=
  visitCap c.CK c.CO (c.b-c.a) (c.hc N J) c.ell c.D c.sigma c.ds J N

def ProgramConfig.order (c : ProgramConfig) : ℕ := ⌈2*c.ell⌉₊

def ProgramConfig.precision (c : ProgramConfig) : ℝ :=
  selectorPrecision c.sigma c.ell c.D

def ProgramConfig.localRadius (c : ProgramConfig) (h : ℝ) : ℝ :=
  c.Cclip * Real.sqrt (c.eta * (4*c.sigma/h))

/-- One live row, from the normalized anchor to the next actual dyadic site. -/
def liveRow (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (x : State N X) (hx : x.1.val < N)
    (sel : Fin q → X) (noise : ℕ → X)
    (tape : Level J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order) :
    ScoreProgram (Fin d) (State N X) :=
  let s := uniformClock c.a c.b x.1
  (fixedPaidSelectorAt (J:=J) hx (c.hf N) c.precision c.sigma s x.2 sel).bind fun u =>
    let h := c.stepAt N u.1
    (visitAfterCache (squareMesh h c.m c.Jp c.r hm hr)
      (squareWeights h c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
      s (c.eta*h/c.Ca) x.2 u.2 noise c.eta (c.localRadius h) h
      (c.stepAt_pos hab hN u.1).le (tape u.1)).map
      (fun y => (nextSite x.1 u.1,y))

/-- Actual successful readout and timeout of Algorithm 6.2. The input `z`
is the standard-Gaussian coordinate of the sampler's external tape. -/
def cappedProgram (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (z : X)
    (sel : ℕ → Fin q → X) (noise : ℕ → ℕ → X)
    (tape : ℕ → Addr N J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order) :
    ScoreProgram (Fin d) X :=
  cappedScoreResult (fun y => Real.exp (-c.b) • y)
    (fun l v => if hv : v.1.val < N then
      liveRow c hab hN hm hr v hv (sel l) (noise l) (fun j => tape l (v.1,j))
      else .done v)
    (c.cap N J) ((0 : Site N),z)

theorem liveRow_replies_le (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (x : State N X) (hx : x.1.val < N)
    (sel : Fin q → X) (noise : ℕ → X)
    (tape : Level J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order)
    {y tr} (ht : Replies (liveRow c hab hN hm hr x hx sel noise tape) y tr) :
    tr.length ≤ 1+q+(c.Jp*c.m)+c.order := by
  unfold liveRow at ht
  obtain ⟨u,t₀,t₁,h₀,h₁,rfl⟩ := (replies_bind_iff _ _ _ _).mp ht
  have hs := (fixedPaidSelectorAt_exactCalls (J:=J) hx (c.hf N) c.precision c.sigma
    (uniformClock c.a c.b x.1) x.2 sel).replies_length h₀
  obtain ⟨v,h₂,_⟩ := (replies_map_iff _ _ _ _).mp h₁
  let h := c.stepAt N u.1
  have hv := visitAfterCache_replies_le (squareMesh h c.m c.Jp c.r hm hr)
    (squareWeights h c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
    (uniformClock c.a c.b x.1) (c.eta*h/c.Ca) x.2 u.2 noise c.eta (c.localRadius h) h
    (c.stepAt_pos hab hN u.1).le (tape u.1) h₂
  change t₁.length ≤ (c.Jp+1)*c.m-max 1 c.m+c.order at hv
  have he : (c.Jp+1)*c.m-max 1 c.m = c.Jp*c.m := by
    rw [max_eq_right (show (1 : ℕ) ≤ c.m from hm), Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
  rw [he] at hv
  rw [List.length_append,hs]
  split <;> omega

theorem cappedProgram_replies_le (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (z : X)
    (sel : ℕ → Fin q → X) (noise : ℕ → ℕ → X)
    (tape : ℕ → Addr N J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order)
    {y tr} (ht : Replies (cappedProgram c hab hN hm hr z sel noise tape) y tr) :
    tr.length ≤ c.cap N J * (1+q+c.Jp*c.m+c.order) := by
  unfold cappedProgram at ht
  refine cappedScoreResult_replies_bound _ _ _ ?_ _ _ _ _ ht
  intro l v hl z' t h
  have hv : v.1.val < N := by
    have hvN : v.1.val ≤ N := Nat.le_of_lt_succ v.1.isLt
    refine lt_of_le_of_ne hvN ?_
    intro he
    exact hl (Fin.ext he)
  rw [dite_eq_left hv] at h
  exact liveRow_replies_le c hab hN hm hr v hv (sel l) (noise l) (fun j => tape l (v.1,j)) h

end SqrtDiffusion.Algorithm.Digestion
