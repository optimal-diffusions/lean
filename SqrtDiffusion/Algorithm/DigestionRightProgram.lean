import SqrtDiffusion.Algorithm.DigestionRightSeam
import SqrtDiffusion.Algorithm.DigestionCalibration

/-! Literal raw revised program: the computed force reads right half-open
cells at knots, with the same exact query count as the earlier left-glue
comparison. Positions already agree everywhere by rightGlue_causalPoint_eq. -/

noncomputable section
open Set SqrtDiffusion.Corrector.RemainingDrift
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
def visitAfterCacheRight (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z c : X) (noise : ℕ → X) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : SqrtDiffusion.Simulation.OneCoin.Seed d n) : ScoreProgram (Fin d) X :=
  (digestionPredictorTree m z c (paidGaussianNode m s a c noise) cells).bind fun res =>
    let table := cachedTableOracle m c res.2
    let force := computedGuideForceRight m w z c table cells η
    let mean := computedGuideMean m w z c table cells η
    let gamma := fun u => mean (projIcc 0 h hh u)
    (executeOracle d n (physicalLearnedResidualProgram s η R force) η η h gamma tape).map
      (fun out => out.2.1)

theorem visitAfterCacheRight_exactCalls (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z c : X) (noise : ℕ → X) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : SqrtDiffusion.Simulation.OneCoin.Seed d n) :
    ExactCalls ((cells-max 1 m.startup) +
        (if SqrtDiffusion.Simulation.OneCoin.valid d h (List.ofFn tape.1) ∧
          SqrtDiffusion.Simulation.gaussianCoinValid tape.2.2.1 then n else 0))
      (visitAfterCacheRight m w cells s a z c noise η R h hh tape) := by
  classical
  apply (digestionPredictorTree_exactCalls m z c (paidGaussianNode m s a c noise)
    (paidGaussianNode_exactCalls m s a c noise) cells).bind
  intro res
  apply ExactCalls.map
  exact executeOracle_exactCalls d n _ η η h _ tape
    (fun u _ y => physicalLearnedResidualProgram_exactCalls s η R _ u y)

theorem visitAfterCacheRight_replies_le (m : NodalMesh r) (w : CellWeights m) (cells : ℕ)
    (s a : ℝ) (z c : X) (noise : ℕ → X) (η R h : ℝ) (hh : 0 ≤ h)
    (tape : SqrtDiffusion.Simulation.OneCoin.Seed d n)
    {y tr} (ht : Replies (visitAfterCacheRight m w cells s a z c noise η R h hh tape) y tr) :
    tr.length ≤ (cells-max 1 m.startup) + n := by
  classical
  rw [(visitAfterCacheRight_exactCalls m w cells s a z c noise η R h hh tape).replies_length ht]
  split <;> omega

/-- One live row, from the normalized anchor to the next actual dyadic site. -/
def liveRowRight (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (x : State N X) (hx : x.1.val < N)
    (sel : Fin q → X) (noise : ℕ → X)
    (tape : Level J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order) :
    ScoreProgram (Fin d) (State N X) :=
  let s := uniformClock c.a c.b x.1
  (fixedPaidSelectorAt (J:=J) hx (c.hf N) c.precision c.sigma s x.2 sel).bind fun u =>
    let h := c.stepAt N u.1
    (visitAfterCacheRight (squareMesh h c.m c.Jp c.r hm hr)
      (squareWeights h c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
      s (c.eta*h/c.Ca) x.2 u.2 noise c.eta (c.localRadius h) h
      (c.stepAt_pos hab hN u.1).le (tape u.1)).map
      (fun y => (nextSite x.1 u.1,y))

/-- Actual successful readout and timeout of Algorithm 6.2. The input `z`
is the standard-Gaussian coordinate of the sampler's external tape. -/
def cappedProgramRight (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (z : X)
    (sel : ℕ → Fin q → X) (noise : ℕ → ℕ → X)
    (tape : ℕ → Addr N J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order) :
    ScoreProgram (Fin d) X :=
  cappedScoreResult (fun y => Real.exp (-c.b) • y)
    (fun l v => if hv : v.1.val < N then
      liveRowRight c hab hN hm hr v hv (sel l) (noise l) (fun j => tape l (v.1,j))
      else .done v)
    (c.cap N J) ((0 : Site N),z)

theorem liveRowRight_replies_le (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m)
    (x : State N X) (hx : x.1.val < N)
    (sel : Fin q → X) (noise : ℕ → X)
    (tape : Level J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order)
    {y tr} (ht : Replies (liveRowRight c hab hN hm hr x hx sel noise tape) y tr) :
    tr.length ≤ 1+q+(c.Jp*c.m)+c.order := by
  unfold liveRowRight at ht
  obtain ⟨u,t₀,t₁,h₀,h₁,rfl⟩ := (replies_bind_iff _ _ _ _).mp ht
  have hs := (fixedPaidSelectorAt_exactCalls (J:=J) hx (c.hf N) c.precision c.sigma
    (uniformClock c.a c.b x.1) x.2 sel).replies_length h₀
  obtain ⟨v,h₂,_⟩ := (replies_map_iff _ _ _ _).mp h₁
  let h := c.stepAt N u.1
  have hv := visitAfterCacheRight_replies_le (squareMesh h c.m c.Jp c.r hm hr)
    (squareWeights h c.m c.Jp c.r hm hr) ((c.Jp+1)*c.m)
    (uniformClock c.a c.b x.1) (c.eta*h/c.Ca) x.2 u.2 noise c.eta (c.localRadius h) h
    (c.stepAt_pos hab hN u.1).le (tape u.1) h₂
  change t₁.length ≤ (c.Jp+1)*c.m-max 1 c.m+c.order at hv
  have he : (c.Jp+1)*c.m-max 1 c.m = c.Jp*c.m := by
    rw [max_eq_right (show (1 : ℕ) ≤ c.m from hm), Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
  rw [he] at hv
  rw [List.length_append,hs]
  split <;> omega

theorem cappedProgramRight_replies_le (c : ProgramConfig) (hab : c.a < c.b) (hN : 0 < N)
    (hm : 0 < c.m) (hr : 2*c.r^2 ≤ c.m) (z : X)
    (sel : ℕ → Fin q → X) (noise : ℕ → ℕ → X)
    (tape : ℕ → Addr N J → SqrtDiffusion.Simulation.OneCoin.Seed d c.order)
    {y tr} (ht : Replies (cappedProgramRight c hab hN hm hr z sel noise tape) y tr) :
    tr.length ≤ c.cap N J * (1+q+c.Jp*c.m+c.order) := by
  unfold cappedProgramRight at ht
  refine cappedScoreResult_replies_bound _ _ _ ?_ _ _ _ _ ht
  intro l v hl z' t h
  have hv : v.1.val < N := by
    have hvN : v.1.val ≤ N := Nat.le_of_lt_succ v.1.isLt
    refine lt_of_le_of_ne hvN ?_
    intro he
    exact hl (Fin.ext he)
  rw [dite_eq_left hv] at h
  exact liveRowRight_replies_le c hab hN hm hr v hv (sel l) (noise l) (fun j => tape l (v.1,j)) h

def Parameters.algorithmRight (p : Parameters) (d : ℕ)
    (hab : (p.config d).a < (p.config d).b) (hN : 0 < p.gridCount d)
    (hm : 0 < (p.config d).m) (hr : 2*(p.config d).r^2 ≤ (p.config d).m)
    (initial : EuclideanSpace ℝ (Fin d)) (sel : ℕ → Fin (p.selectorCount d) → EuclideanSpace ℝ (Fin d))
    (node : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (coin : ℕ → Addr (p.gridCount d) (p.scaleCount d) →
      SqrtDiffusion.Simulation.OneCoin.Seed d (p.config d).order) :
    ScoreProgram (Fin d) (EuclideanSpace ℝ (Fin d)) :=
  cappedProgramRight (p.config d) hab hN hm hr initial sel node coin

theorem Parameters.algorithmRight_replies_le (p : Parameters) (d : ℕ)
    (hab : (p.config d).a < (p.config d).b) (hN : 0 < p.gridCount d)
    (hm : 0 < (p.config d).m) (hr : 2*(p.config d).r^2 ≤ (p.config d).m)
    (initial : EuclideanSpace ℝ (Fin d)) (sel : ℕ → Fin (p.selectorCount d) → EuclideanSpace ℝ (Fin d))
    (node : ℕ → ℕ → EuclideanSpace ℝ (Fin d))
    (coin : ℕ → Addr (p.gridCount d) (p.scaleCount d) →
      SqrtDiffusion.Simulation.OneCoin.Seed d (p.config d).order)
    {x trace} (ht : Replies (p.algorithmRight d hab hN hm hr initial sel node coin) x trace) :
    trace.length ≤ p.rawBudget d := by
  simpa only [rawBudget] using
    cappedProgramRight_replies_le (p.config d) hab hN hm hr initial sel node coin ht

end SqrtDiffusion.Algorithm.Digestion
