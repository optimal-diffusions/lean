import SqrtDiffusion.Algorithm.DigestionScoreProgram

/-!
# Explicit parameter installation for `digestion.pdf`

The real constants are the universal constants of Table 1/Appendix I; no
estimate certifying these constants is attributed to this module. The
program is total on supplied tapes. Parameter legality is needed only for
the analytic theorem and the indexing of a genuine nonempty grid.
-/

noncomputable section
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.NovemberGridPadding

namespace SqrtDiffusion.Algorithm.Digestion

/- Separate dimension from upper bound on intrinsic dimension. -/
structure Parameters where
  ds : ℝ
  epsilon : ℝ
  delta : ℝ
  eta : ℝ
  Cstar : ℝ
  cSigma : ℝ
  CK : ℝ
  CO : ℝ
  Ca : ℝ
  Cclip : ℝ
  Csel : ℝ
  CJ : ℝ
  Cr : ℝ
  Cm : ℝ

def Parameters.uMin (p : Parameters) (d : ℕ) : ℝ :=
  -Real.log (4*(d : ℝ)/p.epsilon^2)/2

def Parameters.uMax (p : Parameters) : ℝ := -Real.log p.delta/2

def Parameters.ell (p : Parameters) (d : ℕ) : ℝ :=
  p.Cstar * Real.log (2*(d : ℝ)/(p.eta*p.delta*p.epsilon))

def Parameters.config (p : Parameters) (d : ℕ) : ProgramConfig where
  a := p.uMin d
  b := p.uMax
  eta := p.eta
  sigma := p.cSigma / p.ell d
  ell := p.ell d
  D := p.ds + p.ell d
  ds := p.ds
  CK := p.CK
  CO := p.CO
  Ca := p.Ca
  Cclip := p.Cclip
  m := ⌈p.Cm * ((⌈p.Cr * Real.log (Real.exp 1 / p.eta)⌉₊ : ℕ) : ℝ)^2⌉₊
  Jp := ⌈p.CJ * Real.log (Real.exp 1 / p.eta)⌉₊
  r := ⌈p.Cr * Real.log (Real.exp 1 / p.eta)⌉₊

def Parameters.gridCount (p : Parameters) (d : ℕ) : ℕ :=
  let c := p.config d
  ⌈(c.b-c.a)*c.D/c.sigma⌉₊

def Parameters.scaleCount (p : Parameters) (d : ℕ) : ℕ :=
  let c := p.config d
  let nf := p.gridCount d
  let nu := max (Real.sqrt c.D) (p.eta*c.D)
  ⌊Real.log (c.sigma/(nu*c.hf nf))/Real.log 2⌋₊

def Parameters.selectorCount (p : Parameters) (d : ℕ) : ℕ :=
  ⌈p.Csel * p.ell d⌉₊

def Parameters.fallbackProbability (p : Parameters) : ℝ :=
  p.epsilon^2/(2*Real.sqrt p.ds)

theorem Parameters.fallbackProbability_pos (p : Parameters) (he : 0 < p.epsilon) (hd : 1 ≤ p.ds) :
    0 < p.fallbackProbability := by
  unfold fallbackProbability
  exact div_pos (pow_pos he 2) (mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith)))

theorem Parameters.fallbackProbability_le_half_square (p : Parameters) (hd : 1 ≤ p.ds) :
    p.fallbackProbability ≤ p.epsilon^2 / 2 := by
  have hs : 1 ≤ Real.sqrt p.ds := by simpa using Real.sqrt_le_sqrt hd
  unfold fallbackProbability
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
  linarith

/-- The deterministic, every-reply ceiling with every Section 6/Table 1
integer parameter set to its literal expression. -/
def Parameters.rawBudget (p : Parameters) (d : ℕ) : ℕ :=
  let c := p.config d
  c.cap (p.gridCount d) (p.scaleCount d) *
    (1 + p.selectorCount d + c.Jp*c.m + c.order)

local notation "Vec" => fun d : ℕ => EuclideanSpace ℝ (Fin d)

def Parameters.algorithm (p : Parameters) (d : ℕ)
    (hab : (p.config d).a < (p.config d).b) (hN : 0 < p.gridCount d)
    (hm : 0 < (p.config d).m) (hr : 2*(p.config d).r^2 ≤ (p.config d).m)
    (initial : (Vec d)) (sel : ℕ → Fin (p.selectorCount d) → (Vec d)) (node : ℕ → ℕ → (Vec d))
    (coin : ℕ → Addr (p.gridCount d) (p.scaleCount d) →
      SqrtDiffusion.Simulation.OneCoin.Seed d (p.config d).order) : ScoreProgram (Fin d) (Vec d) :=
  cappedProgram (p.config d) hab hN hm hr initial sel node coin

theorem Parameters.algorithm_replies_le (p : Parameters) (d : ℕ)
    (hab : (p.config d).a < (p.config d).b) (hN : 0 < p.gridCount d)
    (hm : 0 < (p.config d).m) (hr : 2*(p.config d).r^2 ≤ (p.config d).m)
    (initial : (Vec d)) (sel : ℕ → Fin (p.selectorCount d) → (Vec d)) (node : ℕ → ℕ → (Vec d))
    (coin : ℕ → Addr (p.gridCount d) (p.scaleCount d) →
      SqrtDiffusion.Simulation.OneCoin.Seed d (p.config d).order)
    {x trace} (ht : Replies (p.algorithm d hab hN hm hr initial sel node coin) x trace) :
    trace.length ≤ p.rawBudget d := by
  simpa only [rawBudget] using
    cappedProgram_replies_le (p.config d) hab hN hm hr initial sel node coin ht

end SqrtDiffusion.Algorithm.Digestion
