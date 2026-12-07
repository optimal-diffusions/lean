import SqrtDiffusion.Algorithm.Execution.BoundedScoreExecution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Finite raw-score execution of the heating-clock specialization of CCDR
(arXiv:2602.01338v2, Algorithms 1 and 2, Eq. (13)-(14)).
An oversized Poisson draw is rejected before its first score instruction.
One cached score at the hotter endpoint is shared by every attempt in a row.
This file proves instruction counts, separate from the row's accuracy. -/
noncomputable section
open SqrtDiffusion.Algorithm.Execution ScoreProgram
namespace SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def a (r : ℝ) : ℝ := (1+2*Real.cos ((2*Real.pi/3)*(1-r)))/3
def b (r : ℝ) : ℝ := 2/Real.sqrt 3*Real.sin ((2*Real.pi/3)*(1-r))
def adot (r : ℝ) : ℝ := (4*Real.pi/9)*Real.sin ((2*Real.pi/3)*(1-r))
def bdot (r : ℝ) : ℝ := -(4*Real.pi/(3*Real.sqrt 3))*Real.cos ((2*Real.pi/3)*(1-r))

structure FactorSeed (d : ℕ) where
  t : ℝ
  noise : EuclideanSpace ℝ (Fin d)
  anchor : EuclideanSpace ℝ (Fin d)

structure AttemptSeed (d : ℕ) where
  candidate : EuclideanSpace ℝ (Fin d)
  poisson : ℕ
  factors : List (FactorSeed d)
  coin : ℝ

def physicalQuery (u : ℝ) (x : V) : Oracle.ScoreEvaluation (ι := Fin d) :=
  ⟨u, (Oracle.noiseScale u)⁻¹ • x⟩

theorem physicalQuery_point (u : ℝ) (x : V) :
    (physicalQuery u x).physicalPoint = x := by
  change Oracle.noiseScale u • (Oracle.noiseScale u)⁻¹ • x = x
  rw [smul_smul, mul_inv_cancel₀, one_smul]
  exact (Real.exp_pos _).ne'

def pairVariance (uHot uCool : ℝ) : ℝ :=
  let t := Oracle.noiseVariance uCool
  let Δ := Oracle.noiseVariance uHot-t
  Δ*t/(Δ+t)

def factorProgram (B uCool τ : ℝ) (g x hotDenoiser : V) (w : FactorSeed d) :
    ScoreProgram (Fin d) ℝ :=
  let z := Real.sqrt (τ/2) • w.noise
  let anchor := g+Real.sqrt (τ/2) • w.anchor
  let p := a w.t • x + (1-a w.t) • anchor + b w.t • z
  let v := adot w.t • (x-anchor) + bdot w.t • z
  .call (physicalQuery uCool p) (fun raw =>
    let denoiser := p+Oracle.noiseVariance uCool • raw
    let weight := (Oracle.noiseVariance uCool)⁻¹ * inner ℝ v (denoiser-hotDenoiser)
    .done ((B + max (-B) (min B weight))/(2*B)))

def factorProduct (B uCool τ : ℝ) (g x hotDenoiser : V) :
    List (FactorSeed d) → ScoreProgram (Fin d) ℝ
  | [] => .done 1
  | w :: ws => (factorProgram B uCool τ g x hotDenoiser w).bind fun z =>
    (factorProduct B uCool τ g x hotDenoiser ws).bind fun y => .done (z*y)

theorem factorProduct_bounded (B uCool τ : ℝ) (g x hotDenoiser : V) (ws : List (FactorSeed d)) :
    CallsAtMost ws.length (factorProduct B uCool τ g x hotDenoiser ws) := by
  induction ws with
  | nil => exact .done 0 _
  | cons w ws ih =>
    have h : CallsAtMost 1 (factorProgram B uCool τ g x hotDenoiser w) :=
      .call _ _ (fun _ => .done 0 _)
    simpa only [factorProduct,List.length_cons,Nat.add_comm,Nat.add_zero,Nat.zero_add] using
      h.bind _ (fun z => ih.bind _ (fun y => CallsAtMost.done 0 (z*y)))

def attempts (B uCool τ : ℝ) (n : ℕ) (g hotDenoiser safety : V) :
    List (AttemptSeed d) → ScoreProgram (Fin d) V
  | [] => .done safety
  | w :: ws =>
    if w.poisson ≤ n ∧ w.poisson ≤ w.factors.length then
      let x := g+Real.sqrt τ • w.candidate
      (factorProduct B uCool τ g x hotDenoiser (w.factors.take w.poisson)).bind fun prob =>
        if w.coin ≤ prob then .done x else attempts B uCool τ n g hotDenoiser safety ws
    else attempts B uCool τ n g hotDenoiser safety ws

theorem attempts_bounded (B uCool τ : ℝ) (n : ℕ) (g hotDenoiser safety : V)
    (ws : List (AttemptSeed d)) :
    CallsAtMost (n*ws.length) (attempts B uCool τ n g hotDenoiser safety ws) := by
  induction ws with
  | nil => exact .done 0 _
  | cons w ws ih =>
    rw [attempts]
    split
    next h =>
      have hList := factorProduct_bounded B uCool τ g
        (g+Real.sqrt τ • w.candidate) hotDenoiser (w.factors.take w.poisson)
      have hTake : (w.factors.take w.poisson).length ≤ n := by
        rw [List.length_take]
        exact (min_le_left _ _).trans h.1
      have hnext (p : ℝ) : CallsAtMost (n*ws.length)
          (if w.coin ≤ p then .done (g+Real.sqrt τ • w.candidate)
            else attempts B uCool τ n g hotDenoiser safety ws) := by
        split
        · exact CallsAtMost.done _ _
        · exact ih
      simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_comm] using
        (hList.mono hTake).bind _ hnext
    next => exact ih.mono (by simp only [List.length_cons,Nat.mul_succ]; omega)

def rowProgram (B uHot uCool : ℝ) (n : ℕ) (y : V) (ws : List (AttemptSeed d)) :
    ScoreProgram (Fin d) V :=
  .call (physicalQuery uHot y) fun raw =>
    let tHot := Oracle.noiseVariance uHot
    let Δ := tHot-Oracle.noiseVariance uCool
    let g := y+Δ • raw
    let denoiser := y+tHot • raw
    attempts B uCool (pairVariance uHot uCool) n g denoiser y ws

theorem rowProgram_bounded (B uHot uCool : ℝ) (n : ℕ) (y : V) (ws : List (AttemptSeed d)) :
    CallsAtMost (n*ws.length+1) (rowProgram B uHot uCool n y ws) :=
  .call _ _ (fun _raw => attempts_bounded _ _ _ _ _ _ _ _)

structure RowSeed (d : ℕ) where
  uHot : ℝ
  uCool : ℝ
  attempts : List (AttemptSeed d)

def fullProgram (B : ℝ) (n : ℕ) (y : V) : List (RowSeed d) → ScoreProgram (Fin d) V
  | [] => .done y
  | w :: ws => (rowProgram B w.uHot w.uCool n y w.attempts).bind fun x =>
      fullProgram B n x ws

theorem fullProgram_bounded (B : ℝ) (n R : ℕ) (y : V) (ws : List (RowSeed d))
    (hR : ∀ w ∈ ws, w.attempts.length ≤ R) :
    CallsAtMost ((n*R+1)*ws.length) (fullProgram B n y ws) := by
  induction ws generalizing y with
  | nil => exact .done 0 _
  | cons w ws ih =>
    rw [fullProgram]
    have h1 := (rowProgram_bounded B w.uHot w.uCool n y w.attempts).mono
      (Nat.add_le_add_right (Nat.mul_le_mul_left n (hR w (by simp))) 1)
    have h2 : ∀ x, CallsAtMost ((n*R+1)*ws.length) (fullProgram B n x ws) :=
      fun x => ih x (fun v hv => hR v (by simp only [List.mem_cons]; exact Or.inr hv))
    simpa only [List.length_cons,Nat.mul_succ,Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.add_comm] using h1.bind _ h2

theorem fullProgram_replies_bound (B : ℝ) (n R : ℕ) (y : V) (ws : List (RowSeed d))
    (hR : ∀ w ∈ ws, w.attempts.length ≤ R) {z : V} {trace : List (ScoreEvent (Fin d))}
    (ht : Replies (fullProgram B n y ws) z trace) :
    trace.length ≤ (n*R+1)*ws.length :=
  (fullProgram_bounded B n R y ws hR).replies_length ht

end SqrtDiffusion.NovemberGridPadding.SinglePath.CappedFORS
