import SqrtDiffusion.Algorithm.NovemberGridPaidRowBridge
import SqrtDiffusion.Algorithm.NovemberPaidGaussianSelector
import SqrtDiffusion.Algorithm.NovemberCappedScoreTrace

/-! One literal selector plus predictor plus corrector round. The selector
returns its paid cache to the predictor. The only raw oracle input is the
reply operation of ScoreProgram, not a function passed into the program. -/
noncomputable section
open SqrtDiffusion.Algorithm.Execution ScoreProgram
open SqrtDiffusion.Algorithm.V3Sampler SqrtDiffusion.Simulation.PhysicalTime
open SqrtDiffusion.Simulation
open SqrtDiffusion.Predictor.NovemberCausal SqrtDiffusion.Corrector.November
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
variable {N J d q : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

def paidRowTail {a b : ℝ} (hab : a < b) (hN : 0 < N)
    (η ca C ε : ℝ) (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (x : State N V)
    (g : Fin (fullHorizonPaidCount m Jp) → V)
    (tape : ∀ j : Level J,
      (paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)).Seeds a b η C ε
        (x.1,j)) (u : Level J × V) : ScoreProgram (Fin d) (State N V) :=
  let k := (x.1,u.1)
  let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)
  let h := gridPhysicalStep (N := N) a b u.1
  (paidVisitAfterCache (F.mesh k) (F.weights k) (F.cells k)
    (uniformClock a b x.1) (ca*η*h) x.2 u.2 (finitePaidNoise g)
    η (F.radius k) h C (F.order a b η C ε k) (gridPhysicalStep_pos hN hab u.1).le
    (tape u.1).2).map (fun y => (nextSite x.1 u.1,y.1))

def concretePaidRound {a b : ℝ} (hab : a < b) (hN : 0 < N)
    (η ca C ε hf σa σh : ℝ) (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (x : State N V) (hx : x.1.val < N)
    (gsel : Fin q → V) (g : Fin (fullHorizonPaidCount m Jp) → V)
    (tape : ∀ j : Level J,
      (paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)).Seeds a b η C ε
        (x.1,j)) : ScoreProgram (Fin d) (State N V) :=
  (paidSelectorAt hx hf σa σh (uniformClock a b x.1) x.2 gsel).bind
    (paidRowTail hab hN η ca C ε m Jp r hm hr radius x g tape)

/-- Raw reply bound for arbitrary answers on arbitrary tapes. The cache is
charged once; the continuation contributes at most cells minus one plus the
physical corrector ceiling. -/
theorem concretePaidRound_replies_le {a b : ℝ} (hab : a < b) (hN : 0 < N)
    {η C ε : ℝ} (hη : 0 < η) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4)
    (ca hf σa σh : ℝ) (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (x : State N V) (hx : x.1.val < N)
    (gsel : Fin q → V) (g : Fin (fullHorizonPaidCount m Jp) → V)
    (tape : ∀ j : Level J,
      (paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)).Seeds a b η C ε
        (x.1,j)) (B : ℕ)
    (hB : ∀ j : Level J, let h := gridPhysicalStep (N := N) a b j
      let R := radius (x.1,j)
      let p := physMomentOrder C R η h ε
      ((Jp+1)*m : ℕ) + (q : ℝ) + ((C+1)*p+C*(C+1)*(R^2*h/η)*p^2) ≤ (B : ℝ))
    {y trace} (ht : Replies (concretePaidRound hab hN η ca C ε hf σa σh m Jp r hm hr
      radius x hx gsel g tape) y trace) : trace.length ≤ B := by
  obtain ⟨u,t₀,t₁,h₀,h₁,rfl⟩ := (replies_bind_iff _ _ _ _).mp ht
  have hb₀ := paidSelectorAt_replies_length_le hx hf σa σh (uniformClock a b x.1) x.2
    gsel u t₀ h₀
  obtain ⟨out, t₂, t₃, h₂, h₃, rfl⟩ := (replies_bind_iff _ _ _ _).mp h₁
  cases h₃
  let k := (x.1,u.1)
  let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)
  let h := gridPhysicalStep (N := N) a b u.1
  have hp := paidVisitAfterCache_replies_bound (F.mesh k) (F.weights k) (F.cells k)
    (uniformClock a b x.1) (ca*η*h) x.2 u.2 (finitePaidNoise g) η (F.radius k) h C ε
    hη (gridPhysicalStep_pos hN hab u.1) hC hε hεhi (tape u.1).2 h₂
  rw [List.append_nil,List.length_append]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add]
  have h₀' : (t₀.length : ℝ) ≤ 1+(q : ℝ) := by exact_mod_cast hb₀
  have hcells : 0 < (Jp+1)*m := Nat.mul_pos (Nat.succ_pos _) hm
  have hm₁ : ((Jp+1)*m-1 : ℕ) + 1 = (Jp+1)*m := by omega
  have hm₂ : (((Jp+1)*m-1 : ℕ) : ℝ) + 1 = ((Jp+1)*m : ℕ) := by exact_mod_cast hm₁
  dsimp [F, paperPaidRowPlan, k, h] at hp
  have hB' := hB u.1
  dsimp only at hB'
  linarith only [hp,h₀',hm₂,hB']

set_option backward.isDefEq.respectTransparency false in
/-- On every triple of tapes the program chooses exactly the analytic row
and finishes at the installed physical-kernel endpoint. -/
theorem concretePaidRound_run {a b : ℝ} (hab : a < b) (hN : 0 < N)
    {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (ca C ε hf σa σh : ℝ) (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (x : State N V) (hx : x.1.val < N)
    (gsel : Fin q → V) (g : Fin (fullHorizonPaidCount m Jp) → V)
    (tape : ∀ j : Level J,
      (paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)).Seeds a b η C ε
        (x.1,j)) (score : ℝ → V → V) :
    let s := uniformClock a b x.1
    let j := selectAt (J := J) hx hf σa σh s (Function.uncurry (Oracle.normalizedField score)) x.2 gsel
    let F := paperPaidRowPlan hab hN η ca m Jp r hm hr radius score
    (ScoreProgram.run score (concretePaidRound hab hN η ca C ε hf σa σh m Jp r hm hr
      radius x hx gsel g tape)).1 = (nextSite x.1 j,F.readEndpoint a b η C ε score (x.1,j) ((x.2,g),tape j)) := by
  dsimp only
  simp only [concretePaidRound,run_bind,paidSelectorAt_run]
  simp only [paidRowTail,run_map]
  congr 1
  exact paperPaidRowPlan_endpoint_prepaid hab hN hη hη1 ca C ε m Jp r hm hr
    radius score _ _ g _

/-- A terminal guard prevents even a selector query after termination. The
oracle-independent tape supplies an address-indexed corrector seed, but
only the actually selected seed is read by a live round. -/
def concretePaidCapped {a b : ℝ} (hab : a < b) (hN : 0 < N)
    (η ca C ε hf σa σh : ℝ) (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (n : ℕ) (x : State N V) (scale : V → V)
    (gsel : ℕ → Fin q → V) (g : ℕ → Fin (fullHorizonPaidCount m Jp) → V)
    (tape : ∀ (_l : ℕ) (k : Addr N J),
      (paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)).Seeds a b η C ε k) :
    ScoreProgram (Fin d) V :=
  cappedScoreResult scale (fun l v =>
    if hv : v.1.val < N then
      concretePaidRound hab hN η ca C ε hf σa σh m Jp r hm hr radius v hv
        (gsel l) (g l) (fun j => tape l (v.1,j))
    else .done v) n x

theorem concretePaidCapped_replies_le {a b : ℝ} (hab : a < b) (hN : 0 < N)
    {η C ε : ℝ} (hη : 0 < η) (hC : 512 ≤ C) (hε : 0 < ε) (hεhi : ε < 1/4)
    (ca hf σa σh : ℝ) (m Jp r : ℕ) (hm : 0 < m) (hr : 2*r^2 ≤ m)
    (radius : Addr N J → ℝ) (n : ℕ) (x : State N V) (scale : V → V)
    (gsel : ℕ → Fin q → V) (g : ℕ → Fin (fullHorizonPaidCount m Jp) → V)
    (tape : ∀ (_l : ℕ) (k : Addr N J),
      (paperPaidRowPlan hab hN η ca m Jp r hm hr radius (fun _ _ => 0 : ℝ → V → V)).Seeds a b η C ε k)
    (B : ℕ)
    (hB : ∀ k : Addr N J, k.1.val < N → let h := gridPhysicalStep (N := N) a b k.2
      let R := radius k
      let p := physMomentOrder C R η h ε
      ((Jp+1)*m : ℕ) + (q : ℝ) + ((C+1)*p+C*(C+1)*(R^2*h/η)*p^2) ≤ (B : ℝ))
    {y trace} (ht : Replies (concretePaidCapped hab hN η ca C ε hf σa σh m Jp r hm hr
      radius n x scale gsel g tape) y trace) : trace.length ≤ n*B := by
  unfold concretePaidCapped at ht
  refine cappedScoreResult_replies_bound scale _ B ?_ n x y trace ht
  intro l v hl z t h
  have hv : v.1.val < N := by
    have hvN : v.1.val ≤ N := Nat.le_of_lt_succ v.1.isLt
    refine lt_of_le_of_ne hvN ?_
    intro he
    exact hl (Fin.ext he)
  rw [dite_eq_left hv] at h
  exact concretePaidRound_replies_le hab hN hη hC hε hεhi ca hf σa σh m Jp r hm hr
    radius v hv (gsel l) (g l) (fun j => tape l (v.1,j)) B (fun j => hB (v.1,j) hv) h

end SqrtDiffusion.NovemberGridPadding.SinglePath
