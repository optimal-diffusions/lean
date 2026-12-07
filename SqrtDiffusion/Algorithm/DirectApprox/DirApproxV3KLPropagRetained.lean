import SqrtDiffusion.Algorithm.DirectApprox.DirApproxV3KLPropagMain

/-!
# Propagation: the certified sets `T_m = {z | RhoGood … z m}` and the retention clause `DirKLRowRetained`

`docs/implementation/T5-v3-propagation.md`.

* `dirKLPropagRowSet`: `T_m := {z | RhoGood ϑ_r … z m}` (exactly the exact-score certificates, no change of constants);
* `dirKLPropagRowCerts`: `DirKLRowCerts` with these sets (measurable: `measurableSet_rhoGood`);
* `dirKLRowRetained_propag`: `DirKLRowRetained` for these sets, from `dirKL_rhoGood_of_prefix` (the manuscript's `lem:propagation` (c): a history retained at
  a late evaluation has accepted every earlier test; the exact counterpart of its starting point carries the certificates of the preceding rows).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6400000
noncomputable section
open MeasureTheory ProbabilityTheory Set Classical InformationTheory
open scoped RealInnerProductSpace ENNReal BigOperators

namespace SqrtDiffusion.Algorithm.DirectApprox
open SqrtDiffusion.Posterior SqrtDiffusion.Parameters SqrtDiffusion.Predictor SqrtDiffusion.DirRes
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.RetainedAssembly
open SqrtDiffusion.RhoJ.ExpG (DirKLChain DirKLDispHyp)
universe u

section Sets

variable {ι : Type u} [Fintype ι]
variable (S : DirApproxSchedData) (h : ℝ) (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s ϑ : ℝ)

/-- **The certified set of the row `m`**: the starting points whose exact-score counterpart carries `RhoGood ϑ … z m`. -/
def dirKLPropagRowSet (m : ℕ) : Set (EuclideanSpace ℝ ι) :=
  {z | RhoJ.ExpG.RhoGood ϑ cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2) (S.tol h) S.L2 S.d1 z m}

/-- **`DirKLRowCerts` with `T_m = {z | RhoGood … z m}`** (measurable by `measurableSet_rhoGood`). -/
def dirKLPropagRowCerts (hlo : RhoJ.ExpG.thetaLo ≤ ϑ) (hhi : ϑ ≤ 1 / 32) : DirKLRowCerts S h cρ prior s ϑ where
  set := dirKLPropagRowSet S h cρ prior s ϑ
  meas := fun m => RhoJ.ExpG.measurableSet_rhoGood ϑ cρ prior S.sched.common.two_le_J s h S.X.Cstar (1 / S.L2 ^ 2)
    (S.tol h) S.L2 S.d1 m
  good := fun m _ z hz => hz
  theta_lo := hlo
  theta_hi := hhi

end Sets

section Retained

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- **The retention clause for the sets `T_m = {z | RhoGood … z m}`** (`lem:propagation`). -/
theorem dirKLRowRetained_propag (S : DirApproxSchedData) {h : ℝ} (cρ : ℝ) [RhoJ.RhoJOK S.J cρ]
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] (s : ℝ)
    (hJ : 2 ≤ (schedParams S h).J) (hNv : 0 < (schedParams S h).Nval)
    (hKJ : (schedParams S h).K ≤ (schedParams S h).J) (hh6 : h ≤ 1 / 6)
    (score : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (k : DirKLConsts) (kn kv : DirKLNodeConsts) (Ec εn : ℝ) (kl : DirKLKLParams)
    {ϑ' : ℝ} {N : ℕ} (hN : 0 < N) {b R' : ℝ} (hb : b = S.L2)
    (C : DirKLChain (N := N) ϑ' b S.d1 h cρ (schedParams S h) k kn Ec εn kl)
    (Dh : DirKLDispHyp (N := N) ϑ' b S.d1 h (schedParams S h) kn Ec εn R')
    (Num : DirKLGoodNum h S.d1 Ec k kn kv)
    {c R : ℝ} (G : DirKLPropagGuards (N := N) S h k kl cρ Ec εn R c)
    (hδaux : (6 + 10 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2) * h * εn +
      2 * (schedParams S h).Cstar * Real.exp cρ * ((N + 1 : ℕ) : ℝ) ^ 2 * h *
        dirWireDataBound N b (schedParams S h).L Ec εn + (Real.exp (3 * h) - 1) * Ec ≤ 1)
    {ϑr : ℝ} (hϑr0 : RhoJ.ExpG.thetaLo ≤ ϑr)
    (hϑr : ϑr ≤ 1 / 131 * (16 * S.d1) / (5 / 2 * (16 * S.d1) + 1218 * 1))
    (barX : Fin (S.J + 2) → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (L c' : ℝ) :
    DirKLRowRetained S h cρ prior s hJ hNv hKJ score k kn kv Ec kl barX L c'
      (dirKLPropagRowCerts S h cρ prior s ϑr hϑr0 (thetaStar_le_thirtysecond Num.hd1 hϑr)).set := by
  intro e he q hq
  obtain ⟨⟨⟨hret, -⟩, -⟩, -⟩ := hq
  obtain ⟨σ, i⟩ := e
  have hmain : ∀ m : ℕ, m ≤ (schedParams S h).K →
      (∀ τ, DirKLPre (schedParams S h) m τ → τ < σ) →
      q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr m := by
    intro m hm hτσ
    exact dirKL_rhoGood_of_prefix prior S hJ hNv hKJ hh6 score s k kn kv Ec εn kl hN hb C Dh Num G hδaux hϑr0 hϑr m hm q
      (fun τ hτ => hret.2 τ (hτσ τ hτ)) (fun τ hτ => hret.1 τ (hτσ τ hτ))
  cases σ with
  | cache => exact absurd he id
  | startCov => exact absurd he id
  | eulerCov l => exact absurd he id
  | node kk i' j =>
    have hk : 0 < kk.val := he
    show q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr (kk.val - 1)
    exact hmain _ (by have := kk.2; omega) (fun τ hτ => dirKLPre_lt_node τ (dirKLPre_mono (by omega) hτ) kk rfl i' j)
  | auxCov kk pt =>
    show q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr kk.val
    exact hmain _ kk.2.le (fun τ hτ => dirKLPre_lt_aux τ hτ kk rfl pt)
  | validation i' j =>
    show q.1 ∈ dirKLPropagRowSet S h cρ prior s ϑr ((schedParams S h).K - 1)
    exact hmain _ (by omega) (fun τ hτ => dirKLPre_lt_validation τ (dirKLPre_mono (by omega) hτ) i' j)

end Retained

end SqrtDiffusion.Algorithm.DirectApprox
