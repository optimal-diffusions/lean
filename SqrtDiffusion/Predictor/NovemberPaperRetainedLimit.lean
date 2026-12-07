import SqrtDiffusion.Predictor.NovemberPaperSourceRetention
import SqrtDiffusion.Predictor.NovemberSelectedPicardTail
import SqrtDiffusion.Predictor.NovemberRetainedStartLimit

/-! The scalar finite Picard tail supplies the existing retained-limit
receiver on the exact paper schedule. No separate analytic-limit proof is
used here; the initial starting caps remain visible at the public interface. -/
noncomputable section
open Set MeasureTheory SqrtDiffusion.Posterior
namespace SqrtDiffusion.Predictor.NovemberCausal

namespace SelectedMargins

/-- The finite-tail inequality on the paper's literal `p,τ` and iteration
count. Return the strictly positive endpoint offset needed for Cauchy disks. -/
theorem picard_finite_tail_of_paper_schedule
    {h γ L₁ lev D f w c k₀ a b Csp cPic : ℝ} (P : PaperSchedule f w c k₀ a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hc : 0 < c) (hk₀ : 0 ≤ k₀) (ha : 0 ≤ a)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hl : L₁*h*lev = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hCP : b*Csp+2*picardSlackCoeff c a ≤ cPic) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    let H' := h+2*γ*(h+τ)
    let A := a*Real.sqrt lev
    let Bv := velCoeff f w*lev
    let M := (8/c+4)*p*Real.exp 1*Real.sqrt (k₀*D)
    let KPic := Nat.ceil (cPic*L₁)
    0 < τ ∧ Bv*H' < 1 ∧ M*((A*H')*((Bv*H')^KPic/(1-Bv*H'))) ≤ 1 := by
  dsimp only
  have hd0 : 0 < D := by linarith only [hD]
  have hL₁0 : 0 < L₁ := by linarith only [hL₁]
  obtain ⟨hp,_,_,_⟩ := P.high_moment hℓ hlog
  obtain ⟨hbud,hbudD,hτ,hτh,_⟩ := paper_schedules hh hd0 hL₁0 hsp P.amp_pos P.step_bound hl hd
  refine ⟨hτ, ?_⟩
  exact picard_finite_tail_of_budgets hp hh.le hγ.le hγs hτ.le hτh
    (by linarith only [hlev]) hlevD hD (by linarith only [hf]) hw hc hk₀ ha P.small P.grid
    hbud hbudD hL₁ (by simpa only [mul_assoc] using hlog) hCP

end SelectedMargins

variable {ι : Type} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "CF" => EuclideanSpace ℂ ι

/-- On `Z_{KPic}` (represented by `KPic+1` finite tests), the exact chosen
schedule supplies the checked centered analytic limit and its real endpoint
Cauchy estimates. The Picard tail itself uses the exponent `KPic`, not
`KPic+1`. This is just the existing retained-start theorem on these inputs. -/
theorem centeredPicard_solution_of_retainedStart_paper_schedule
    (prior : Measure E) [IsProbabilityMeasure prior]
    (initial : Set E) (s : ℝ) (z : E)
    {h γ L₁ lev D f w c k₀ a b Csp cPic : ℝ} (P : SelectedMargins.PaperSchedule f w c k₀ a b Csp)
    (hh : 0 < h) (hγ : 0 < γ) (hγs : γ ≤ 1/16)
    (hlev : 1 ≤ lev) (hlevD : lev ≤ 2*D) (hD : 1 ≤ D)
    (hf : 1 ≤ f) (hw : 0 ≤ w) (hc : 0 < c) (hk₀ : 0 < k₀)
    (ha : 0 ≤ a) (haf : a ≤ 1/360) (haK : 2*a^2 ≤ k₀)
    (hL₁ : 1 ≤ L₁) (hsp : 0 < Csp) (hℓ : 1 ≤ Csp*L₁)
    (hl : L₁*h*lev = P.step) (hd : L₁*h*Real.sqrt D ≤ P.step)
    (hlog : Real.log (2+D) ≤ b*(Csp*L₁))
    (hCP : b*Csp+2*SelectedMargins.picardSlackCoeff c a ≤ cPic)
    (hInit : ∀ z₀ ∈ initial, PicardStartingCaps prior s z₀ c (k₀*D) (f*lev) (w*D)) :
    let ℓ := Csp*L₁
    let p := P.amp*ℓ
    let τ := min h (1/(p*D))
    let KPic := Nat.ceil (cPic*L₁)
    let A := a*Real.sqrt lev
    let T := centeredPicardTimeDomain h γ τ
    z ∈ picardRetainedStart prior initial s h γ τ p ℓ (KPic+1) →
    ∃ U : ℂ → CF, TendstoUniformlyOn (centeredPicardIterate prior s z) U Filter.atTop T ∧
      U 0 = 0 ∧ (∀ t ∈ interior T, HasDerivAt U (centeredVelocity prior s z (t,U t)) t) ∧
      (∀ r ∈ Icc (0:ℝ) h, HasDerivAt (fun v : ℝ => picardRealPart (U (v:ℂ)))
        (realCenteredPicardVelocity prior s z r (picardRealPart (U (r:ℂ)))) r) ∧
      (∀ r ∈ Icc (0:ℝ) h, ∀ n : ℕ,
        ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,U t)) (r:ℂ)‖ ≤
          n.factorial*A/(γ*(r+τ))^n) := by
  dsimp only
  intro hz
  have hd0 : 0 < D := by linarith only [hD]
  have hL₁0 : 0 < L₁ := by linarith only [hL₁]
  obtain ⟨hp,hMoment,hx,hxa⟩ := P.high_moment hℓ hlog
  obtain ⟨hbud,_,hτ,hτh,_⟩ := SelectedMargins.paper_schedules hh hd0 hL₁0 hsp P.amp_pos P.step_bound hl hd
  obtain ⟨hSmall,hAr,hG⟩ := SelectedMargins.gates_of_selected_schedule hp hh.le hγ.le hγs hτ.le hτh
    hlev hlevD hD hf hw hk₀ ha haf haK hc P.small hbud (by linarith only [hℓ]) hMoment hx hxa
  obtain ⟨_,hContract,hSlack⟩ := SelectedMargins.picard_finite_tail_of_paper_schedule P hh hγ hγs
    hlev hlevD hD hf hw hc hk₀.le ha hL₁ hsp hℓ hl hd hlog hCP
  exact centeredPicard_solution_of_retainedStart prior initial s z hh.le hγ hτ hp
    (by linarith only [hℓ]) hc (mul_pos hk₀ hd0) hInit hSmall _ hz
    hG.short hG.moment hG.amp hG.vel hContract hAr hSlack

end SqrtDiffusion.Predictor.NovemberCausal
