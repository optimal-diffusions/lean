import SqrtDiffusion.Algorithm.DigestionFixedSelectorHistory

/-! Apply the proved Gaussian-probe source estimate at the actual fixed
precision set before selection. The regional margin theorem is re-used only
one address at a time; the chronological union is the new selector's event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.NovemberGridPadding SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.NovemberGridPadding.GaussianSelector
open SqrtDiffusion.Channel SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open scoped ENNReal

namespace SqrtDiffusion.Algorithm.Digestion

variable {ι : Type} [Fintype ι]
local notation "V" => EuclideanSpace ℝ ι

set_option maxHeartbeats 1000000 in
theorem fixedBankBad_le_of_log_precision {N J q : ℕ}
    (prior : Measure V) [IsProbabilityMeasure prior] (oracle : ℝ × V → V) (ho : Measurable oracle)
    {a b prec σ δ tail κ D k rate L c bOrd floor : ℝ}
    (hab : a < b) (hprec : 0 < prec) (hσ : 0 < σ) (hq : 0 < q)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2) (hκ : 1 ≤ κ) (hD : 1 ≤ D)
    (hk : 2 ≤ k) (hrate : 0 ≤ rate) (hbOrd : 0 < bOrd) (hkD : k ≤ bOrd*D)
    (hFloor₀ : 0 ≤ floor) (hL : 0 < L) (hc : 0 < c)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+tail ≤ κ*D)
    (s : Site N) (hs : s.val < N) :
    let hf := (b-a)/(N:ℝ)
    let H := step hf (capacity J s.val hs)
    let tol := σ/(8*H)
    let r := Real.sqrt prec*(tol/3)
    let CBank := (Real.log 5+1)/(Real.log 2/4)
    let CRadius := conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)
    prec ≤ 1 → Real.exp (-floor*k) ≤ prec →
    prec*k*D ≤ min (1/(32*CRadius)) ((1/32)/(8*bOrd)) →
    prec*k*D ≤ (1/8:ℝ)^2/(72^2*2*CBank*CRadius) →
    r^2 ≤ D → Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ tol/3 →
    prec*r^2*L ≤ c →
    ((Channel.outputLaw prior (uniformClock a b s)).prod (probeLaw q))
      (fixedBankBad (J:=J) prior a b prec σ oracle s) ≤
        gaussianSiteSourceBudget J q prior oracle a b
          (siteCoefficient (J:=J) hf prec s) σ D κ tail k L c s := by
  intro hf H tol r CBank CRadius h1 hfloor hgate hscale hr he hshift
  let v := siteCoefficient (J:=J) hf prec s
  have hfpos : 0 < hf := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hs))
  have hH : 0 < H := step_pos hfpos _
  have hv : v = prec/H := by simp [v,siteCoefficient,hs,H]
  have hvpos : 0 < v := hv ▸ div_pos hprec hH
  have huv : v*H = prec := by rw [hv,div_mul_cancel₀ _ hH.ne']
  have h := selectorBankBad_le_of_log_precision (J:=J) prior oracle ho
    hab hvpos hσ hq hδ hb hκ hD hk hrate hbOrd hkD hFloor₀ hL hc hΘ s hs
  dsimp only at h
  change (v*H ≤ 1) → _ at h
  rw [huv] at h
  exact h h1 hfloor hgate hscale hr he hshift

end SqrtDiffusion.Algorithm.Digestion
