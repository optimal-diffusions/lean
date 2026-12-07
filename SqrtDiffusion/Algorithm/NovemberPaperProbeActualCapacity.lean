import SqrtDiffusion.Algorithm.NovemberPaperRoundedProbeGeometry
import SqrtDiffusion.Algorithm.NovemberPaperProbeAtJointConfidence

/-! The numerical selector margin applies at every live capacity of the
literal rounded grid, with the same selected clock and tape as the caller. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.Posterior

theorem paper_probe_at_actual_capacity
    {U D η cs ch C L₀ floor rate c : ℝ}
    (hU : 0 < U) (hD : 1 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hcs : 0 < cs) (hch : 0 < ch) (hC : 1 ≤ C) (hL₀ : 1 ≤ L₀)
    (hc : 0 < c) (hrate : 0 < rate) :
    let k := C*L₀
    let L := 2*c*k
    let CBank := (Real.log 5+1)/(Real.log 2/4)
    let R := conditioningRadiusCoefficient (1/32) (16+C) rate*(1+floor)*(1+C)
    let σ := ch/(4*k)
    let N := paperGridCount U D σ
    let J := paperGridDepth U D σ η
    let hf := paperFineStep U D σ
    1 ≤ U*D/(4*σ) →
    cs*ch ≤ 1 →
    cs*ch ≤ min (1/(32*R)) ((1/32)/(8*C)) →
    cs*ch ≤ (1/8:ℝ)^2/(72^2*2*CBank*R) →
    Real.exp (-floor*k) ≤ cs*η*ch/(2*k*D) →
    2*CBank*96^2/rate^2 ≤ C →
    ∀ (i : ℕ) (hi : i < N),
    let H := step hf (capacity J i hi)
    let u := (cs*η)*H
    let tol := σ/(8*H)
    let r := Real.sqrt u*(tol/3)
    u ≤ 1 ∧ Real.exp (-floor*k) ≤ u ∧
    u*k*D ≤ min (1/(32*R)) ((1/32)/(8*C)) ∧
    u*k*D ≤ (1/8:ℝ)^2/(72^2*2*CBank*R) ∧
    r^2 ≤ D ∧ Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ tol/3 ∧ u*r^2*L ≤ c := by
  intro k L CBank R σ N J hf hcount hUnit hPrec hBank hFloor hLarge i hi H
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hL₀)
  obtain ⟨hH,hLo,hHi,hDim⟩ := paper_dyadic_step_supplies_probe_geometry hU hD hη hη1 hch hk
    hcount (capacity J i hi) (capacity_mem hi).1
  exact paper_probe_margins_at_joint_confidence hH hD hη hη1 hcs hch hC hL₀ hc hrate
    hUnit hLo hHi hDim hPrec hBank hFloor hLarge

end SqrtDiffusion.NovemberGridPadding.SinglePath
