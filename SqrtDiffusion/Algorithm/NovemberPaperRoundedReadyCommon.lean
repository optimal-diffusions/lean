import SqrtDiffusion.Algorithm.NovemberPaperCommonLocalMargins
import SqrtDiffusion.Algorithm.NovemberPaperRoundedProbeGeometry

/-! Every actual rounded valid address meets all local Ready geometry
at the same common confidence and the programmed clipping radius. -/
noncomputable section
namespace SqrtDiffusion.NovemberGridPadding.SinglePath
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
open SqrtDiffusion.Algorithm.UniformDyadicSelector SqrtDiffusion.Corrector.November

theorem paper_ready_rates_of_common_local_margins
    {a b U D η ch ca amp C L₀ kt r0 rL clip : ℝ}
    (hU : 0 < U) (hWidth : b-a=U) (hD : 1 ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hch : 0 < ch) (hC : 1 ≤ C) (hL₀ : 1 ≤ L₀)
    (hLocal : PaperCommonLocalMargins ca amp C ch kt r0 rL clip) :
    let k := C*L₀
    let σ := ch/(4*k)
    let N := paperGridCount U D σ
    let J := paperGridDepth U D σ η
    1 ≤ U*D/(4*σ) → ∀ j ≤ J,
      let h := step ((b-a)/(N:ℝ)) j
      let L := 4*σ/h
      1 ≤ L ∧ L ≤ 2*D ∧ k*h*L = ch ∧ k*h*Real.sqrt D ≤ ch ∧ k*η*h*D ≤ ch ∧
        h*(clip*Real.sqrt (η*L))^2/(2*η) ≤ boundedLossEnergyThreshold (Real.exp (-k)/1000) := by
  intro k σ N J hcount j hj h L
  have hk : 0 < k := mul_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hL₀)
  have hσ : 0 < σ := by dsimp only [σ]; positivity
  obtain ⟨hlo,hhi⟩ := paper_candidate_in_range hU (zero_lt_one.trans_le hD) hσ hcount hj
  have hLo : paperFineStep U D σ ≤ h := by
    simpa only [h,hWidth,step,cells,Nat.cast_pow,Nat.cast_ofNat,paperFineStep,N] using hlo
  have hHi : h ≤ paperCoarseStep U D σ η := by
    simpa only [h,hWidth,step,cells,Nat.cast_pow,Nat.cast_ofNat,paperFineStep,N] using hhi
  obtain ⟨_,⟨hL,hLD⟩,hstep,hsqrt,hdim⟩ :=
    optimized_parameter_check hU hD hch hk hη hη1 hcount hLo hHi
  exact ⟨hL,hLD,hstep,hsqrt,hdim,hLocal.physicalEnergy hL₀ (zero_le_one.trans hL) hη hstep⟩

end SqrtDiffusion.NovemberGridPadding.SinglePath
