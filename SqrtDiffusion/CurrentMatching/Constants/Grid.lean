import SqrtDiffusion.CurrentMatching.Constants.Table

/-! Fine and coarse rounding bounds for the very same installed source
configuration. The coarse lower endpoint is strict, as in the manuscript. -/
noncomputable section
namespace SqrtDiffusion.CurrentMatching.Constants
open SqrtDiffusion.CurrentUpper SqrtDiffusion.Algorithm.Digestion

theorem CommonCalibration.grid_geometry (S : CommonCalibration) {d : ℕ}
    (hd : 1≤d) {ds ε δ η : ℝ} (hds : 1≤ds)
    (hε : 0<ε) (hε1 : ε≤1) (hδ : 0<δ) (hδ1 : δ≤1) (hη : 0<η) (hη1 : η≤1) :
    let p := S.parameters ds ε δ η
    let c := S.config d ds ε δ η
    let N := p.gridCount d
    let J := p.scaleCount d
    let ν := max (Real.sqrt c.D) (η*c.D)
    0<N ∧ 0<c.hf N ∧ c.sigma/(2*c.D)≤c.hf N ∧ c.hf N≤c.sigma/c.D ∧
      c.hf N≤c.hc N J ∧ c.sigma/(2*ν)<c.hc N J ∧ c.hc N J≤c.sigma/ν := by
  intro p c N J ν
  have hC : 2≤p.Cstar := by
    have H := S.confidence.large
    change 64≤p.Cstar at H
    linarith only [H]
  have g := p.gridSetup hd hds hη hη1 hδ hδ1 hε hε1
    S.tuning.source.tuning.sigmaScale_pos S.tuning.source.tuning.sigmaScale_le_half hC
  obtain ⟨_,_,_,hT,_,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  have hσhalf : (p.config d).sigma≤1/2 :=
    (div_le_self S.tuning.source.tuning.sigmaScale_pos.le g.confidence).trans
      S.tuning.source.tuning.sigmaScale_le_half
  have hTime : (1/2:ℝ)≤(p.config d).b-(p.config d).a :=
    (by linarith only [Real.log_two_gt_d9] : (1/2:ℝ)≤Real.log 2).trans hT
  have hStart : (p.config d).sigma≤((p.config d).b-(p.config d).a)*(p.config d).D :=
    hσhalf.trans (hTime.trans (le_mul_of_one_le_right (sub_nonneg.mpr g.time.le) g.dimension))
  obtain ⟨hN,hf,hfl,hfu,hfc,hcl,hcu,_,_⟩ :=
    p.nativeGridGeometry d g.time g.dimension g.step hη hη1 hStart
  exact ⟨hN,hf,hfl,hfu,hfc,hcl,hcu⟩

/-- With a single dyadic scale the fine and coarse length are equal; both
rounding inequalities and all admissibility endpoints remain covered. -/
theorem CommonCalibration.one_scale (S : CommonCalibration) (d : ℕ) (ds ε δ η : ℝ)
    (hJ : (S.parameters ds ε δ η).scaleCount d=0) :
    let p := S.parameters ds ε δ η
    let c := S.config d ds ε δ η
    c.hc (p.gridCount d) (p.scaleCount d)=c.hf (p.gridCount d) := by
  intro p c
  rw [hJ]
  exact SqrtDiffusion.Algorithm.UniformDyadicSelector.step_zero _

/-- At the allowed endpoint eta=1 both predictor logarithms reduce to one. -/
theorem CommonCalibration.eta_one_counts (S : CommonCalibration) (d : ℕ) (ds ε δ : ℝ) :
    let c := S.config d ds ε δ 1
    c.eta=1 ∧ c.Jp=Nat.ceil S.tuning.source.tuning.CJ ∧
      c.r=Nat.ceil S.tuning.source.tuning.Cr := by
  intro c
  refine ⟨rfl,?_,?_⟩
  · change Nat.ceil (S.tuning.source.tuning.CJ*Real.log (Real.exp 1/(1:ℝ)))=_
    rw [div_one,Real.log_exp,mul_one]
  · change Nat.ceil (S.tuning.source.tuning.Cr*Real.log (Real.exp 1/(1:ℝ)))=_
    rw [div_one,Real.log_exp,mul_one]

end SqrtDiffusion.CurrentMatching.Constants
