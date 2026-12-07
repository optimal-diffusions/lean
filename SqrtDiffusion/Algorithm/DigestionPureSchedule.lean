import SqrtDiffusion.Algorithm.DigestionLiteralGridGeometry
import SqrtDiffusion.Algorithm.DigestionLiteralLogFacts

/-! Deterministic schedule supplier for the actual relative, nodal and
selector clocks. No curvature, MSE, or prior is assumed here. -/
noncomputable section
namespace SqrtDiffusion.Algorithm.Digestion

structure Parameters.GridSetup (p : Parameters) (d : ℕ) : Prop where
  time : (p.config d).a < (p.config d).b
  count : 0 < p.gridCount d
  confidence : 1 ≤ p.ell d
  horizon : (p.config d).b-(p.config d).a ≤ p.ell d
  dimension : 1 ≤ (p.config d).D
  step : 0 < (p.config d).sigma
  fine_lower : (p.config d).sigma/(2*(p.config d).D) ≤ (p.config d).hf (p.gridCount d)
  fine_upper : (p.config d).hf (p.gridCount d) ≤ (p.config d).sigma/(p.config d).D
  fine_pos : 0 < (p.config d).hf (p.gridCount d)
  coarse_pos : 0 < (p.config d).hc (p.gridCount d) (p.scaleCount d)
  coarse_upper : (p.config d).hc (p.gridCount d) (p.scaleCount d) ≤
    (p.config d).sigma/max (Real.sqrt (p.config d).D) (p.eta*(p.config d).D)
  coarse_horizon : (p.config d).hc (p.gridCount d) (p.scaleCount d) ≤
    (p.config d).b-(p.config d).a
  selector : Real.log (Real.sqrt (1+(p.config d).precision)) ≤ (p.config d).hf (p.gridCount d)

theorem Parameters.gridSetup (p : Parameters) {d : ℕ} (hd : 1 ≤ d)
    (hds : 1 ≤ p.ds) (hη : 0 < p.eta) (hη1 : p.eta ≤ 1)
    (hδ : 0 < p.delta) (hδ1 : p.delta ≤ 1) (hε : 0 < p.epsilon) (hε1 : p.epsilon ≤ 1)
    (hσ : 0 < p.cSigma) (hσ1 : p.cSigma ≤ 1/2) (hC : 2 ≤ p.Cstar) :
    p.GridSetup d := by
  obtain ⟨hL,_,_,hT0,hTL,_,_,_⟩ := p.literal_log_geometry hd hη hη1 hδ hδ1 hε hε1
  let c := p.config d
  let L := p.baseLog d
  let T := c.b-c.a
  have hL0 : 0 ≤ L := by change (1/2:ℝ) ≤ L at hL; linarith only [hL]
  have he : p.ell d = p.Cstar*L := rfl
  have h1 : 1 ≤ p.ell d := by
    rw [he]
    have h := mul_le_mul_of_nonneg_right hC hL0
    change (1/2:ℝ) ≤ L at hL
    linarith only [h,hL]
  have hLow : (1/2:ℝ) ≤ T := (by linarith only [Real.log_two_gt_d9] :
    (1/2:ℝ) ≤ Real.log 2).trans hT0
  have hT : 0 < T := by linarith only [hLow]
  have hab : c.a < c.b := sub_pos.mp hT
  have hTall : T ≤ p.ell d := by
    refine hTL.trans ?_
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ p.Cstar by linarith only [hC]) hL0
  have hD : 1 ≤ c.D := hds.trans (le_add_of_nonneg_right (zero_le_one.trans h1))
  have hPos : 0 < c.sigma := div_pos hσ (zero_lt_one.trans_le h1)
  have hs1 : c.sigma ≤ 1/2 := (div_le_self hσ.le h1).trans hσ1
  have hStart : c.sigma ≤ T*c.D := by
    have h := mul_le_mul_of_nonneg_left hD hT.le
    exact hs1.trans (hLow.trans (by simpa only [mul_one] using h))
  obtain ⟨hN,hfPos,hfLo,hfHi,hfC,_,hCUp,_,_⟩ := p.nativeGridGeometry d hab hD hPos hη hη1 hStart
  have hMax : 1 ≤ max (Real.sqrt c.D) (p.eta*c.D) :=
    (Real.one_le_sqrt.2 hD).trans (le_max_left _ _)
  have hCh : c.hc (p.gridCount d) (p.scaleCount d) ≤ T :=
    hCUp.trans ((div_le_self hPos.le hMax).trans (hs1.trans hLow))
  have hP := (p.native_selector_clock_margin d hab hPos (zero_lt_one.trans_le hD) h1 hStart).2
  exact ⟨hab,hN,h1,hTall,hD,hPos,hfLo,hfHi,hfPos,hfPos.trans_le hfC,hCUp,hCh,hP⟩

end SqrtDiffusion.Algorithm.Digestion
