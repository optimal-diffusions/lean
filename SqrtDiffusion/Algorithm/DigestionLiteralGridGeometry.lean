import SqrtDiffusion.Algorithm.DigestionCutoffCalibration
import SqrtDiffusion.Predictor.NovemberPaperGridScalars

/-! The exact new Section 6 grid is the checked rounding identity at the
analytical scale σ/4. The algorithm still uses its original σ, fine ceiling
and coarse floor; the reparametrization is only in the arithmetic proof. -/
noncomputable section
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Predictor.NovemberCausal.SelectedMargins
namespace SqrtDiffusion.Algorithm.Digestion

theorem Parameters.nativeGridGeometry (p : Parameters) (d : ℕ)
    (hT : (p.config d).a < (p.config d).b)
    (hD : 1 ≤ (p.config d).D) (hσ : 0 < (p.config d).sigma)
    (hη : 0 < p.eta) (hη1 : p.eta ≤ 1)
    (hStart : (p.config d).sigma ≤ ((p.config d).b-(p.config d).a)*(p.config d).D) :
    let c := p.config d
    let hf := c.hf (p.gridCount d)
    let J := p.scaleCount d
    let hc := c.hc (p.gridCount d) J
    let ν := max (Real.sqrt c.D) (c.eta*c.D)
    0 < p.gridCount d ∧ 0 < hf ∧ c.sigma/(2*c.D) ≤ hf ∧ hf ≤ c.sigma/c.D ∧
      hf ≤ hc ∧ c.sigma/(2*ν) < hc ∧ hc ≤ c.sigma/ν ∧
      hc⁻¹ ≤ 2*ν/c.sigma ∧ (J:ℝ) ≤ Real.logb 2 (2*Real.sqrt c.D) := by
  intro c hf J hc ν
  let T := c.b-c.a
  let s := c.sigma/4
  have hT0 : 0 < T := sub_pos.mpr hT
  have hD0 : 0 < c.D := zero_lt_one.trans_le hD
  have hScale : 4*s = c.sigma := by unfold s; ring
  have hs : 0 < s := div_pos hσ (by norm_num)
  have hCount : 1 ≤ T*c.D/(4*s) := by
    rw [hScale]
    exact (le_div_iff₀ hσ).mpr (by simpa only [one_mul] using hStart)
  have hn : p.gridCount d = paperGridCount T c.D s := by
    unfold Parameters.gridCount paperGridCount
    change ⌈T*c.D/c.sigma⌉₊ = _
    rw [hScale]
  have hN : 0 < p.gridCount d := by
    have h := hCount.trans (Nat.le_ceil (T*c.D/(4*s)))
    rw [← show paperGridCount T c.D s = ⌈T*c.D/(4*s)⌉₊ from rfl, ← hn] at h
    exact Nat.cast_pos.mp (zero_lt_one.trans_le h)
  have hehf : hf = paperFineStep T c.D s := by
    unfold hf ProgramConfig.hf paperFineStep T
    rw [hn]
  have heJ : J = paperGridDepth T c.D s c.eta := by
    unfold J Parameters.scaleCount paperGridDepth
    change ⌊Real.log (c.sigma/(ν*hf))/Real.log 2⌋₊ = _
    rw [← hehf,hScale]
    simp only [ν,Real.logb,max_comm,mul_comm (max _ _)]
  have hehc : hc = paperCoarseStep T c.D s c.eta := by
    unfold hc ProgramConfig.hc paperCoarseStep
    change step hf J = _
    rw [← hehf, ← heJ]
    simp [step,cells]
  obtain ⟨hhf,hfLo,hfHi,_⟩ := fine_step_rounding hT0 hD0 hs hCount
  obtain ⟨hA,hB,hC,hP⟩ := coarse_step_rounding (D := c.D) (η := c.eta) hT0 hD hs hη hη1 hCount
  have h2 : 2*s = c.sigma/2 := by unfold s; ring
  have hν : 0 < ν := (Real.sqrt_pos.2 hD0).trans_le (le_max_left _ _)
  rw [← hehf,h2,div_div] at hfLo
  rw [← hehf,hScale] at hfHi
  rw [← hehf] at hhf
  rw [← hehf, ← hehc] at hA
  rw [← hehc,h2,div_div, max_comm (c.eta*c.D)] at hB
  rw [← hehc,hScale,max_comm (c.eta*c.D)] at hC
  rw [← heJ] at hP
  have hInv : hc⁻¹ ≤ 2*ν/c.sigma := by
    have hpos : 0 < c.sigma/(2*ν) := by positivity
    have hTmp := (inv_le_inv₀ (hpos.trans hB) hpos).2 hB.le
    rwa [show (c.sigma/(2*ν))⁻¹ = 2*ν/c.sigma by exact inv_div _ _] at hTmp
  have hPow : (2:ℝ)^J ≤ 2*Real.sqrt c.D :=
    hP.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))
  have hJbound : (J:ℝ) ≤ Real.logb 2 (2*Real.sqrt c.D) := by
    rw [← Real.rpow_natCast] at hPow
    exact (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).2 hPow
  exact ⟨hN,hhf,hfLo,hfHi,hA,hB,hC,hInv,hJbound⟩

end SqrtDiffusion.Algorithm.Digestion
