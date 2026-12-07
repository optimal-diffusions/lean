import SqrtDiffusion.Algorithm.NovemberGridProbeLogAccuracy

/-! The logarithmic-precision nominal sandwich estimate supplies the exact
probe-failure premise of the actual all-level source-start gate. Our
convenient upper bound charges the P1 estimate twice, not once per level. -/

open MeasureTheory ProbabilityTheory Set SqrtDiffusion.Diffusion
open SqrtDiffusion.Algorithm.UniformDyadicSelector
open SqrtDiffusion.Posterior SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
noncomputable section

namespace SqrtDiffusion.NovemberGridPadding.GaussianSelector

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι

/-- The actual Gaussian-selector source gate, summed over all levels at
one site, with neither a nominal sandwich nor pointwise learned accuracy
as a hypothesis. The learned MSE is taken at the actual two query times. -/
theorem analyticPanel_gaussianSelector_sourceGate_of_log_precision
    {N J q : ℕ} {V A : Type} [MeasurableSpace V] [MeasurableSpace A] (hq : 0 < q)
    (prior : Measure E) [IsProbabilityMeasure prior]
    {C₀ eta a b δ t₀ κ D k rate L c bOrd floor σa σh : ℝ} (hC : 0 ≤ C₀)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂prior) ≤ ENNReal.ofReal C₀)
    (heta : 0 ≤ eta) (hab : a < b) (hN : 0 < N)
    (hδ : 0 < δ) (hb : b ≤ -Real.log δ/2) (hσa : 0 < σa) (hσh : 0 < σh)
    (hκ : 1 ≤ κ) (hD : 1 ≤ D) (hk : 2 ≤ k) (hrate : 0 ≤ rate)
    (hbOrd : 0 < bOrd) (hkD : k ≤ bOrd*D) (hFloor₀ : 0 ≤ floor)
    (hL : 0 < L) (hc : 0 < c)
    (hΘ : 16*Channel.intrinsicDimension (Fintype.card ι) δ prior.support+t₀ ≤ κ*D)
    (oracle : ℝ × E → E) (hOracle : Measurable oracle)
    (ν : Measure V) [IsProbabilityMeasure ν]
    (predict : (State N E × Level J) × V → A) (hPredict : Measurable predict)
    (pad : Draw J A) (n : ℕ) (s : Site N) (hs : s.val < N)
    (F : Level J → ℝ) (hF0 : 32*(κ*D) ≤ F 0) :
    let hf := (b-a)/(N:ℝ)
    let H := step hf (capacity J s.val hs)
    let u := σa*H
    let TOL := σh/(8*H)
    let r := Real.sqrt u*(TOL/3)
    let CBank := (Real.log 5+1)/(Real.log 2/4)
    let CRadius := conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)
    (∀ j : Level J, 0 < j.val → 4*σh/step hf j.val ≤ F j) →
    u ≤ 1 → Real.exp (-floor*k) ≤ u →
    u*k*D ≤ min (1/(32*conditioningRadiusCoefficient (1/32) κ rate*(1+floor)*(1+bOrd)))
      ((1/32)/(8*bOrd)) →
    u*k*D ≤ (1/8:ℝ)^2/(72^2*2*CBank*CRadius) →
    r^2 ≤ D → Real.exp (-rate*k)*Real.sqrt (2*k*CBank) ≤ TOL/3 →
    u*r^2*L ≤ c →
    let clock := uniformClock a b s
    let timeQuery := clock + Real.log (Oracle.queryScale u)
    let B₀ := ∫⁻ z, learnedErrorSq prior oracle clock z ∂Channel.outputLaw prior clock
    let B₁ := ∫⁻ z, learnedErrorSq prior oracle timeQuery z ∂Channel.outputLaw prior timeQuery
    let μ := probeLaw (ι := ι) q
    let S := select (N := N) (J := J) (q := q) (uniformClock a b) hf σa σh oracle
    let draw := seededRound S predict
    let tape := Measure.infinitePi (fun _ : ℕ => μ.prod ν)
    let P := analyticPanelGridLaw prior hC hm heta hab.le N
    let Vj (j : Level J) := ((rawVisitLaw draw pad P tape n s).restrict
      {v : E × ((Fin q → E) × V) | (draw ((s,v.1),v.2)).1 = j}).map (fun v => (v.1,v.2.2))
    let bad (j : Level J) := (picardSourceStartingSet prior clock (κ*D) (F j))ᶜ
    (∑ j, Vj j (bad j ×ˢ univ)) ≤ ENNReal.ofReal (Real.exp (-t₀))+
      ((ENNReal.ofReal (Real.exp (-t₀))+B₀/ENNReal.ofReal (r^2))+
        (((ENNReal.ofReal (2*Real.exp (-(q:ℝ)/256))+
          ((q:ℝ≥0∞)*ENNReal.ofReal ((1/2:ℝ)^k)+ENNReal.ofReal (Real.exp (-(q:ℝ)))))+
          (q:ℝ≥0∞)*ENNReal.ofReal (Real.exp (-L/(2*c))))+
          ENNReal.ofReal (Real.exp (1+c/(2*L)+(u*(32*(κ*D)))/2))*B₁/ENNReal.ofReal (r^2))) := by
  dsimp only
  intro hF hu hFloor hprec hScale hAnchor hExp hShift
  have hhf : 0 < (b-a)/(N:ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hClock := (uniformClock_mem hN hab.le s).2.trans hb
  apply (analyticPanel_gaussianSelector_sourceGate_exception prior hC hm heta hab.le hN
    hδ hb hhf hσh (one_le_mul_of_one_le_of_one_le hκ hD) hΘ oracle hOracle
    ν predict hPredict pad n s hs F hF0 hF).trans
  apply add_le_add le_rfl
  exact covarianceProbePass_bad_le_of_log_precision hs hq prior oracle hOracle
    hhf hσa hσh hδ hClock hκ hD hk hrate hbOrd hkD hFloor₀ hL hc hΘ
    hu hFloor hprec hScale hAnchor hExp hShift

/-- The exact MSE threshold underlying the receiver, expressed in the
paper's site length and absolute probe/step constants. -/
theorem selector_thresholdSq_at_appendix_scale
    {η H L cS cH : ℝ} (hη : 0 < η) (hH : 0 < H) (hL : 0 < L)
    (hcS : 0 < cS) (hcH : 0 < cH) :
    let a := (cS*η)*H
    let σh := cH/(4*L)
    let r := Real.sqrt a*(σh/(8*H)/3)
    (r^2)⁻¹ = 9216*L^2*H/(cS*cH^2*η) := by
  dsimp only
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  ring

/-- Three scalar consequences of the paper's capacity inequalities. The
first is at most logarithmic-order precision `a*k*D`; the other two
control the true cached query without assuming a per-visit score error. -/
theorem selector_precision_scales_of_capacity
    {η H D L cS cH k b : ℝ} (hη : 0 < η) (hH : 0 < H) (hD : 1 ≤ D)
    (hL : 0 < L) (hcS : 0 < cS) (hcH : 0 < cH) (hk : 2 ≤ k) (hb : 0 < b)
    (hkL : k ≤ b*L)
    (hu : η*H*D ≤ cH/L)
    (hl : 2*(cH/(4*L))/D ≤ H) :
    let σa := cS*η
    let σh := cH/(4*L)
    let a := σa*H
    let T := σh/(8*H)
    let r := Real.sqrt a*(T/3)
    a*k*D ≤ cS*cH*b ∧
    r^2 ≤ (σa*σh/1152)*D ∧
    a*r^2*L = (σa*σh)^2*L/576 := by
  dsimp only
  let σa := cS*η
  let σh := cH/(4*L)
  let a := σa*H
  let T := σh/(8*H)
  let r := Real.sqrt a*(T/3)
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hD₀ : 0 < D := by linarith only [hD]
  have hrEq : r^2 = σa*σh^2/(576*H) := by
    unfold r T a
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · calc
      a*k*D = (cS*k)*(η*H*D) := by unfold a σa; ring
      _ ≤ (cS*k)*(cH/L) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ (cS*(b*L))*(cH/L) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hkL hcS.le) (by positivity)
      _ = _ := by field_simp
  · rw [show (Real.sqrt (cS*η*H)*(cH/(4*L)/(8*H)/3))^2 = r^2 from rfl, hrEq]
    have hH' : 2*σh ≤ H*D := (div_le_iff₀ hD₀).1 hl
    apply (div_le_iff₀ (by positivity : 0 < 576*H)).2
    calc
      _ = (σa*σh/2)*(2*σh) := by ring
      _ ≤ (σa*σh/2)*(H*D) := mul_le_mul_of_nonneg_left hH' (by positivity)
      _ = _ := by ring
  · rw [show (Real.sqrt (cS*η*H)*(cH/(4*L)/(8*H)/3))^2 = r^2 from rfl, hrEq]
    change a*(σa*σh^2/(576*H))*L = (σa*σh)^2*L/576
    unfold a
    field_simp

end SqrtDiffusion.NovemberGridPadding.GaussianSelector
