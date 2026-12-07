import SqrtDiffusion.Digestion.HeatInterface
import SqrtDiffusion.Algorithm.NovemberPaperKLInitialization
import SqrtDiffusion.Algorithm.NovemberFORSSourceSchedule
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact numerical clock and Gaussian variance schedule from the
December 4 paper, Appendix L.2. No November tolerance or ambient-padding
condition enters these definitions. -/

noncomputable section
open MeasureTheory Set
open SqrtDiffusion.Digestion SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.V3Sampler
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
namespace SqrtDiffusion.Published20261204

def appendixLInitialVariance (d : ℕ) (ε : ℝ) : ℝ := 4*(d:ℝ)/ε^2

def appendixLHeatWidth (d : ℕ) (δ ε : ℝ) : ℝ :=
  Real.log (appendixLInitialVariance d ε/δ)/2

def appendixLRowCount (d : ℕ) (δ ε C ds ell : ℝ) : ℕ :=
  ⌈C*(ds+ell)*ell*Real.log (appendixLInitialVariance d ε/δ)⌉₊

def appendixLGridTime (d : ℕ) (δ ε : ℝ) (m j : ℕ) : ℝ :=
  heatClock δ - (j:ℝ)/(m:ℝ)*appendixLHeatWidth d δ ε

def appendixLTime (d : ℕ) (δ ε : ℝ) (m j : ℕ) : ℝ :=
  appendixLGridTime d δ ε m (m-j)

def appendixLClock (d : ℕ) (δ ε : ℝ) (m j : ℕ) : ℝ × ℝ :=
  (appendixLTime d δ ε m j, appendixLTime d δ ε m (j+1))

def appendixLGridVariance (d : ℕ) (δ ε : ℝ) (m j : ℕ) : ℝ :=
  Oracle.noiseVariance (appendixLGridTime d δ ε m j)

def appendixLGridRatio (d : ℕ) (δ ε : ℝ) (m : ℕ) : ℝ :=
  Real.exp (2*appendixLHeatWidth d δ ε/(m:ℝ))-1

def appendixLLocalTolerance (ε : ℝ) (m : ℕ) : ℝ := ε^2/(2*(m:ℝ))

theorem appendixLInitialVariance_pos {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    0 < appendixLInitialVariance d ε := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  unfold appendixLInitialVariance
  positivity

theorem appendixLInitialVariance_gt {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ₁ : δ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    δ < appendixLInitialVariance d ε := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have he : ε^2 ≤ 1 := by
    nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hε₁),hε₁]
  unfold appendixLInitialVariance
  apply (lt_div_iff₀ (sq_pos_of_pos hε)).2
  nlinarith only [mul_le_mul_of_nonneg_right hδ₁ (sq_nonneg ε),hd',he]

theorem appendixLHeatWidth_pos {d : ℕ} (hd : 1 ≤ d) {δ ε : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    0 < appendixLHeatWidth d δ ε := by
  unfold appendixLHeatWidth
  exact div_pos (Real.log_pos ((one_lt_div hδ).mpr
    (appendixLInitialVariance_gt hd hδ₁ hε hε₁))) (by norm_num)

theorem appendixLHeatWidth_eq_clock_diff {d : ℕ} (hd : 0 < d) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    appendixLHeatWidth d δ ε = heatClock δ - heatClock (appendixLInitialVariance d ε) := by
  unfold appendixLHeatWidth heatClock
  rw [Real.log_div (appendixLInitialVariance_pos hd hε).ne' hδ.ne']
  ring

theorem appendixLGridTime_zero (d : ℕ) (δ ε : ℝ) (m : ℕ) :
    appendixLGridTime d δ ε m 0 = heatClock δ := by
  simp [appendixLGridTime]

theorem appendixLGridTime_last {d : ℕ} (hd : 0 < d) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    appendixLGridTime d δ ε m m = heatClock (appendixLInitialVariance d ε) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold appendixLGridTime
  rw [div_self hm',one_mul,appendixLHeatWidth_eq_clock_diff hd hδ hε]
  ring

theorem appendixLTime_zero {d : ℕ} (hd : 0 < d) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    appendixLTime d δ ε m 0 = heatClock (appendixLInitialVariance d ε) := by
  simpa only [appendixLTime,Nat.sub_zero] using appendixLGridTime_last hd hδ hε hm

theorem appendixLTime_last (d : ℕ) (δ ε : ℝ) (m : ℕ) :
    appendixLTime d δ ε m m = heatClock δ := by
  simpa only [appendixLTime,Nat.sub_self] using appendixLGridTime_zero d δ ε m

theorem appendixLTime_mem {d : ℕ} (hd : 0 < d) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (hT : 0 ≤ appendixLHeatWidth d δ ε)
    {m : ℕ} (hm : 0 < m) (j : ℕ) :
    appendixLTime d δ ε m j ∈ Set.Icc (heatClock (appendixLInitialVariance d ε)) (heatClock δ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₀ : 0 ≤ ((m-j:ℕ):ℝ)/(m:ℝ) := by positivity
  have h₁ : ((m-j:ℕ):ℝ)/(m:ℝ) ≤ 1 :=
    (div_le_one hm').mpr (by exact_mod_cast (Nat.sub_le m j))
  have he := appendixLHeatWidth_eq_clock_diff hd hδ hε
  unfold appendixLTime appendixLGridTime
  constructor
  · have hh := mul_le_mul_of_nonneg_right h₁ hT
    linarith only [hh,he]
  · exact sub_le_self _ (mul_nonneg h₀ hT)

theorem appendixLTime_lt_succ {d m j : ℕ} {δ ε : ℝ}
    (hT : 0 < appendixLHeatWidth d δ ε) (hj : j < m) :
    appendixLTime d δ ε m j < appendixLTime d δ ε m (j+1) := by
  have hm0 : 0 < m := by omega
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm0
  have hsub : m-(j+1) < m-j := by omega
  have hsub' : ((m-(j+1):ℕ):ℝ) < ((m-j:ℕ):ℝ) := by exact_mod_cast hsub
  have hdiv := div_lt_div_of_pos_right hsub' hm'
  unfold appendixLTime appendixLGridTime
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right hdiv hT) _

theorem appendixLTime_le_succ {d m j : ℕ} {δ ε : ℝ}
    (hT : 0 ≤ appendixLHeatWidth d δ ε) :
    appendixLTime d δ ε m j ≤ appendixLTime d δ ε m (j+1) := by
  have hsub : m-(j+1) ≤ m-j := Nat.sub_le_sub_left (Nat.le_succ j) m
  have hsub' : ((m-(j+1):ℕ):ℝ) ≤ ((m-j:ℕ):ℝ) := by exact_mod_cast hsub
  have hm' : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  unfold appendixLTime appendixLGridTime
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsub' hm') hT) _

theorem appendixLTime_noiseVariance_ge {d m j : ℕ} {δ ε : ℝ}
    (hδ : 0 < δ) (hT : 0 ≤ appendixLHeatWidth d δ ε) :
    δ ≤ Oracle.noiseVariance (appendixLTime d δ ε m j) := by
  have hu : appendixLTime d δ ε m j ≤ heatClock δ := by
    unfold appendixLTime appendixLGridTime
    exact sub_le_self _ (mul_nonneg (by positivity) hT)
  calc
    δ = Oracle.noiseVariance (heatClock δ) := (noiseVariance_heatClock hδ).symm
    _ ≤ Oracle.noiseVariance (appendixLTime d δ ε m j) := by
      unfold Oracle.noiseVariance
      exact Real.exp_le_exp.mpr (by linarith only [hu])

theorem appendixLGridVariance_formula {d : ℕ} (hd : 0 < d) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) (m j : ℕ) :
    appendixLGridVariance d δ ε m j =
      δ*(appendixLInitialVariance d ε/δ)^((j:ℝ)/(m:ℝ)) := by
  rw [Real.rpow_def_of_pos (div_pos (appendixLInitialVariance_pos hd hε) hδ)]
  change Real.exp (-2*(-Real.log δ/2 - (j:ℝ)/(m:ℝ)*
    (Real.log (appendixLInitialVariance d ε/δ)/2))) =
    δ*Real.exp (Real.log (appendixLInitialVariance d ε/δ)*((j:ℝ)/(m:ℝ)))
  rw [show -2*(-Real.log δ/2 - (j:ℝ)/(m:ℝ)*(Real.log (appendixLInitialVariance d ε/δ)/2)) =
    Real.log δ + Real.log (appendixLInitialVariance d ε/δ)*((j:ℝ)/(m:ℝ)) by ring,
    Real.exp_add,Real.exp_log hδ]

theorem appendixLGridVariance_succ (d : ℕ) (δ ε : ℝ) (m j : ℕ) :
    appendixLGridVariance d δ ε m (j+1) =
      appendixLGridVariance d δ ε m j * (1+appendixLGridRatio d δ ε m) := by
  unfold appendixLGridVariance Oracle.noiseVariance appendixLGridTime appendixLGridRatio
  rw [show 1+(Real.exp (2*appendixLHeatWidth d δ ε/(m:ℝ))-1) =
    Real.exp (2*appendixLHeatWidth d δ ε/(m:ℝ)) by ring, ←Real.exp_add,Nat.cast_add,Nat.cast_one]
  congr 1
  ring

theorem appendixLGridIncrement (d : ℕ) (δ ε : ℝ) (m j : ℕ) :
    appendixLGridVariance d δ ε m (j+1) - appendixLGridVariance d δ ε m j =
      appendixLGridVariance d δ ε m j * appendixLGridRatio d δ ε m := by
  rw [appendixLGridVariance_succ]
  ring

theorem appendixLGridVariance_pos (d : ℕ) (δ ε : ℝ) (m j : ℕ) :
    0 < appendixLGridVariance d δ ε m j := Real.exp_pos _

theorem appendixLRowCount_lower (d : ℕ) (δ ε C ds ell : ℝ) :
    4*appendixLHeatWidth d δ ε*(C*(ds+ell)*ell/2) ≤
      (appendixLRowCount d δ ε C ds ell:ℝ) := by
  unfold appendixLHeatWidth appendixLRowCount
  calc
    _ = C*(ds+ell)*ell*Real.log (appendixLInitialVariance d ε/δ) := by ring
    _ ≤ _ := Nat.le_ceil _

theorem appendixLGridRatio_budget {d m : ℕ} {δ ε G : ℝ}
    (hT : 0 < appendixLHeatWidth d δ ε) (hm : 0 < m) (hG : 1 ≤ G)
    (hle : 4*appendixLHeatWidth d δ ε*G ≤ (m:ℝ)) :
    0 < appendixLGridRatio d δ ε m ∧
      G*appendixLGridRatio d δ ε m ≤ 1 ∧
      (m:ℝ)*appendixLGridRatio d δ ε m ≤ 4*appendixLHeatWidth d δ ε := by
  let T := appendixLHeatWidth d δ ε
  let z := 2*T/(m:ℝ)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hz : 0 < z := by dsimp only [z]; positivity
  have hzle : z ≤ 1/2 := (div_le_iff₀ hm').2
    (by nlinarith only [hle,mul_nonneg hT.le (sub_nonneg.mpr hG)])
  have he := Real.exp_bound_div_one_sub_of_interval hz.le (hzle.trans_lt (by norm_num))
  have hden : 0 < 1-z := by linarith
  have hrat : 1/(1-z) ≤ 1+2*z := (div_le_iff₀ hden).2
    (by nlinarith only [mul_nonneg hz.le (sub_nonneg.mpr hzle)])
  have hr : appendixLGridRatio d δ ε m ≤ 2*z := by
    change Real.exp z-1 ≤ 2*z
    linarith only [he,hrat]
  have hGN : G*(2*z) ≤ 1 := by
    have hrew : G*(2*z) = (4*T*G)/(m:ℝ) := by dsimp [z]; ring
    rw [hrew]
    exact (div_le_one hm').2 hle
  have heq : (m:ℝ)*(2*z) = 4*T := by
    dsimp only [z]
    field_simp
    ring
  exact ⟨sub_pos.mpr (Real.one_lt_exp_iff.mpr hz),
    (mul_le_mul_of_nonneg_left hr (zero_le_one.trans hG)).trans hGN,
    (mul_le_mul_of_nonneg_left hr hm'.le).trans_eq heq⟩

theorem appendixLLocalTolerance_mul {ε : ℝ} {m : ℕ} (hm : 0 < m) :
    (m:ℝ)*appendixLLocalTolerance ε m = ε^2/2 := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold appendixLLocalTolerance
  field_simp

/-- Match the paper's real clock length and the two scalar quantities
used in calibrating the local tolerance. -/
theorem appendixLHeatLog_bounds {d : ℕ} (hd : 1 ≤ d) {η δ ε ell : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hlog : Real.log (2*(d:ℝ)/(η*δ*ε)) ≤ ell) :
    appendixLHeatWidth d δ ε ≤ ell ∧ (d:ℝ) ≤ Real.exp ell ∧
      Real.exp (-2*ell) ≤ ε^2 := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := zero_lt_one.trans_le hd'
  let B := 2*(d:ℝ)/(η*δ*ε)
  have hB : 0 < B := by dsimp [B]; positivity
  have hv : 0 < appendixLInitialVariance d ε/δ :=
    div_pos (appendixLInitialVariance_pos (zero_lt_one.trans_le hd) hε) hδ
  have hηδ : η*δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hη₁ hδ.le).trans (by simpa using hδ₁)
  have hηδε : η*δ*ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right hηδ hε.le).trans (by simpa using hε₁)
  have hη₂ : η^2 ≤ 1 := by
    nlinarith only [mul_nonneg hη.le (sub_nonneg.mpr hη₁),hη₁]
  have hη₂δ : η^2*δ ≤ (d:ℝ) :=
    (mul_le_mul_of_nonneg_right hη₂ hδ.le).trans (by simpa using hδ₁.trans hd')
  have harg : appendixLInitialVariance d ε/δ ≤ B^2 := by
    unfold appendixLInitialVariance B
    rw [div_div,div_pow]
    apply (div_le_div_iff₀ (by positivity : 0 < ε^2*δ)
      (by positivity : 0 < (η*δ*ε)^2)).2
    nlinarith only [mul_le_mul_of_nonneg_left hη₂δ
      (by positivity : 0 ≤ 4*(d:ℝ)*δ*ε^2)]
  have hT : appendixLHeatWidth d δ ε ≤ Real.log B := by
    unfold appendixLHeatWidth
    have h := Real.log_le_log hv harg
    rw [Real.log_pow] at h
    nlinarith only [h]
  have hBexp : B ≤ Real.exp ell := by
    change Real.log B ≤ ell at hlog
    exact (Real.exp_log hB).ge.trans (Real.exp_le_exp.mpr hlog)
  have hdB : (d:ℝ) ≤ B := by
    unfold B
    apply (le_div_iff₀ (by positivity : 0 < η*δ*ε)).2
    nlinarith only [mul_le_mul_of_nonneg_left hηδε hd₀.le]
  have hiB : 1/ε ≤ B := by
    unfold B
    apply (div_le_div_iff₀ hε (by positivity : 0 < η*δ*ε)).2
    calc
      1*(η*δ*ε) ≤ ε := by simpa using mul_le_mul_of_nonneg_right hηδ hε.le
      _ ≤ (2*(d:ℝ))*ε := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (show (1:ℝ) ≤ 2*(d:ℝ) by linarith only [hd']) hε.le
  have hex : Real.exp (-ell) ≤ ε := by
    rw [Real.exp_neg, ←one_div]
    have h := one_div_le_one_div_of_le (one_div_pos.mpr hε) (hiB.trans hBexp)
    simpa only [one_div_div, div_one] using h
  refine ⟨hT.trans hlog,hdB.trans hBexp,?_⟩
  have he := pow_le_pow_left₀ (Real.exp_pos _).le hex 2
  have heq : Real.exp (-2*ell) = (Real.exp (-ell))^2 := by
    rw [pow_two, ←Real.exp_add]
    congr 1
    ring
  exact heq ▸ he

theorem appendixLRowCount_le {d : ℕ} {δ ε C ds ell : ℝ} (hC : 0 ≤ C)
    (hds : 1 ≤ ds) (he : 1 ≤ ell) (hT0 : 0 ≤ appendixLHeatWidth d δ ε)
    (hT : appendixLHeatWidth d δ ε ≤ ell) :
    (appendixLRowCount d δ ε C ds ell:ℝ) ≤ (2*C+1)*(ds*ell^2+ell^3) := by
  have hds0 := zero_le_one.trans hds
  have he0 := zero_le_one.trans he
  have hS : 1 ≤ ds*ell^2+ell^3 :=
    (one_le_pow₀ (n:=3) he).trans (le_add_of_nonneg_left (mul_nonneg hds0 (sq_nonneg _)))
  have hlog0 : 0 ≤ Real.log (appendixLInitialVariance d ε/δ) := by
    unfold appendixLHeatWidth at hT0
    linarith only [hT0]
  have hm0 : 0 ≤ C*(ds+ell)*ell*Real.log (appendixLInitialVariance d ε/δ) := by
    positivity
  have hm := Nat.ceil_lt_add_one hm0
  have hm' : (appendixLRowCount d δ ε C ds ell:ℝ) ≤
      C*(ds+ell)*ell*Real.log (appendixLInitialVariance d ε/δ)+1 := hm.le
  unfold appendixLHeatWidth at hT
  nlinarith only [hm', hS,
    mul_le_mul_of_nonneg_left (show Real.log (appendixLInitialVariance d ε/δ) ≤ 2*ell by linarith only [hT])
      (show 0 ≤ C*(ds+ell)*ell by positivity)]

theorem appendixLClockVariances {d m j : ℕ} {δ ε : ℝ} (hj : j < m) :
    Oracle.noiseVariance (appendixLClock d δ ε m j).1 =
      Oracle.noiseVariance (appendixLClock d δ ε m j).2 * (1+appendixLGridRatio d δ ε m) := by
  have hij : m-j = m-(j+1)+1 := by omega
  change appendixLGridVariance d δ ε m (m-j) =
    appendixLGridVariance d δ ε m (m-(j+1))*(1+appendixLGridRatio d δ ε m)
  rw [hij]
  exact appendixLGridVariance_succ d δ ε m (m-(j+1))

theorem appendixLClock_mesh {d m j : ℕ} {δ ε A ds S G : ℝ}
    (hj : j < m) (hG : A*(ds*S+S^2) ≤ G)
    (hr : 0 ≤ appendixLGridRatio d δ ε m) (hGr : G*appendixLGridRatio d δ ε m ≤ 1) :
    let t := appendixLClock d δ ε m j
    A*(ds*S+S^2)*(Oracle.noiseVariance t.1-Oracle.noiseVariance t.2) ≤ Oracle.noiseVariance t.2 := by
  intro t
  let v := Oracle.noiseVariance t.2
  let h := appendixLGridRatio d δ ε m
  have hv : 0 ≤ v := (Real.exp_pos _).le
  have hvw : Oracle.noiseVariance t.1 - Oracle.noiseVariance t.2 = v*h := by
    change Oracle.noiseVariance (appendixLClock d δ ε m j).1 -
      Oracle.noiseVariance (appendixLClock d δ ε m j).2 = _
    rw [appendixLClockVariances hj]
    change v*(1+h)-v = v*h
    ring
  rw [hvw]
  have hh := (mul_le_mul_of_nonneg_right hG hr).trans hGr
  calc
    A*(ds*S+S^2)*(v*h) = v*(A*(ds*S+S^2)*h) := by ring
    _ ≤ v := mul_le_of_le_one_right hv hh

theorem appendixLClockScore_charge {d m : ℕ} {δ ε sc : ℝ} (loss : ℝ → ℝ)
    (hr : 0 ≤ appendixLGridRatio d δ ε m)
    (hsum : (m:ℝ)*appendixLGridRatio d δ ε m ≤ 4*appendixLHeatWidth d δ ε)
    (hmse : ∀ j ≤ m, Oracle.noiseVariance (appendixLTime d δ ε m j) *
      loss (appendixLTime d δ ε m j) ≤ sc^2) :
    (∑ j ∈ Finset.range m,
      let t := appendixLClock d δ ε m j
      let V := Oracle.noiseVariance t.1
      let v := Oracle.noiseVariance t.2
      (V-v)*loss t.2+(V-v)*(V/v)*loss t.1) ≤
        8*appendixLHeatWidth d δ ε*sc^2 := by
  let h := appendixLGridRatio d δ ε m
  have hstep (j : ℕ) (hj : j ∈ Finset.range m) :
      (let t := appendixLClock d δ ε m j
       let V := Oracle.noiseVariance t.1
       let v := Oracle.noiseVariance t.2
       (V-v)*loss t.2+(V-v)*(V/v)*loss t.1) ≤ 2*h*sc^2 := by
    dsimp only
    let t := appendixLClock d δ ε m j
    let V := Oracle.noiseVariance t.1
    let v := Oracle.noiseVariance t.2
    have hjl := Finset.mem_range.mp hj
    have hH : V*loss t.1 ≤ sc^2 := hmse j hjl.le
    have hC : v*loss t.2 ≤ sc^2 := hmse (j+1) (Nat.succ_le_of_lt hjl)
    have hv : 0 < v := Real.exp_pos _
    have hinc : V-v = v*h := by
      change Oracle.noiseVariance (appendixLClock d δ ε m j).1 -
        Oracle.noiseVariance (appendixLClock d δ ε m j).2 = _
      rw [appendixLClockVariances hjl]
      change v*(1+h)-v = v*h
      ring
    change (V-v)*loss t.2+(V-v)*(V/v)*loss t.1 ≤ _
    have heq : (V-v)*loss t.2+(V-v)*(V/v)*loss t.1 =
        h*(v*loss t.2+V*loss t.1) := by
      rw [hinc]
      field_simp [hv.ne']
    rw [heq]
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hC hH) hr]
  calc
    _ ≤ ∑ _j ∈ Finset.range m, 2*h*sc^2 := Finset.sum_le_sum hstep
    _ = 2*((m:ℝ)*h)*sc^2 := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsum (sq_nonneg sc)]

/-- Exact forward initial KL charge at the variance printed in L.2. -/
theorem appendixLInitialGaussian_KL {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π]
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π) ≤ ENNReal.ofReal (d:ℝ)) :
    let R := appendixLInitialVariance d ε
    InformationTheory.klDiv (gaussianVarianceTarget π R)
      (gaussianVarianceTarget (Measure.dirac 0) R) ≤ ENNReal.ofReal (ε^2/8) := by
  intro R
  let a := heatClock R
  have hR : 0 < R := appendixLInitialVariance_pos hd hε
  have ha : Oracle.noiseVariance a = R := noiseVariance_heatClock hR
  have hdR : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : (d:ℝ)/(2*R) = ε^2/8 := by
    dsimp [R,appendixLInitialVariance]
    field_simp [hdR,hε.ne']
    ring
  have H := klDiv_physicalOutput_vs_zeroHeat_le π a (Nat.cast_nonneg d) hm
  simpa only [physicalOutputLaw_eq_gaussianVarianceTarget,ha,heq] using H

/-- The local reserve needed by the generic numerical heat-row estimates.
The actual mesh has exactly the printed ceiling with absolute constant
`2 * forsMeshCoeff A`. Its local numerical accuracy can be bounded by
the stated tolerance, while the algorithm itself uses constant clipping. -/
theorem appendixLPublishedMesh_calibration {d : ℕ} (hd : 1 ≤ d)
    {η δ ε ds ell A : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hds : 1 ≤ ds) (hdsd : ds ≤ d) (he : 1 ≤ ell) (hA : 0 ≤ A)
    (hlog : Real.log (2*(d:ℝ)/(η*δ*ε)) ≤ ell) :
    let C := PaperPhysicalInput.forsMeshCoeff A
    let m := appendixLRowCount d δ ε (2*C) ds ell
    let S := PaperPhysicalInput.forsLogCoeff A * ell
    0 < m ∧ 1 ≤ S ∧ Real.exp (-S) ≤ appendixLLocalTolerance ε m ∧
      (m:ℝ) ≤ (4*C+1)*(ds*ell^2+ell^3) ∧
      0 < appendixLGridRatio d δ ε m ∧
      (m:ℝ)*appendixLGridRatio d δ ε m ≤ 4*appendixLHeatWidth d δ ε ∧
      ∀ j < m, let t := appendixLClock d δ ε m j
        A*(ds*S+S^2)*(Oracle.noiseVariance t.1-Oracle.noiseVariance t.2) ≤
          Oracle.noiseVariance t.2 := by
  intro C m S
  let T := appendixLHeatWidth d δ ε
  let v := PaperPhysicalInput.forsLogCoeff A
  let G := C*(ds+ell)*ell
  obtain ⟨hv0,hC,hExpo⟩ := PaperPhysicalInput.fors_coeffs hA
  have hv : 1 ≤ v := by dsimp only [v]; linarith only [hv0]
  have hC0 := zero_le_one.trans hC
  have hds0 := zero_le_one.trans hds
  have he0 := zero_le_one.trans he
  have hT : 0 < T := appendixLHeatWidth_pos hd hδ hδ₁ hε hε₁
  obtain ⟨hTe,hdE,hεE⟩ := appendixLHeatLog_bounds hd hη hη₁ hδ hδ₁ hε hε₁ hlog
  have hS : 1 ≤ S := one_le_mul_of_one_le_of_one_le hv he
  have hG : 1 ≤ G := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by linarith only [hds,he])) he
  have hmge : 4*T*G ≤ (m:ℝ) := by
    have h := appendixLRowCount_lower d δ ε (2*C) ds ell
    have heq : (2*C)*(ds+ell)*ell/2 = G := by dsimp only [G]; ring
    rw [heq] at h
    exact h
  have hmR : 0 < (m:ℝ) :=
    (mul_pos (mul_pos (by norm_num) hT) (zero_lt_one.trans_le hG)).trans_le hmge
  have hm : 0 < m := by exact_mod_cast hmR
  have hmr := appendixLRowCount_le (C:=2*C) (ds:=ds) (δ:=δ) (ε:=ε) (d:=d)
    (by positivity) hds he hT.le hTe
  have hmb : (m:ℝ) ≤ (4*C+1)*(ds*ell^2+ell^3) := by
    have heq : 2*(2*C)+1 = 4*C+1 := by ring
    simpa only [m,heq] using hmr
  obtain ⟨hr,hGr,hrr⟩ := appendixLGridRatio_budget hT hm hG hmge
  have hE := Real.exp_pos ell
  have hlE : ell ≤ Real.exp ell := by linarith only [Real.add_one_le_exp ell]
  have hshape : ds*ell^2+ell^3 ≤ 2*(Real.exp ell)^3 := by
    have hBd := mul_le_mul (hdsd.trans hdE) (pow_le_pow_left₀ he0 hlE 2)
      (sq_nonneg _) hE.le
    have hBle := pow_le_pow_left₀ he0 hlE 3
    nlinarith only [hBd,hBle]
  have hcount : 2*(m:ℝ) ≤ 4*(4*C+1)*(Real.exp ell)^3 := by
    have hh := mul_le_mul_of_nonneg_left hshape (show 0 ≤ 4*C+1 by positivity)
    nlinarith only [hmb,hh]
  have hv5 : 0 ≤ v-5 := by dsimp only [v]; linarith only [hv0]
  have hx : 4*(4*C+1) ≤ Real.exp ((v-5)*ell) :=
    hExpo.trans (Real.exp_le_exp.mpr
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left he hv5))
  have hb : Real.exp (-S) ≤ appendixLLocalTolerance ε m := by
    unfold appendixLLocalTolerance
    apply (le_div_iff₀ (by positivity : 0 < 2*(m:ℝ))).2
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right hcount (Real.exp_pos _).le).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (pow_nonneg hE.le _)) (Real.exp_pos _).le).trans ?_
    have he3 : (Real.exp ell)^3 = Real.exp (3*ell) := by
      simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul ell 3).symm
    rw [he3,←Real.exp_add,←Real.exp_add]
    have heq : (v-5)*ell+3*ell+ -S = -2*ell := by
      change (v-5)*ell+3*ell+ -(v*ell) = -2*ell
      ring
    rw [heq]
    exact hεE
  have hAv : A*v ≤ C := by
    have h0 := mul_le_mul_of_nonneg_left hv (mul_nonneg hA (zero_le_one.trans hv))
    change A*v ≤ (1+A)*v^2
    nlinarith only [h0,sq_nonneg v]
  have hAv2 : A*v^2 ≤ C := by
    change A*v^2 ≤ (1+A)*v^2
    nlinarith only [sq_nonneg v]
  have hAG : A*(ds*S+S^2) ≤ G := by
    change A*(ds*(v*ell)+(v*ell)^2) ≤ C*(ds+ell)*ell
    nlinarith only [mul_le_mul_of_nonneg_right hAv (mul_nonneg hds0 he0),
      mul_le_mul_of_nonneg_right hAv2 (sq_nonneg ell)]
  exact ⟨hm,hS,hb,hmb,hr,hrr,fun j hj => appendixLClock_mesh hj hAG hr.le hGr⟩

end SqrtDiffusion.Published20261204
