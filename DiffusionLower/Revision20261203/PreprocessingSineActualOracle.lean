import DiffusionLower.Revision20261203.PreprocessingSineActualCoordinates
import DiffusionLower.Revision20261203.PreprocessingSineGateError
import DiffusionLower.Revision20261203.PreprocessingSineRandomParameters
import DiffusionLower.Revision20261203.PreprocessingLabeledFreshVisibility

/-! Literal finite-frequency score oracle from the very small terminal
variance family. A public query selects exactly its sign orthant; the
oracle reads that orthant only in its finite frequency window. -/

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace DiffusionLower.Revision20261203
noncomputable section
set_option maxHeartbeats 2200000

variable {r k : ℕ}

def sineWireGate (h t : ℝ) (j : Orthant r) (z : Euc r) : ℝ :=
  orthantMask ((1+t)*h/4) j z

def sineTimeGate (T t : ℝ) : ℝ := Dense.cutoff (3-t/T)

def sineFrequencyGate (lo hi y : ℝ) : ℝ := Dense.cutoff (y/lo)*Dense.cutoff (3-2*y/hi)

theorem sineFrequencyGate_eq_zero {lo hi y : ℝ}
    (hLo : 0<lo) (hHi : 0<hi) (h : ¬(lo≤y ∧ y≤hi)) : sineFrequencyGate lo hi y=0 := by
  unfold sineFrequencyGate
  by_cases hl : y<lo
  · rw [Dense.cutoff_of_le_one ((div_le_iff₀ hLo).2 (by linarith only [hl])),zero_mul]
  · have hh : hi<y := lt_of_not_ge (fun hh => h ⟨le_of_not_gt hl,hh⟩)
    have hz : 3-2*y/hi≤1 := by
      have H : 2≤2*y/hi := (le_div_iff₀ hHi).2 (by linarith only [hh])
      linarith only [H]
    rw [Dense.cutoff_of_le_one hz,mul_zero]

theorem sineWireGate_eq_zero_other {h t : ℝ} (hh : 0<h) (ht : 0≤t) (z : Euc r)
    {j : Orthant r} (hj : j≠trueOrthant z) : sineWireGate h t j z=0 :=
  orthantMask_eq_zero_of_other (by positivity) z hj

def sineNativeValue (w sig t x : ℝ) : ℝ :=
  sig*exp (-(t/(1+t))*w^2/2)*sin (w*x/(1+t))

def sineNativeSlope (w sig t x : ℝ) : ℝ :=
  sig*(w/(1+t))*exp (-(t/(1+t))*w^2/2)*cos (w*x/(1+t))

def sineNativeCorrection (h T lo hi t : ℝ) (z : Euc r) (x : ℝ)
    (j : Orthant r) (sg : Bool) (w : ℝ) : ℝ :=
  let a := physicalBridgeOrthantWeight h t j z
  sineTimeGate T t*sineWireGate h t j z*sineFrequencyGate lo hi (sqrt (t/(1+t))*w)*
    (a*sineNativeSlope w (orthantSign sg) t x/(2+a*sineNativeValue w (orthantSign sg) t x))

def sineNativePayloadApprox (h T lo hi M B : ℝ)
    (param : Orthant r → Bool × Fin k) (t : ℝ) (z : Euc r) (x : ℝ) : ℝ :=
  if 0<t then
    let j := trueOrthant z
    let p := param j
    sineNativeCorrection h T lo hi t z x j p.1 (M*B^(p.2:ℕ))
  else 0

theorem sineNativePayloadApprox_eq_full_sum {h T lo hi M B : ℝ}
    (hh : 0<h) (param : Orthant r → Bool × Fin k) {t : ℝ} (ht : 0<t) (z : Euc r) (x : ℝ) :
    sineNativePayloadApprox h T lo hi M B param t z x =
      ∑ j, sineNativeCorrection h T lo hi t z x j (param j).1 (M*B^((param j).2:ℕ)) := by
  classical
  rw [sineNativePayloadApprox,ite_eq_left ht,Finset.sum_eq_single (trueOrthant z)]
  · intro i _ hi
    simp [sineNativeCorrection,sineWireGate_eq_zero_other hh ht.le z hi]
  · exact fun hii => (hii (Finset.mem_univ _)).elim

theorem sineNativePayloadApprox_reads_one (h T lo hi M B : ℝ)
    (X Y : Orthant r → Bool × Fin k) (t : ℝ) (z : Euc r) (x : ℝ)
    (hEq : X (trueOrthant z)=Y (trueOrthant z)) :
    sineNativePayloadApprox h T lo hi M B X t z x=sineNativePayloadApprox h T lo hi M B Y t z x := by
  by_cases ht : 0<t
  · simp only [sineNativePayloadApprox,ite_eq_left ht,hEq]
  · simp only [sineNativePayloadApprox,ite_eq_right ht]

theorem sineNativePayloadApprox_zero_off_window {lo hi : ℝ}
    (hLo : 0<lo) (hHi : 0<hi) (h T M B : ℝ)
    (param : Orthant r → Bool × Fin k) (t : ℝ) (z : Euc r) (x : ℝ)
    (hW : ¬(lo≤sqrt (t/(1+t))*(M*B^((param (trueOrthant z)).2:ℕ)) ∧
      sqrt (t/(1+t))*(M*B^((param (trueOrthant z)).2:ℕ))≤hi)) :
    sineNativePayloadApprox h T lo hi M B param t z x=0 := by
  by_cases ht : 0<t
  · simp [sineNativePayloadApprox,ht,sineNativeCorrection,sineFrequencyGate_eq_zero hLo hHi hW]
  · simp [sineNativePayloadApprox,ht]

theorem sineNativePayloadApprox_single_book_visibility {lo hi M B : ℝ}
    (hLo : 0<lo) (hHi : 0<hi) (hM : 0<M) (hB : 1<B) (hSep : hi<B*lo)
    (h T : ℝ) (t : ℝ) (z : Euc r) (x : ℝ) (sg : Orthant r → Bool)
    (freq : (Orthant r → Fin k) → (Orthant r → Fin k)) (hId : ∀ Y, freq Y (trueOrthant z)=Y (trueOrthant z))
    (hk : 0<k) :
    (Measure.pi (fun _ : Orthant r => sineFrequencyIndexLaw k))
      {Y | sineNativePayloadApprox h T lo hi M B (fun j => (sg j,freq Y j)) t z x≠0}
      ≤(k:ℝ≥0∞)⁻¹ := by
  let _ := sineFrequencyIndexLaw_probability hk
  let s := sqrt (t/(1+t))
  let j := trueOrthant z
  let W : Set (Fin k) := {i | lo≤s*(M*B^(i:ℕ)) ∧ s*(M*B^(i:ℕ))≤hi}
  have hSub : {Y | sineNativePayloadApprox h T lo hi M B (fun j => (sg j,freq Y j)) t z x≠0}
        ⊆ {Y : Orthant r → Fin k | Y j∈W} := by
    intro Y hy
    by_contra hNot
    apply hy
    apply sineNativePayloadApprox_zero_off_window hLo hHi
    simpa only [j,W,mem_ofPred_eq,hId Y,s] using hNot
  have hMeasure := iid_books_one_coordinate (sineFrequencyIndexLaw k) j
    (MeasurableSet.of_discrete : MeasurableSet W)
  exact (measure_mono hSub).trans (hMeasure.le.trans (sine_frequency_window_probability hB hM hLo hSep))

end
end DiffusionLower.Revision20261203
