import SqrtDiffusion.Algorithm.Execution.CorrectorDriftProgram
import Mathlib.MeasureTheory.Integral.Prod

/-! # Literal v3 retarded guide

Manuscript f4882dc, appendix_algorithmic_details.tex 66–72. The time argument
is elapsed physical time. The old unlagged guide remains unchanged.
-/
noncomputable section
namespace SqrtDiffusion.Algorithm.Execution.CorrectorV3
open MeasureTheory Set
universe u v
variable {ι : Type u} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
variable {J : ℕ} (hJ : 2 ≤ J) (s h eta : ℝ)

def retardedMean (m : E) (stored : CorrectorStored J ι) (tau : ℝ) : E :=
  Real.exp (eta * tau) •
    correctorStoredDerivative hJ s h m stored (s + (1 - eta) * tau)

def retardedGuide (z m : E) (stored : CorrectorStored J ι) (tau : ℝ) : E :=
  Real.exp (-eta * tau) • z + (1 + eta) •
    ∫ v in (0 : ℝ)..tau, Real.exp (-eta * (tau - v)) •
      retardedMean hJ s h eta m stored v

@[simp] theorem retardedGuide_zero (z m : E) (stored : CorrectorStored J ι) :
    retardedGuide hJ s h eta z m stored 0 = z := by
  simp [retardedGuide]

/-- A retarded query stays inside the stored predictor interval. -/
theorem retardedTime_mem (heta : 0 ≤ eta) (heta1 : eta ≤ 1)
    {tau : ℝ} (htau : tau ∈ Icc 0 h) :
    s + (1 - eta) * tau ∈ Icc s (s + h) := by
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr heta1) htau.1]
  · nlinarith [htau.2, mul_nonneg heta htau.1]

variable {α : Type v} [MeasurableSpace α]

theorem measurable_retardedMean {m : α → E} {stored : α → CorrectorStored J ι}
    {tau : α → ℝ} (hm : Measurable m) (hp : Measurable stored) (ht : Measurable tau) :
    Measurable (fun a => retardedMean hJ s h eta (m a) (stored a) (tau a)) := by
  exact ((ht.const_mul eta).exp).smul
    (measurable_correctorStoredDerivative_joint hJ s h hm hp
      ((ht.const_mul (1 - eta)).const_add s))

theorem measurable_retardedGuide {z m : α → E} {stored : α → CorrectorStored J ι}
    {tau : α → ℝ} (hz : Measurable z) (hm : Measurable m)
    (hp : Measurable stored) (ht : Measurable tau) :
    Measurable (fun a => retardedGuide hJ s h eta (z a) (m a) (stored a) (tau a)) := by
  let F : α × ℝ → E := fun p => Real.exp (-eta * (tau p.1 - p.2)) •
    retardedMean hJ s h eta (m p.1) (stored p.1) p.2
  have hF : Measurable F :=
    ((((ht.comp measurable_fst).sub measurable_snd).const_mul (-eta)).exp).smul
      (measurable_retardedMean hJ s h eta (hm.comp measurable_fst)
        (hp.comp measurable_fst) measurable_snd)
  have hi (a b : α → ℝ) (ha : Measurable a) (hb : Measurable b) :
      Measurable (fun p => ∫ v in Ioc (a p) (b p), F (p, v)) := by
    have hs : MeasurableSet {p : α × ℝ | a p.1 < p.2 ∧ p.2 ≤ b p.1} :=
      (measurableSet_lt (ha.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hb.comp measurable_fst))
    have hx := (hF.indicator hs).stronglyMeasurable.integral_prod_right' (ν := volume)
    convert hx.measurable using 1
    ext p
    rw [← integral_indicator measurableSet_Ioc]
    rfl
  exact (((ht.const_mul (-eta)).exp).smul hz).add
    ((hi (fun _ => 0) tau measurable_const ht).sub
      (hi tau (fun _ => 0) ht measurable_const) |>.const_smul (1 + eta))

theorem retardedMean_euler_fine (m : E) (tau : ℝ) :
    retardedMean hJ s h eta m (.inl none) tau = Real.exp tau • m := by
  simp only [retardedMean, correctorStoredDerivative, Sum.elim_inl,
    fineStoredDerivative, add_zero, smul_smul, ← Real.exp_add]
  congr 2; ring

theorem retardedMean_euler_coarse (m : E) (tau : ℝ) :
    retardedMean hJ s h eta m (.inr none) tau = Real.exp tau • m := by
  simp only [retardedMean, correctorStoredDerivative, Sum.elim_inr,
    coarseStoredDerivative, add_zero, smul_smul, ← Real.exp_add]
  congr 2; ring

private theorem euler_convolution (eta tau : ℝ) (heta : 0 < eta) (m : E) :
    (1 + eta) • (∫ v in (0 : ℝ)..tau,
      Real.exp (-eta * (tau - v)) • (Real.exp v • m)) =
      (Real.exp tau - Real.exp (-eta * tau)) • m := by
  have hc : 1 + eta ≠ 0 := by positivity
  have hd (v : ℝ) : HasDerivAt
      (fun v => (Real.exp (-eta * tau + (1 + eta) * v) / (1 + eta)) • m)
      (Real.exp (-eta * (tau - v)) • (Real.exp v • m)) v := by
    have H := (((hasDerivAt_id v).const_mul (1 + eta)).const_add (-eta * tau)).exp
    have HH := (H.div_const (1 + eta)).smul_const m
    simp only [id_eq, mul_one, mul_div_cancel_right₀ _ hc] at HH
    convert HH using 1
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have hi : IntervalIntegrable (fun v => Real.exp (-eta * (tau - v)) •
      (Real.exp v • m)) volume 0 tau := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hi]
  simp only [mul_zero, add_zero, smul_sub, smul_smul]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hc]
  rw [show -eta * tau + (1 + eta) * tau = tau by ring, ← sub_smul]

/-- Both Euler tags give the exact closed form in the v3 manuscript. -/
theorem retardedGuide_euler_fine (heta : 0 < eta) (z m : E) (tau : ℝ) :
    retardedGuide hJ s h eta z m (.inl none) tau =
      Real.exp (-eta * tau) • (z - m) + Real.exp tau • m := by
  simp only [retardedGuide, retardedMean_euler_fine]
  rw [euler_convolution eta tau heta]
  simp only [sub_smul, smul_sub]
  abel

theorem retardedGuide_euler_coarse (heta : 0 < eta) (z m : E) (tau : ℝ) :
    retardedGuide hJ s h eta z m (.inr none) tau =
      Real.exp (-eta * tau) • (z - m) + Real.exp tau • m := by
  simp only [retardedGuide, retardedMean_euler_coarse]
  rw [euler_convolution eta tau heta]
  simp only [sub_smul, smul_sub]
  abel

end SqrtDiffusion.Algorithm.Execution.CorrectorV3
