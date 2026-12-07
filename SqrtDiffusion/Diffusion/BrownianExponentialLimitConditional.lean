import SqrtDiffusion.Diffusion.BrownianExponentialUniformIntegrable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Positivity and initial conditional mass of a finite-exponential limit

Convergence in measure is an explicit premise. The experiment, label law and
original raw-history filtration are unchanged; no Itô limit is constructed.
-/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter
open scoped ENNReal Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "Ω" => H × VectorPath a b ι

/-- Any in-measure limit of the literal finite exponentials is nonnegative a.e.
The conclusion is nonnegativity, not strict positivity of an unidentified limit. -/
theorem brownianPredictableExponential_limit_nonneg
    (hab : a ≤ b) (μ : Measure H)
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
    (theta : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (lambda : ℝ) (k : (n : ℕ) → Fin (N n + 1)) (Z : Ω → ℝ)
    (hZ : TendstoInMeasure (μ.prod (vectorPathLaw hab ι))
      (fun n => brownianPredictableExponential (times n) (theta n) lambda (k n)) atTop Z) :
    ∀ᵐ ω ∂μ.prod (vectorPathLaw hab ι), 0 ≤ Z ω := by
  obtain ⟨ns, _, hns⟩ := hZ.exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  exact ge_of_tendsto' hω (fun n =>
    (brownianPredictableExponential_pos (times (ns n)) (theta (ns n)) lambda (k (ns n)) ω).le)

/-- Initial conditional normalization passes to a separately supplied in-measure
limit through genuine L1 convergence. The conditioning sigma-algebra is the
original raw history at the literal initial time, including every initial label. -/
theorem condExp_brownianPredictableExponential_limit_initial
    (hab : a ≤ b) (μ : Measure H) [IsProbabilityMeasure μ]
    (N : ℕ → ℕ) (times : (n : ℕ) → Fin (N n + 1) → Icc a b)
    (htimes : ∀ n, Monotone (times n))
    (theta : (n : ℕ) → Fin (N n) → Ω → EuclideanSpace ℝ ι)
    (htheta : ∀ n j, Measurable[brownianHistoryFiltration hab (times n j.castSucc)] (theta n j))
    (lambda K : ℝ) (hK : 0 ≤ K) (hbound : ∀ n j ω, ‖theta n j ω‖ ≤ K)
    (hfirst : ∀ n, (times n 0).val = a) (k : (n : ℕ) → Fin (N n + 1))
    (Z : Ω → ℝ)
    (hZ : TendstoInMeasure (μ.prod (vectorPathLaw hab ι))
      (fun n => brownianPredictableExponential (times n) (theta n) lambda (k n)) atTop Z) :
    (μ.prod (vectorPathLaw hab ι))[Z |
      brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩] =ᵐ[μ.prod (vectorPathLaw hab ι)]
      fun _ => (1 : ℝ) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let m : MeasurableSpace Ω := brownianHistoryFiltration hab ⟨a, le_rfl, hab⟩
  let f : ℕ → Ω → ℝ := fun n =>
    brownianPredictableExponential (times n) (theta n) lambda (k n)
  have hlim := brownianPredictableExponential_limit_mass hab μ N times htimes theta htheta
    lambda K hK hbound hfirst k Z hZ
  have hf (n : ℕ) : Integrable (f n) P :=
    (brownianPredictableExponential_mass hab μ (times n) (htimes n)
      (theta n) (htheta n) lambda (k n)).1
  have hc (n : ℕ) : P[f n | m] =ᵐ[P] fun _ => (1 : ℝ) := by
    have ht : times n 0 = (⟨a, le_rfl, hab⟩ : Icc a b) := Subtype.ext (hfirst n)
    have h := condExp_brownianPredictableExponential_initial hab μ (times n) (htimes n)
      (theta n) (htheta n) lambda (k n)
    rw [ht] at h
    exact h
  have hboundL1 (n : ℕ) : eLpNorm ((fun _ : Ω => (1 : ℝ)) - P[Z | m]) 1 P ≤
      eLpNorm (f n - Z) 1 P := by
    have he := (condExp_sub (hf n) hlim.1 m).trans ((hc n).sub (EventuallyEq.refl _ _))
    rw [← eLpNorm_congr_ae he]
    exact eLpNorm_condExp_le_eLpNorm _ le_rfl
  have hzero : eLpNorm ((fun _ : Ω => (1 : ℝ)) - P[Z | m]) 1 P = 0 := by
    apply le_antisymm _ bot_le
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim.2.1 hboundL1
  have hae := (eLpNorm_eq_zero_iff (by norm_num : (1 : ℝ≥0∞) ≠ 0)).mp hzero
  filter_upwards [hae] with ω hω
  change 1 - P[Z | m] ω = 0 at hω
  change P[Z | m] ω = 1
  linarith

end SqrtDiffusion.Diffusion
