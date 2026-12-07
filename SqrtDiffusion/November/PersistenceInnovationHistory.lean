import SqrtDiffusion.November.PersistencePhysicalClip

open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
universe u
def WindowHistory (E : Type u) : ℕ → Type u
  | 0 => PUnit
  | n+1 => WindowHistory E n × E

instance windowHistoryMeasurable (E : Type u) [MeasurableSpace E] :
    (n : ℕ) → MeasurableSpace (WindowHistory E n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n+1 => @Prod.instMeasurableSpace _ _ (windowHistoryMeasurable E n) _

variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

def windowHistoryReference (κ : Type*) [Fintype κ] : (n : ℕ) → Measure (WindowHistory (EuclideanSpace ℝ κ) n)
  | 0 => Measure.dirac PUnit.unit
  | n+1 => (windowHistoryReference κ n).prod (stdGaussian (EuclideanSpace ℝ κ))

instance windowHistoryReference_prob (n : ℕ) : IsProbabilityMeasure (windowHistoryReference ι n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih => change IsProbabilityMeasure ((windowHistoryReference ι n).prod (stdGaussian E));infer_instance

def windowHistoryShifted (v : (n : ℕ) → WindowHistory E n → E) : (n : ℕ) → Measure (WindowHistory E n)
  | 0 => Measure.dirac PUnit.unit
  | n+1 => windowShiftStep (windowHistoryShifted v n) (v n)

theorem windowHistoryShifted_prob (v : (n : ℕ) → WindowHistory E n → E) (mv : ∀ n,Measurable (v n)) (n : ℕ) :
    IsProbabilityMeasure (windowHistoryShifted v n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    apply (Measure.isProbabilityMeasure_map_iff (μ:=(windowHistoryShifted v n).prod (stdGaussian E))
      (f:=fun a => (a.1,a.2+v n a.1)) ((measurable_fst.prodMk (measurable_snd.add ((mv n).comp measurable_fst))).aemeasurable)).mpr
    infer_instance

theorem windowHistory_bound (v : (n : ℕ) → WindowHistory E n → E) (mv : ∀ n,Measurable (v n))
    (cost : ℕ → ℝ) (cap : ∀ j x, ‖v j x‖^2≤cost j) (n : ℕ) :
    WindowInnovationBound (windowHistoryReference ι n) (windowHistoryShifted v n) (∑ j∈Finset.range n,cost j) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact window_innovation_initial (Measure.dirac (PUnit.unit : WindowHistory E 0))
  | succ n ih =>
    have := windowHistoryShifted_prob v mv n
    rw [Finset.sum_range_succ]
    exact window_innovation_step (windowHistoryReference ι n) (windowHistoryShifted v n) ih (v n) (mv n) (cap n)

/-- Unnormalized integrating-factor noise, summed from the actual variances
of the Gaussian cells. -/
def windowHistoryNoise (a : ℕ → ℝ) : (n : ℕ) → WindowHistory E n → E
  | 0,_ => 0
  | n+1,w => windowHistoryNoise a n w.1 + sqrt (a (n+1)-a n) • w.2

theorem measurable_windowHistoryNoise (a : ℕ → ℝ) (n : ℕ) :
    Measurable (windowHistoryNoise (ι:=ι) a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).add (measurable_snd.const_smul (sqrt (a (n+1)-a n)))

theorem window_gaussian_add {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → E) (mX : Measurable X) {a b : ℝ} (ha : 0≤a) (hb : 0≤b)
    (law : μ.map X=(stdGaussian E).map (fun g => sqrt a • g)) :
    (μ.prod (stdGaussian E)).map (fun w => X w.1+sqrt b • w.2) =
      (stdGaussian E).map (fun g => sqrt (a+b) • g) := by
  let Y := fun g : E => sqrt b • g
  have mY : Measurable Y := by dsimp [Y];fun_prop
  have eq : (μ.prod (stdGaussian E)).map (fun w => X w.1+Y w.2)=
      (μ.map X) ∗ ((stdGaussian E).map Y) := by
    rw [Measure.conv,Measure.map_prod_map _ _ mX mY,Measure.map_map (by fun_prop) (mX.prodMap mY)]
    rfl
  rw [eq,law]
  apply Measure.ext_of_charFun
  ext u
  rw [charFun_conv,charFun_map_smul,charFun_map_smul,charFun_map_smul]
  simp only [charFun_stdGaussian,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _),←Complex.exp_add]
  congr 1
  push_cast
  have h₁ : (sqrt a : ℂ)^2=(a:ℂ) := by exact_mod_cast sq_sqrt ha
  have h₂ : (sqrt b : ℂ)^2=(b:ℂ) := by exact_mod_cast sq_sqrt hb
  have h₃ : (sqrt (a+b) : ℂ)^2=(a:ℂ)+b := by exact_mod_cast sq_sqrt (add_nonneg ha hb)
  linear_combination -(‖u‖:ℂ)^2/2*h₁-(‖u‖:ℂ)^2/2*h₂+(‖u‖:ℂ)^2/2*h₃

theorem windowHistoryNoise_law (a : ℕ → ℝ) (start : a 0=0) (inc : Monotone a) (n : ℕ) :
    (windowHistoryReference ι n).map (windowHistoryNoise (ι:=ι) a n) =
      (stdGaussian E).map (fun g => sqrt (a n) • g) := by
  induction n with
  | zero =>
    rw [start,sqrt_zero]
    simp only [zero_smul,windowHistoryNoise,Measure.map_const,measure_univ,one_smul]
  | succ n ih =>
    have h := window_gaussian_add (windowHistoryReference ι n) (windowHistoryNoise a n)
      (measurable_windowHistoryNoise a n) (a:=a n) (b:=a (n+1)-a n)
      (start ▸ inc (Nat.zero_le n)) (sub_nonneg.mpr (inc (Nat.le_succ n))) ih
    rw [add_sub_cancel] at h
    exact h

end SqrtDiffusion.November
