import SqrtDiffusion.November.CorrectedDriverPartition
import SqrtDiffusion.Diffusion.DyadicMesh

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

private theorem ae_zero_of_summable_sq {W : Type*} [MeasurableSpace W] (P : Measure W)
    (Z : ℕ → W → ℝ) (hI : ∀ n, Integrable (fun w => (Z n w)^2) P)
    (hs : Summable (fun n => ∫ w,(Z n w)^2 ∂P)) :
    ∀ᵐ w ∂P,Tendsto (fun n => Z n w) atTop (𝓝 0) := by
  let f := fun n w => ENNReal.ofReal ((Z n w)^2)
  have mf n : AEMeasurable (f n) P := (hI n).aemeasurable.ennreal_ofReal
  have fin : (∫⁻ w, ∑' n,f n w ∂P)≠∞ := by
    rw [lintegral_tsum mf]
    have eq n : (∫⁻ w,f n w ∂P)=ENNReal.ofReal (∫ w,(Z n w)^2 ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hI n) (ae_of_all _ fun _ => sq_nonneg _)).symm
    simp_rw [eq];exact hs.tsum_ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum mf) fin] with w hw
  have hsum : Summable (fun n => ‖(Z n w)^2‖) := by
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    simpa only [f,←ofReal_norm,Real.norm_eq_abs,show ∀ x : ℝ, |x^2|=x^2 from fun x => abs_of_nonneg (sq_nonneg x)] using hw.ne
  have sq : Tendsto (fun n => (Z n w)^2) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs,show ∀ x : ℝ, |x^2|=x^2 from fun x => abs_of_nonneg (sq_nonneg x)] using hsum.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_apply,Function.comp_def,sqrt_sq_eq_abs,sqrt_zero,Real.norm_eq_abs] using (continuous_sqrt.tendsto (0:ℝ)).comp sq

def node (h : a≤b) (n j : ℕ) : Icc a b :=
  ⟨dyadicMeshPoint a b n (min j (2^n)),dyadicMeshPoint_mem h _ _ (min_le_right _ _)⟩

theorem dyadic_quadratic_ae (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ]
    (A : ℕ → ℕ → Ω → E →L[ℝ] E) (mA : ∀ n j,Measurable[brownianHistoryFiltration hab (node hab n j)] (A n j))
    {M : ℝ} (hM : 0≤M) (bound : ∀ n j w, ‖A n j w‖≤M) :
    ∀ᵐ w ∂μ.prod (vectorPathLaw hab ι),Tendsto (fun n =>
      ∑ j∈Finset.range (2^n), quadratic (A n j) (node hab n j) (node hab n (j+1)) w) atTop (𝓝 0) := by
  let P := μ.prod (vectorPathLaw hab ι)
  let Y := fun n j => quadratic (A n j) (node hab n j) (node hab n (j+1))
  let Z := fun n (w : Ω) => ∑ j∈Finset.range (2^n),Y n j w
  have mono n : Monotone (node hab n) := fun _ _ h => monotone_dyadicMeshPoint hab n (min_le_min_right _ h)
  have z2 n : MemLp (Z n) 2 P := memLp_finsetSum _ (fun j _ =>
    (quadratic_secondMoment hab μ (mono n (Nat.le_succ j)) (A n j) (mA n j) (bound n j)).1)
  apply ae_zero_of_summable_sq P Z (fun n => (z2 n).integrable_sq)
  let C := (2*‖(operatorTrace (ι:=ι))‖^2+6*(Fintype.card ι:ℝ)^2)*M^2*(b-a)^2
  have hs : Summable (fun n : ℕ => C*(1/2:ℝ)^n) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  apply hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => sq_nonneg _))
  intro n
  have width j (hj : j∈Finset.range (2^n)) :
      (node hab n (j+1)).val-(node hab n j).val = dyadicMeshWidth a b n := by
    have h := Finset.mem_range.mp hj
    simp only [node,min_eq_left (Nat.succ_le_of_lt h),min_eq_left h.le,dyadicMeshPoint_succ_sub]
  have rhs := partition_secondMoment hab μ (node hab n) (mono n) (A n) (mA n) hM (bound n) (2^n)
  change (∫ w,(Z n w)^2 ∂P)≤_ at rhs
  apply rhs.trans_eq
  rw [Finset.sum_congr rfl (fun j hj => congrArg (·^2) (width j hj))]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  dsimp only [dyadicMeshWidth,C]
  simp only [div_pow,one_pow];field_simp

end SqrtDiffusion.November.CorrectedDriver
