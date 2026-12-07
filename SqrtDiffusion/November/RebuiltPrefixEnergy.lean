import SqrtDiffusion.November.RebuiltIntrinsicWeight
import SqrtDiffusion.November.PhysicalTerminalMoment
open MeasureTheory Set Real
noncomputable section
namespace SqrtDiffusion.November

/-- An integrable time majorant for the nonnegative conditional first
moments supplies joint integrability and the exact integrated budget. -/
theorem rebuilt_spacetime_budget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (t : ℝ) (ht : 0≤t) (X : ℝ → Ω → ℝ) (mX : Measurable (Function.uncurry X))
    (K : ℝ → ℝ) (iK : IntervalIntegrable K volume 0 t)
    (positive : ∀ r ∈ Icc 0 t, ∀ ω,0≤X r ω)
    (row : ∀ r ∈ Icc 0 t, Integrable (X r) P ∧ (∫ ω,X r ω ∂P) ≤ K r) :
    let μ := (volume.restrict (Ioc 0 t)).prod P
    Integrable (Function.uncurry X) μ ∧ (∫ y,Function.uncurry X y ∂μ)≤∫ r in 0..t,K r := by
  intro μ
  have mem : ∀ᵐ r ∂volume.restrict (Ioc 0 t), r ∈ Icc 0 t :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ h ↦ ⟨h.1.le,h.2⟩
  have pos r (h : r ∈ Icc 0 t) : (∫ ω,‖X r ω‖ ∂P)=(∫ ω,X r ω ∂P) :=
    integral_congr_ae (ae_of_all _ fun ω ↦ Real.norm_of_nonneg (positive r h ω))
  have i : Integrable (Function.uncurry X) μ := by
    apply (integrable_prod_iff mX.aestronglyMeasurable).mpr
    refine ⟨mem.mono fun r h ↦ (row r h).1,?_⟩
    apply iK.1.mono' (mX.norm.stronglyMeasurable.integral_prod_right' (ν := P)).aestronglyMeasurable
    filter_upwards [mem] with r hr
    change ‖∫ ω,‖X r ω‖ ∂P‖ ≤ _
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),pos r hr]
    exact (row r hr).2
  refine ⟨i,?_⟩
  rw [integral_prod _ i,intervalIntegral.integral_of_le ht]
  exact integral_mono_ae i.integral_prod_left iK.1 (mem.mono fun r h ↦ (row r h).2)

/-- Pointwise weighted generator row before the frozen-noise Fisher estimate.
B bounds the physical trace, absolute potential and tilted moment. -/
theorem rebuilt_generator_row {W β η V H F J A B gen rate D : ℝ}
    (hw : 0≤W) (hβ : 0≤β) (βmax : β≤rate*W) (hh : 0≤H) (hf : 0≤F)
    (ha : 0≤A) (hB : H+|V|+A≤B) (vhalf : V≤H/2) (hd : 0<D)
    (genbd : gen≤ -(1-η)^2*J-η*F^2+63*A) :
    W*gen+V*β*F ≤ -(1-η)^2*(W*J)+(1/8-η)*(W*F^2)+64*(1+rate^2*D)*(W*(B+B^2/D)) := by
  have b0 : 0≤B := by linarith only [hB,hh,abs_nonneg V,ha]
  have hb : H≤B := by linarith only [hB,abs_nonneg V,ha]
  have ab : A≤B := by linarith only [hB,abs_nonneg V,hh]
  have y := large_diffusion_weighted_drift (gen := gen+(1-η)^2*J+η*F^2-F^2/2)
    (k := 63) (Θ := A) hw hβ βmax hh hf vhalf (by linarith only [genbd])
  have v : 0≤B^2/D := div_nonneg (sq_nonneg _) hd.le
  have m := mul_nonneg hw (add_nonneg b0 v)
  have s : W*H^2≤D*(W*(B+B^2/D)) := by
    have he : B^2/D*D=B^2 := by field_simp
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hb 2) hw,
      mul_nonneg (mul_nonneg hd.le hw) b0,congrArg (fun x : ℝ ↦ W*x) he]
  have a : W*A≤W*(B+B^2/D) := mul_le_mul_of_nonneg_left (ab.trans (le_add_of_nonneg_right v)) hw
  nlinarith only [y,a,mul_le_mul_of_nonneg_left s (sq_nonneg rate),
    mul_nonneg (mul_nonneg (sq_nonneg rate) hd.le) m,m]

/-- Integrate the generator row, substitute the expected Itô balance and the
scaled frozen Fisher lower bound. The result is the exact historical prefix
constant, uniform at both endpoints of the diffusion range. -/
theorem rebuilt_prefix_algebra {η E J Y M G I D rate q V₀ Vₜ : ℝ}
    (e0 : 0≤E) (d0 : 0≤D) (g0 : 0≤G) (i0 : 0≤I) (small : rate*q≤1)
    (drift : Y≤ -(1-η)^2*J+(1/8-η)*E+64*(1+rate^2*D)*M)
    (ito : Y=Vₜ-V₀)
    (stein : (1-η)^2*E/2-3*rate*q*D*G/8≤(1-η)^2*J)
    (moment : M≤7*D*I) (boundary : V₀-Vₜ≤14*D*G) :
    E≤200000000*D*(G+(1+rate^2*D)*I) := by
  have R : 0≤rate^2*D := mul_nonneg (sq_nonneg _) d0
  have penalty := mul_le_mul_of_nonneg_right small (mul_nonneg d0 g0)
  have mark := mul_le_mul_of_nonneg_left moment (show 0≤64*(1+rate^2*D) by linarith only [R])
  nlinarith only [ito,drift,stein,boundary,mark,penalty,mul_nonneg (sq_nonneg η) e0,
    mul_nonneg d0 g0,mul_nonneg d0 (mul_nonneg (add_nonneg zero_le_one R) i0)]

end SqrtDiffusion.November
