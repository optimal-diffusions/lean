import SqrtDiffusion.November.DynkinSquarePath
import SqrtDiffusion.Diffusion.ProgressiveAverageAdapted

open MeasureTheory ProbabilityTheory Set
open SqrtDiffusion.Diffusion.ProgressiveAverage
noncomputable section
namespace SqrtDiffusion.November

private theorem int_bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {f : Ω → ℝ} (m : Measurable f) (C : ℝ) (h : ∀ ω, ‖f ω‖≤C) : Integrable f P :=
  (integrable_const C).mono' m.aestronglyMeasurable (ae_of_all _ h)

/-- Expectation of the compensated square, using only bounded test and drift,
past measurability, and the actual (first-order) Dynkin martingale. -/
theorem dynkin_square_mean {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {a b : ℝ} (hab : a≤b) (ℱ : Filtration (Icc a b) mΩ) (M : Icc a b → Ω → ℝ) (hm : Martingale M ℱ P)
    (y g : ℝ → Ω → ℝ) (my : Measurable y.uncurry) (mg : Measurable g.uncurry)
    (cy : ∀ ω, Continuous (fun u ↦ y u ω)) (cg : ∀ ω, Continuous (fun u ↦ g u ω))
    (ya : Measurable[ℱ ⟨a,le_rfl,hab⟩] (y a))
    (ga : ∀ u : Icc a b, Measurable[ℱ u] (g u))
    (K R : ℝ) (by' : ∀ u ω, ‖y u ω‖≤K) (bg : ∀ u ω, ‖g u ω‖≤R)
    (dec : ∀ (t : Icc a b) ω, M t ω = y t ω-y a ω-(∫ u in a..t.val, g u ω))
    (t : Icc a b) :
    (∫ ω, (M t ω)^2 ∂P) = (∫ ω, (y t ω)^2 ∂P)-(∫ ω,(y a ω)^2 ∂P)-
      2*(∫ u in a..t.val, ∫ ω, y u ω*g u ω ∂P) := by
  let i : Icc a b := ⟨a,le_rfl,hab⟩
  let T := volume.restrict (Ioc a t.val)
  let V := fun u : ℝ ↦ M (projIcc a b hab u)
  have m0 ω : M i ω=0 := by simpa only [i,sub_self,intervalIntegral.integral_same] using dec i ω
  have cont ω : Continuous (fun k ↦ M k ω) := by
    have c := ((cy ω).sub (continuous_const (y := y a ω))).sub (intervalIntegral.differentiable_integral_of_continuous (a := a) (cg ω)).continuous
    exact (c.comp continuous_subtype_val).congr (fun k ↦ (dec k ω).symm)
  have mm : Measurable V.uncurry := (measurable_process ℱ hab M (hm.stronglyAdapted.isStronglyProgressive_of_continuous cont).isProgressive).comp
    (((continuous_projIcc (h := hab)).measurable.comp measurable_fst).prodMk measurable_snd)
  have mt := (hm.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl
  have bound (k : Icc a b) ω : ‖M k ω‖≤(K+K)+R*(b-a) := by
    rw [dec]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (by' _ _) (by' _ _))) ?_)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ ↦ bg u ω)).trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr k.2.1)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right k.2.2 _) ((norm_nonneg _).trans (bg a ω))
  let B := K+K+R*(b-a)
  let Z := fun p : ℝ × Ω ↦ g p.1 p.2*(M t p.2-V p.1 p.2)
  have iz : Integrable Z (T.prod P) := int_bounded _ (mg.mul ((mt.comp measurable_snd).sub mm)) (R*(B+B))
    (fun p ↦ by
      change ‖g p.1 p.2*(M t p.2-V p.1 p.2)‖≤_
      rw [norm_mul]
      exact mul_le_mul (bg _ _) ((norm_sub_le _ _).trans (add_le_add (bound _ _) (bound _ _))) (norm_nonneg _) ((norm_nonneg _).trans (bg p.1 p.2)))
  let L := fun p : ℝ × Ω ↦ y p.1 p.2*g p.1 p.2
  have iL : Integrable L (T.prod P) := int_bounded _ (my.mul mg) (K*R)
    (fun p ↦ by change ‖y p.1 p.2*g p.1 p.2‖≤_; rw [norm_mul]; exact mul_le_mul (by' _ _) (bg _ _) (norm_nonneg _) ((norm_nonneg _).trans (by' p.1 p.2)))
  have ia (u : ℝ) : Integrable (fun ω ↦ y u ω * M t ω) P := int_bounded P ((my.comp measurable_prodMk_left).mul mt) (K*B)
    (fun ω ↦ by rw [norm_mul]; exact mul_le_mul (by' u ω) (bound t ω) (norm_nonneg _) ((norm_nonneg _).trans (by' u ω)))
  have iy u : Integrable (fun ω ↦ (y u ω)^2) P := int_bounded P ((my.comp measurable_prodMk_left).pow_const 2) (K^2)
    (fun ω ↦ by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (by' _ _) 2)
  have zeroA := dynkin_past_mul P ℱ M hm i t t.2.1 (y a) ya.aestronglyMeasurable (ia a)
  simp only [m0,sub_zero] at zeroA
  have onT : ∀ᵐ u ∂T, u ∈ Ioc a t.val := ae_restrict_mem measurableSet_Ioc
  have zeroZ : (∫ p, Z p ∂T.prod P)=0 := by
    rw [integral_prod _ iz]
    apply integral_eq_zero_of_ae
    filter_upwards [onT] with u hu
    let k : Icc a b := ⟨u,hu.1.le,hu.2.trans t.2.2⟩
    have ig : Integrable (fun ω ↦ g u ω*M t ω) P := int_bounded P ((mg.comp measurable_prodMk_left).mul mt) (R*B)
      (fun ω ↦ by rw [norm_mul]; exact mul_le_mul (bg u ω) (bound t ω) (norm_nonneg _) ((norm_nonneg _).trans (bg u ω)))
    have h := dynkin_past_mul P ℱ M hm k t hu.2 (g u) (ga k).aestronglyMeasurable ig
    simpa only [Z,V,projIcc_of_mem hab (show u ∈ Icc a b from k.2),Pi.zero_apply] using h
  have path ω := dynkin_square_path (fun u ↦ y u ω) (fun u ↦ g u ω) (cy ω) (cg ω) a t.val
  have eq ω : (M t ω)^2 = (y t ω)^2-(y a ω)^2-2*(∫ u, L (u,ω) ∂T)-2*(y a ω*M t ω)-2*(∫ u, Z (u,ω) ∂T) := by
    have e : (∫ u, Z (u,ω) ∂T) = ∫ u in a..t.val, g u ω*(M t ω-(y u ω-y a ω-(∫ v in a..u, g v ω))) := by
      rw [intervalIntegral.integral_of_le t.2.1]
      apply integral_congr_ae
      filter_upwards [onT] with u hu
      let k : Icc a b := ⟨u,hu.1.le,hu.2.trans t.2.2⟩
      simp only [Z,V,projIcc_of_mem hab (show u ∈ Icc a b from k.2),dec]
    rw [e,dec]
    simpa only [intervalIntegral.integral_of_le t.2.1,mul_assoc,L,T] using path ω
  simp_rw [eq]
  rw [integral_sub (f := fun ω ↦ (y t ω)^2-(y a ω)^2-2*(∫ u, L (u,ω) ∂T)-2*(y a ω*M t ω)) (g := fun ω ↦ 2*(∫ u, Z (u,ω) ∂T)) ((((iy t).sub (iy a)).sub (iL.integral_prod_right.const_mul 2)).sub ((ia a).const_mul 2))
      (iz.integral_prod_right.const_mul 2), integral_sub (f := fun ω ↦ (y t ω)^2-(y a ω)^2-2*(∫ u, L (u,ω) ∂T)) (g := fun ω ↦ 2*(y a ω*M t ω)) (((iy t).sub (iy a)).sub (iL.integral_prod_right.const_mul 2)) ((ia a).const_mul 2),
    integral_sub (f := fun ω ↦ (y t ω)^2-(y a ω)^2) (g := fun ω ↦ 2*(∫ u, L (u,ω) ∂T)) ((iy t).sub (iy a)) (iL.integral_prod_right.const_mul 2),integral_sub (iy t) (iy a),integral_const_mul,integral_const_mul,integral_const_mul,
    zeroA,←integral_prod_symm Z iz,zeroZ,←integral_prod_symm L iL,integral_prod L iL,intervalIntegral.integral_of_le t.2.1]
  ring

end SqrtDiffusion.November
