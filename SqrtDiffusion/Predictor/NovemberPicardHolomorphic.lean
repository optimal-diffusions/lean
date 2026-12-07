import SqrtDiffusion.Predictor.NovemberPicardBootstrap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Liouville

/-! Holomorphy of the actual radial Picard integrals and of the retained
limit on an open radial subset of the time domain. -/
noncomputable section
set_option maxHeartbeats 550000
open MeasureTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Posterior

private theorem radialPrimitive_hasDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    {T : Set ℂ} (hT : IsOpen T) (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    {g : ℂ → E} (hg : DifferentiableOn ℂ g T) {t : ℂ} (ht : t ∈ T) :
    HasDerivAt (fun u : ℂ => u • ∫ r in (0:ℝ)..1, g ((r:ℂ)*u)) (g t) t := by
  obtain ⟨ε,hε,hεT⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds ht)
  let S := Metric.closedBall t (ε/2)
  have hS : S ⊆ T := fun u hu => hεT (Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hu).trans_lt (by linarith)))
  have htS : t ∈ S := Metric.mem_closedBall_self (by positivity)
  have hSn : S ∈ 𝓝 t := Metric.closedBall_mem_nhds _ (by positivity)
  let J : Set ℝ := Icc 0 1
  let f := fun u : ℂ => fun r : ℝ => g ((r:ℂ)*u)
  let d := fun u : ℂ => fun r : ℝ => (r:ℂ) • deriv g ((r:ℂ)*u)
  have hmaps : MapsTo (fun w : ℝ × ℂ => (w.1:ℂ)*w.2) (J ×ˢ S) T :=
    fun w hw => hR _ (hS hw.2) _ hw.1
  have hDc : ContinuousOn (deriv g) T := (hg.deriv hT).continuousOn
  have hcont : ContinuousOn (fun w : ℝ × ℂ => d w.2 w.1) (J ×ˢ S) := by
    apply (Complex.continuous_ofReal.comp continuous_fst).continuousOn.smul
    exact hDc.comp
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd).continuousOn hmaps
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall t (ε/2))).exists_bound_of_continuousOn hcont
  have hInt (u : ℂ) (hu : u ∈ S) : IntervalIntegrable (f u) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact hg.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
      (fun r hr => hR u (hS hu) r hr)
  have hDI : IntervalIntegrable (d t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact Complex.continuous_ofReal.continuousOn.smul
      (hDc.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
        (fun r hr => hR t ht r hr))
  have hJ (r : ℝ) (hr : r ∈ uIoc (0:ℝ) 1) : r ∈ J := by
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    exact ⟨hr.1.le,hr.2⟩
  have hDer := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := f) (F' := d) (bound := fun _ => C) (a := (0:ℝ)) (b := 1)
    hSn ((show ∀ᶠ u in 𝓝 t, u ∈ S from hSn).mono
      fun u hu => (hInt u hu).aestronglyMeasurable_restrict_uIoc)
    (hInt t htS) hDI.aestronglyMeasurable_restrict_uIoc
    (ae_of_all _ fun r hr u hu => hC (r,u) ⟨hJ r hr,hu⟩)
    intervalIntegrable_const
    (ae_of_all _ fun r hr u hu => by
      have hgu := ((hg _ (hR u (hS hu) r (hJ r hr))).differentiableAt
        (hT.mem_nhds (hR u (hS hu) r (hJ r hr)))).hasDerivAt
      have hh : HasDerivAt (fun q : ℂ => (r:ℂ)*q) (r:ℂ) u := by
        simpa only [id_eq,mul_one] using (hasDerivAt_id u).const_mul (r:ℂ)
      exact hgu.scomp u hh)
  have hFTC : (∫ r in (0:ℝ)..1, f t r + t • d t r) = g t := by
    have hd (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun r : ℝ => (r:ℂ) • f t r) (f t r + t • d t r) r := by
      rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
      have hgr := ((hg _ (hR t ht r hr)).differentiableAt (hT.mem_nhds (hR t ht r hr))).hasDerivAt
      have ho : HasDerivAt (fun r : ℝ => (r : ℂ)) (1:ℂ) r :=
        Complex.ofRealCLM.hasDerivAt
      have hh : HasDerivAt (fun r : ℝ => (r:ℂ)*t) t r := by
        simpa only [one_mul] using ho.mul_const t
      have hcomp : HasDerivAt (f t) (t • deriv g ((r:ℂ)*t)) r := hgr.scomp r hh
      have hprod := ho.smul hcomp
      change HasDerivAt (fun x : ℝ => (x:ℂ) • f t x)
        ((r:ℂ) • (t • deriv g ((r:ℂ)*t)) + (1:ℂ) • f t r) r at hprod
      rw [one_smul,smul_comm (r:ℂ) t, add_comm] at hprod
      exact hprod
    have hi := (hInt t htS).add (hDI.smul t)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
    simpa [f] using h
  have hprod := (hasDerivAt_id t).smul hDer.2
  have heq : (∫ r in (0:ℝ)..1, f t r) +
      t • (∫ r in (0:ℝ)..1, d t r) = g t := by
    have hi : IntervalIntegrable (fun r => t • d t r) volume 0 1 := hDI.smul t
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_add (hInt t htS) hi]
    exact hFTC
  change HasDerivAt (fun u : ℂ => u • ∫ r in (0:ℝ)..1, g ((r:ℂ)*u))
    (t • (∫ r in (0:ℝ)..1, d t r) + (1:ℂ) • ∫ r in (0:ℝ)..1, f t r) t at hprod
  rw [one_smul,add_comm,heq] at hprod
  exact hprod

variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem hasDerivAt_centeredPicardStep (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (T : Set ℂ) (hT : IsOpen T)
    (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hP : DifferentiableOn ℂ P T)
    (hD : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,P t) ≠ 0)
    {t : ℂ} (ht : t ∈ T) :
    HasDerivAt (centeredPicardStep prior s z P) (centeredVelocity prior s z (t,P t)) t := by
  let g := fun u : ℂ => centeredVelocity prior s z (u,P u)
  change HasDerivAt (fun u : ℂ => u • ∫ r in (0:ℝ)..1, g ((r:ℂ)*u)) (g t) t
  have hg : DifferentiableOn ℂ g T := by
    intro u hu
    let a := fun w : ℂ => (w,P w)
    have ha : DifferentiableAt ℂ a u :=
      differentiableAt_id.prodMk ((hP u hu).differentiableAt (hT.mem_nhds hu))
    have hb : DifferentiableAt ℂ (centeredVelocity prior s z) (a u) :=
      differentiableAt_centeredVelocity prior s z (hD u hu).1 (hD u hu).2
    exact (hb.comp u ha).differentiableWithinAt
  exact radialPrimitive_hasDerivAt hT hR hg ht

theorem differentiableOn_centeredPicardStep (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (T : Set ℂ) (hT : IsOpen T)
    (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hP : DifferentiableOn ℂ P T)
    (hD : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,P t) ≠ 0) :
    DifferentiableOn ℂ (centeredPicardStep prior s z P) T := by
  intro t ht
  exact (hasDerivAt_centeredPicardStep prior s z P T hT hR hP hD ht).differentiableAt.differentiableWithinAt

theorem differentiableOn_centeredPicardIterate_retained (s : ℝ) (z : EuclideanSpace ℝ ι)
    (T : Set ℂ) (hT : IsOpen T)
    (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (N : ℕ)
    (hD : ∀ t ∈ T, ∀ n ≤ N, 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,centeredPicardIterate prior s z n t) ≠ 0) :
    ∀ n ≤ N+1, DifferentiableOn ℂ (centeredPicardIterate prior s z n) T := by
  intro n
  induction n with
  | zero =>
    intro _
    change DifferentiableOn ℂ (fun _ : ℂ => (0 : EuclideanSpace ℂ ι)) T
    exact fun _ _ => (differentiableAt_const (0 : EuclideanSpace ℂ ι)).differentiableWithinAt
  | succ n ih =>
    intro hn
    exact differentiableOn_centeredPicardStep prior s z _ T hT hR (ih (by omega))
      (fun t ht => hD t ht n (by omega))

/-- The actual uniform limit is holomorphic on any open radial subdomain
on which the normalized integrands are well-defined and retained. -/
theorem differentiableOn_centeredPicardLimit (s : ℝ) (z : EuclideanSpace ℝ ι)
    {P : ℂ → EuclideanSpace ℂ ι} {T : Set ℂ} (hT : IsOpen T)
    (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hD : ∀ t ∈ T, ∀ n, 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,centeredPicardIterate prior s z n t) ≠ 0)
    (hP : TendstoUniformlyOn (centeredPicardIterate prior s z) P atTop T) :
    DifferentiableOn ℂ P T := by
  apply hP.tendstoLocallyUniformlyOn.differentiableOn _ hT
  apply Filter.Eventually.of_forall
  intro n
  exact differentiableOn_centeredPicardIterate_retained prior s z T hT hR n
    (fun t ht j _ => hD t ht j) n (Nat.le_succ _)


/-- On the interior analytic domain, the retained fixed point solves
the actual complex ODE, not only the integral equation. -/
theorem hasDerivAt_centeredPicardFixedPoint (s : ℝ) (z : EuclideanSpace ℝ ι)
    {P : ℂ → EuclideanSpace ℂ ι} {T : Set ℂ} (hT : IsOpen T)
    (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hP : DifferentiableOn ℂ P T)
    (hD : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,P t) ≠ 0)
    (hFix : ∀ t ∈ T, centeredPicardStep prior s z P t = P t)
    {t : ℂ} (ht : t ∈ T) :
    HasDerivAt P (centeredVelocity prior s z (t,P t)) t := by
  apply (hasDerivAt_centeredPicardStep prior s z P T hT hR hP hD ht).congr_of_eventuallyEq
  filter_upwards [hT.mem_nhds ht] with u hu
  exact (hFix u hu).symm

/-- Cauchy's estimate for the velocity along the actual limit. The disk
and the uniform bound are supplied at the query time, not at a different center. -/
theorem norm_iteratedDeriv_centeredPicardVelocity_le (s : ℝ) (z : EuclideanSpace ℝ ι)
    {P : ℂ → EuclideanSpace ℂ ι} {T : Set ℂ} (hT : IsOpen T)
    (hP : DifferentiableOn ℂ P T)
    (hD : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,P t) ≠ 0)
    {c : ℂ} {R A : ℝ} (hR : 0 < R) (hDisk : Metric.closedBall c R ⊆ T)
    (hA : ∀ t ∈ Metric.sphere c R, ‖centeredVelocity prior s z (t,P t)‖ ≤ A)
    (n : ℕ) :
    ‖iteratedDeriv n (fun t => centeredVelocity prior s z (t,P t)) c‖ ≤
      n.factorial * A / R^n := by
  let F := fun t => centeredVelocity prior s z (t,P t)
  have hF : DifferentiableOn ℂ F T := by
    intro t ht
    let q := fun w : ℂ => (w,P w)
    have hi : DifferentiableAt ℂ q t :=
      differentiableAt_id.prodMk ((hP t ht).differentiableAt (hT.mem_nhds ht))
    have ho : DifferentiableAt ℂ (centeredVelocity prior s z) (q t) :=
      differentiableAt_centeredVelocity prior s z (hD t ht).1 (hD t ht).2
    exact (ho.comp t hi).differentiableWithinAt
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    ((hF.mono (Metric.closure_ball_subset_closedBall.trans hDisk)).diffContOnCl) hA

end SqrtDiffusion.Predictor.NovemberCausal
