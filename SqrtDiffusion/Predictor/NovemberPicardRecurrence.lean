import Mathlib.Algebra.Order.Field.GeomSum
import SqrtDiffusion.Predictor.NovemberPriorSpatial
import SqrtDiffusion.Predictor.NovemberCenteredPotentialModulus

/-! The manuscript's actual straight-segment Picard operator and its
weighted quantitative contraction on retained displacement slices. -/
noncomputable section
open MeasureTheory Set
namespace SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.Posterior
variable {ι : Type} [Fintype ι]
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

def centeredPicardIntegrand (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (t : ℂ) (r : ℝ) : EuclideanSpace ℂ ι :=
  let v := (r : ℂ)*t
  centeredVelocity prior s z (v,P v)

/-- Integration over the actual segment from zero to the complex time. -/
def centeredPicardStep (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (t : ℂ) : EuclideanSpace ℂ ι :=
  t • ∫ r in (0:ℝ)..1, centeredPicardIntegrand prior s z P t r

def centeredPicardIterate (s : ℝ) (z : EuclideanSpace ℝ ι) : ℕ → ℂ → EuclideanSpace ℂ ι
  | 0 => fun _ => 0
  | n+1 => centeredPicardStep prior s z (centeredPicardIterate s z n)

theorem centeredPicardStep_zero (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) :
    centeredPicardStep prior s z P 0 = 0 := by simp [centeredPicardStep]

theorem norm_centeredPicardStep_le (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (t : ℂ) {A : ℝ}
    (hA : ∀ r ∈ Icc (0:ℝ) 1, ‖centeredPicardIntegrand prior s z P t r‖ ≤ A) :
    ‖centeredPicardStep prior s z P t‖ ≤ ‖t‖*A := by
  rw [centeredPicardStep, norm_smul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := centeredPicardIntegrand prior s z P t) (C := A) (fun x hx => by
      apply hA x
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
      exact ⟨hx.1.le,hx.2⟩)
  simpa using h

/-- A single Picard step gains the small factor `B * H` in the norm
weighted by distance from the origin. The hypotheses use the real segment
parametrization, not an approximate discrete recursion. -/
theorem norm_centeredPicardStep_sub_le (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P Q : ℂ → EuclideanSpace ℂ ι) (t : ℂ) {B H D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (ht : ‖t‖ ≤ H)
    (hP : IntervalIntegrable (centeredPicardIntegrand prior s z P t) volume 0 1)
    (hQ : IntervalIntegrable (centeredPicardIntegrand prior s z Q t) volume 0 1)
    (hOld : ∀ r ∈ Icc (0:ℝ) 1, ‖P ((r:ℂ)*t)-Q ((r:ℂ)*t)‖ ≤ D*‖(r:ℂ)*t‖)
    (hSecant : ∀ r ∈ Icc (0:ℝ) 1,
      ‖centeredPicardIntegrand prior s z P t r - centeredPicardIntegrand prior s z Q t r‖ ≤
        B*‖P ((r:ℂ)*t)-Q ((r:ℂ)*t)‖) :
    ‖centeredPicardStep prior s z P t - centeredPicardStep prior s z Q t‖ ≤
      (B*H)*D*‖t‖ := by
  rw [centeredPicardStep, centeredPicardStep, ← smul_sub, ← intervalIntegral.integral_sub hP hQ,
    norm_smul]
  have hpoint (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : ‖(r:ℂ)*t‖ ≤ H := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans ht
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
    (f := fun r => centeredPicardIntegrand prior s z P t r - centeredPicardIntegrand prior s z Q t r)
    (C := B*(D*H)) (fun r hr => by
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
      have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1.le,hr.2⟩
      exact (hSecant r hr').trans (mul_le_mul_of_nonneg_left
        ((hOld r hr').trans (mul_le_mul_of_nonneg_left (hpoint r hr') hD)) hB))
  have hh : ‖∫ r in (0:ℝ)..1, centeredPicardIntegrand prior s z P t r -
    centeredPicardIntegrand prior s z Q t r‖ ≤ B*(D*H) := by simpa using h
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg t)).trans_eq (by ring)

/-- Use the checked displacement Jacobian on the actual convex sublevels
to furnish the Picard secant, with no interpolation assumption on starts. -/
theorem norm_centeredPicardStep_sub_le_of_jacobian (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P Q : ℂ → EuclideanSpace ℂ ι) (t : ℂ) {B H D : ℝ}
    (hB : 0 ≤ B) (hD : 0 ≤ D) (ht : ‖t‖ ≤ H)
    (hP : IntervalIntegrable (centeredPicardIntegrand prior s z P t) volume 0 1)
    (hQ : IntervalIntegrable (centeredPicardIntegrand prior s z Q t) volume 0 1)
    (hOld : ∀ r ∈ Icc (0:ℝ) 1, ‖P ((r:ℂ)*t)-Q ((r:ℂ)*t)‖ ≤ D*‖(r:ℂ)*t‖)
    (S : ℂ → Set (EuclideanSpace ℂ ι))
    (hS : ∀ r ∈ Icc (0:ℝ) 1, let v := (r:ℂ)*t
      Convex ℝ (S v) ∧ P v ∈ S v ∧ Q v ∈ S v ∧
      0 < ((Complex.exp v)^2).re ∧
      (∀ x ∈ S v, channelComplexTiltPartition prior s z (v,x) ≠ 0) ∧
      (∀ x ∈ S v, complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (v,x)) ≤ B)) :
    ‖centeredPicardStep prior s z P t - centeredPicardStep prior s z Q t‖ ≤
      (B*H)*D*‖t‖ := by
  apply norm_centeredPicardStep_sub_le prior s z P Q t hB hD ht hP hQ hOld
  intro r hr
  obtain ⟨hc,hp,hq,hd,hz,hm⟩ := hS r hr
  exact centeredVelocity_spatial_secant prior s B ((r:ℂ)*t) z _ hc hd hz hm hq hp


/-- The exponential-moment sublevel simultaneously records true integrability
and the log-potential threshold, so a divergent integral cannot pass retention. -/
def centeredPicardSlice (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ) (p ℓ R : ℝ) :
    Set (EuclideanSpace ℂ ι) :=
  {Δ | ‖Δ‖ ≤ R ∧
    Integrable (fun x => Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x))
      (Channel.posterior prior s z) ∧
    (∫ x, Real.exp (centeredPotentialIntegrand prior s z (t,Δ) p x)
        ∂Channel.posterior prior s z) ≤ Real.exp ℓ}

private theorem centeredLikelihood_affine_displacement
    (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ) (x : EuclideanSpace ℝ ι)
    (D E : EuclideanSpace ℂ ι) (a b : ℝ) (hab : a+b=1) :
    centeredLikelihood prior s z (t,a•D+b•E) x =
      (a:ℂ)*centeredLikelihood prior s z (t,D) x +
      (b:ℂ)*centeredLikelihood prior s z (t,E) x := by
  have hcast (c : ℝ) (W : EuclideanSpace ℂ ι) : c • W = (c : ℂ) • W := by
    apply PiLp.ext
    intro i
    simp only [PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  rw [hcast a D,hcast b E]
  simp only [centeredLikelihood_eq_source, complexBilinearRealDot_add, complexBilinearRealDot_smul]
  have hc : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  linear_combination
    -hc * ((Complex.exp t-1)*Complex.ofReal
      (inner ℝ (z-Channel.posteriorMean prior s z) (Channel.posteriorFluctuation prior s z x)) -
      ((Complex.exp t)^2-1)/2*Complex.ofReal
        (‖Channel.posteriorFluctuation prior s z x‖^2 -
          Matrix.trace (channelCovarianceMatrix prior s z)))

theorem convex_centeredPicardSlice (s : ℝ) (z : EuclideanSpace ℝ ι) (t : ℂ)
    {p ℓ R : ℝ} (hp : 0 ≤ p) : Convex ℝ (centeredPicardSlice prior s z t p ℓ R) := by
  intro D hD E hE a b ha hb hab
  rcases hD with ⟨hDn, hDi, hDb⟩
  rcases hE with ⟨hEn, hEi, hEb⟩
  let U := fun Δ x => centeredPotentialIntegrand prior s z (t,Δ) p x
  have hU (x : EuclideanSpace ℝ ι) : U (a•D+b•E) x ≤ a*U D x+b*U E x := by
    dsimp only [U]
    unfold centeredPotentialIntegrand
    rw [centeredLikelihood_affine_displacement prior s z t x D E a b hab]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    have ha' := abs_add_le (a*(centeredLikelihood prior s z (t,D) x).im)
      (b*(centeredLikelihood prior s z (t,E) x).im)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at ha'
    nlinarith only [mul_le_mul_of_nonneg_left ha' hp]
  have hmajor (x : EuclideanSpace ℝ ι) :
      Real.exp (U (a•D+b•E) x) ≤ a*Real.exp (U D x)+b*Real.exp (U E x) :=
    (Real.exp_le_exp.mpr (hU x)).trans
      (convexOn_exp.2 (mem_univ (U D x)) (mem_univ (U E x)) ha hb hab)
  have hi := (hDi.const_mul a).add (hEi.const_mul b)
  have hj : Integrable (fun x => Real.exp (U (a•D+b•E) x)) (Channel.posterior prior s z) :=
    hi.mono' (Real.continuous_exp.measurable.comp
      (centeredPotentialIntegrand_measurable prior s z (t,a•D+b•E) p)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact hmajor x)
  refine ⟨?_,hj,?_⟩
  · calc
      ‖a•D+b•E‖ ≤ ‖a•D‖+‖b•E‖ := norm_add_le _ _
      _ = a*‖D‖+b*‖E‖ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ R := by
        linarith only [mul_le_mul_of_nonneg_left hDn ha, mul_le_mul_of_nonneg_left hEn hb,
          congrArg (· * R) hab]
  · have h := integral_mono hj hi hmajor
    simp only [Pi.add_apply] at h
    rw [integral_add (hDi.const_mul a) (hEi.const_mul b), integral_const_mul, integral_const_mul] at h
    exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hDb ha)
      (mul_le_mul_of_nonneg_left hEb hb)).trans_eq (by rw [← add_mul,hab,one_mul]))


/-- Geometric estimate for successive actual iterates through the retained
prefix. The Bochner integrability and the termwise analytic input remain
explicit, so the estimate is not an unconditional regularity theorem. -/
theorem centeredPicardIterate_adjacent_bound (s : ℝ) (z : EuclideanSpace ℝ ι)
    (T : Set ℂ) (p ℓ R : ℝ) (N : ℕ) {A B H : ℝ}
    (hp : 0 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hRadial : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hT : ∀ t ∈ T, ‖t‖ ≤ H ∧ 0 < ((Complex.exp t)^2).re)
    (hSlice : ∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ R)
    (hV : ∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      ‖centeredVelocity prior s z (t,Δ)‖ ≤ A)
    (hJ : ∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
        complexFrobeniusNorm (centeredVelocitySpatialMatrix prior s z (t,Δ)) ≤ B)
    (hI : ∀ n ≤ N, ∀ t ∈ T,
      IntervalIntegrable (centeredPicardIntegrand prior s z
        (centeredPicardIterate prior s z n) t) volume 0 1) :
    ∀ n ≤ N, ∀ t ∈ T, ‖centeredPicardIterate prior s z (n+1) t -
      centeredPicardIterate prior s z n t‖ ≤ (A*(B*H)^n)*‖t‖ := by
  intro n
  induction n with
  | zero =>
    intro hn t ht
    simp only [centeredPicardIterate, sub_zero, pow_zero, mul_one]
    have h := norm_centeredPicardStep_le prior s z (fun _ => 0) t
      (fun r hr => by
        dsimp only [centeredPicardIntegrand]
        have hrt := hRadial t ht r hr
        exact hV _ hrt 0 (hSlice 0 hn _ hrt))
    exact h.trans_eq (mul_comm _ _)
  | succ n ih =>
    intro hn t ht
    have hn' : n ≤ N := Nat.le_trans (Nat.le_succ n) hn
    let P := centeredPicardIterate prior s z (n+1)
    let Q := centeredPicardIterate prior s z n
    change ‖centeredPicardStep prior s z P t - centeredPicardStep prior s z Q t‖ ≤ _
    have h := norm_centeredPicardStep_sub_le_of_jacobian prior s z P Q t hB
      (D := A*(B*H)^n) (by positivity) (hT t ht).1 (hI _ hn t ht) (hI _ hn' t ht)
      (fun r hr => ih hn' _ (hRadial t ht r hr)) (fun u => centeredPicardSlice prior s z u p ℓ R)
      (fun r hr => by
        have hu := hRadial t ht r hr
        exact ⟨convex_centeredPicardSlice prior s z _ hp, hSlice _ hn _ hu,
          hSlice _ hn' _ hu, (hT _ hu).2, fun Δ hΔ => (hJ _ hu Δ hΔ).1,
          fun Δ hΔ => (hJ _ hu Δ hΔ).2⟩)
    exact h.trans_eq (by rw [pow_succ]; ring)


/-- Summing through the actual retained prefix yields the geometric
displacement tail from the last uniformly retained iterate. -/
theorem centeredPicardIterate_tail_bound (s : ℝ) (z : EuclideanSpace ℝ ι)
    (t : ℂ) {A q : ℝ} (hq : 0 ≤ q) (hq₁ : q < 1)
    {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ k < n, ‖centeredPicardIterate prior s z (k+1) t -
      centeredPicardIterate prior s z k t‖ ≤ (A*q^k)*‖t‖)
    (hA : 0 ≤ A) :
    ‖centeredPicardIterate prior s z n t - centeredPicardIterate prior s z m t‖ ≤
      (A*‖t‖)*(q^m/(1-q)) := by
  let P := fun k => centeredPicardIterate prior s z k t
  have hpoly := dist_le_Ico_sum_of_dist_le (f := P) hmn (d := fun k => (A*‖t‖)*q^k)
    (fun {_} _ hk => by
      rw [dist_comm,dist_eq_norm]
      exact (h _ hk).trans_eq (by ring))
  rw [← Finset.mul_sum] at hpoly
  have hg := geom_sum_Ico_le_of_lt_one (m := m) (n := n) hq hq₁
  rw [← dist_eq_norm, dist_comm]
  exact hpoly.trans (mul_le_mul_of_nonneg_left hg (mul_nonneg hA (norm_nonneg _)))

/-- The checked actual velocity is interval integrable on a radial path
whenever that path has continuity and does not leave its analytic domain. -/
theorem intervalIntegrable_centeredPicardIntegrand (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (t : ℂ) (T : Set ℂ) (hP : ContinuousOn P T)
    (hT : ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hD : ∀ r ∈ Icc (0:ℝ) 1, let v := (r:ℂ)*t
      0 < ((Complex.exp v)^2).re ∧ channelComplexTiltPartition prior s z (v,P v) ≠ 0) :
    IntervalIntegrable (centeredPicardIntegrand prior s z P t) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have hv : Continuous (fun r : ℝ => (r:ℂ)*t) := Complex.continuous_ofReal.mul continuous_const
  intro r hr
  have hpath : ContinuousWithinAt (fun u : ℝ => ((u:ℂ)*t,P ((u:ℂ)*t))) (Icc 0 1) r :=
    hv.continuousWithinAt.prodMk
      ((hP _ (hT r hr)).comp (f := fun u : ℝ => (u:ℂ)*t) hv.continuousWithinAt hT)
  let g := fun u : ℝ => ((u:ℂ)*t,P ((u:ℂ)*t))
  have ho : ContinuousAt (centeredVelocity prior s z) (g r) :=
    (differentiableAt_centeredVelocity prior s z (hD r hr).1 (hD r hr).2).continuousAt
  exact ho.comp_continuousWithinAt (f := g) hpath


/-- Continuity through a genuine Picard step on a retained time set. The
pointwise velocity bound is a uniform majorant for the compact radial integral. -/
theorem continuousOn_centeredPicardStep (s : ℝ) (z : EuclideanSpace ℝ ι)
    (P : ℂ → EuclideanSpace ℂ ι) (T : Set ℂ) (hP : ContinuousOn P T)
    (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hD : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re ∧
      channelComplexTiltPartition prior s z (t,P t) ≠ 0)
    {A : ℝ} (hB : ∀ t ∈ T, ‖centeredVelocity prior s z (t,P t)‖ ≤ A) :
    ContinuousOn (centeredPicardStep prior s z P) T := by
  intro t ht
  unfold centeredPicardStep
  apply continuousWithinAt_id.smul
  apply intervalIntegral.continuousWithinAt_of_dominated_interval
    (μ := volume) (bound := fun _ : ℝ => A)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (intervalIntegrable_centeredPicardIntegrand prior s z P u T hP (hR u hu)
      (fun r hr => hD _ (hR u hu r hr))).aestronglyMeasurable_restrict_uIoc
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact ae_of_all _ fun r hr => by
      rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
      exact hB _ (hR u hu r ⟨hr.1.le, hr.2⟩)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun r hr => ?_
    rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hr
    let v := fun u : ℂ => (r:ℂ)*u
    have hv : Continuous v := continuous_const.mul continuous_id
    have hmap : MapsTo v T T := fun u hu => hR u hu r ⟨hr.1.le, hr.2⟩
    have hpath : ContinuousWithinAt (fun u => (v u,P (v u))) T t :=
      hv.continuousWithinAt.prodMk ((hP _ (hmap ht)).comp (f := v) hv.continuousWithinAt hmap)
    let g := fun u : ℂ => (v u,P (v u))
    have ho : ContinuousAt (centeredVelocity prior s z) (g t) :=
      (differentiableAt_centeredVelocity prior s z (hD _ (hmap ht)).1 (hD _ (hmap ht)).2).continuousAt
    exact ho.comp_continuousWithinAt (f := g) hpath

/-- Continuity of every iterate through one past the retained prefix,
without assuming continuity or integrability of the iterates separately. -/
theorem continuousOn_centeredPicardIterate_retained (s : ℝ) (z : EuclideanSpace ℝ ι)
    (T : Set ℂ) (p ℓ R : ℝ) (N : ℕ)
    (hR : ∀ t ∈ T, ∀ r ∈ Icc (0:ℝ) 1, (r:ℂ)*t ∈ T)
    (hT : ∀ t ∈ T, 0 < ((Complex.exp t)^2).re)
    (hS : ∀ n ≤ N, ∀ t ∈ T, centeredPicardIterate prior s z n t ∈
      centeredPicardSlice prior s z t p ℓ R)
    {A : ℝ} (hB : ∀ t ∈ T, ∀ Δ ∈ centeredPicardSlice prior s z t p ℓ R,
      channelComplexTiltPartition prior s z (t,Δ) ≠ 0 ∧
      ‖centeredVelocity prior s z (t,Δ)‖ ≤ A) :
    ∀ n ≤ N+1, ContinuousOn (centeredPicardIterate prior s z n) T := by
  intro n
  induction n with
  | zero =>
    intro _
    exact continuousOn_const
  | succ n ih =>
    intro hn
    have hN : n ≤ N := Nat.le_of_succ_le_succ hn
    change ContinuousOn (centeredPicardStep prior s z (centeredPicardIterate prior s z n)) T
    exact continuousOn_centeredPicardStep prior s z _ T (ih (by omega)) hR
      (fun t ht => ⟨hT t ht,(hB t ht _ (hS n hN t ht)).1⟩)
      (fun t ht => (hB t ht _ (hS n hN t ht)).2)

end SqrtDiffusion.Predictor.NovemberCausal
