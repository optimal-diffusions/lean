import SqrtDiffusion.Channel.PosteriorCurveDerivative
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! All finite smoothness orders of genuine Gaussian-weighted polynomial
observables. Gaussian damping supplies every weighted moment; no prior higher
moment or regularity assumption enters. -/
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace ContDiff
namespace SqrtDiffusion.Channel
variable {ι : Type*} [Fintype ι]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma coordinate_smul_polynomial_bound {f : EuclideanSpace ℝ ι → F} {K : ℝ}
    (_hK : 0≤K) (n : ℕ) (hb : ∀ x,‖f x‖≤K*‖x‖^n) (i : ι) (x : EuclideanSpace ℝ ι) :
    ‖(x i) • f x‖≤K*‖x‖^(n+1) := by
  rw [norm_smul]
  calc _≤‖x‖*(K*‖x‖^n) := mul_le_mul (PiLp.norm_apply_le x i) (hb x) (norm_nonneg _) (norm_nonneg _)
    _=_ := by rw [pow_succ];ring

omit [CompleteSpace F] in
private lemma normSq_smul_polynomial_bound {f : EuclideanSpace ℝ ι → F} {K : ℝ}
    (_hK : 0≤K) (n : ℕ) (hb : ∀ x,‖f x‖≤K*‖x‖^n) (x : EuclideanSpace ℝ ι) :
    ‖(‖x‖^2) • f x‖≤K*‖x‖^(n+2) := by
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
  calc _≤‖x‖^2*(K*‖x‖^n) := mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _)
    _=_ := by rw [pow_add];ring

/-- The actual joint derivative, expanded into genuine higher polynomial moments. -/
theorem fderiv_weighted_polynomial_apply
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    (q : ℝ × EuclideanSpace ℝ ι) (hq : 0<q.1)
    {f : EuclideanSpace ℝ ι → F} (hf : Continuous f) (K : ℝ) (hK : 0≤K) (n : ℕ)
    (hb : ∀ x,‖f x‖≤K*‖x‖^n) (d : ℝ × EuclideanSpace ℝ ι) :
    fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ ι => ∫ x,quadraticWeight p.1 p.2 x • f x ∂μ) q d=
      (-inner ℝ q.2 d.2) • (∫ x,quadraticWeight q.1 q.2 x • f x ∂μ)+
      (∑ i : ι,(q.1*(d.2 i)+d.1*(q.2 i)) •
        (∫ x,quadraticWeight q.1 q.2 x • ((x i) • f x) ∂μ))-
      (q.1*d.1) • (∫ x,quadraticWeight q.1 q.2 x • ((‖x‖^2) • f x) ∂μ) := by
  classical
  have hI := integrable_weighted_polynomial μ q.1 hq q.2 hf K hK n hb
  have hXi (i : ι) := integrable_weighted_polynomial μ q.1 hq q.2
    (f := fun x => (x i) • f x) (by fun_prop) K hK (n+1) (coordinate_smul_polynomial_bound hK n hb i)
  have hX2 := integrable_weighted_polynomial μ q.1 hq q.2
    (f := fun x => ‖x‖^2 • f x) (by fun_prop) K hK (n+2) (normSq_smul_polynomial_bound hK n hb)
  rw [(hasFDerivAt_integral_weighted_polynomial_joint μ q hq hf K hK n hb).fderiv,
    ContinuousLinearMap.integral_apply (integrable_weighted_polynomial_joint_derivative μ q hq hf K hK n hb)]
  have hp (x : EuclideanSpace ℝ ι) :
      -inner ℝ (q.2-q.1 • x) (d.2-d.1 • x)=
        -inner ℝ q.2 d.2+(∑ i : ι,(q.1*(d.2 i)+d.1*(q.2 i))*(x i))-(q.1*d.1)*‖x‖^2 := by
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      conj_trivial,real_inner_self_eq_norm_sq]
    have h1 : inner ℝ x d.2=∑ i : ι,(x i)*(d.2 i) := by
      simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
      congr 1
      funext i
      ring
    have h2 : inner ℝ q.2 x=∑ i : ι,(q.2 i)*(x i) := by
      simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial]
      congr 1
      funext i
      ring
    rw [h1,h2]
    simp only [add_mul,Finset.sum_add_distrib]
    have hs1 : (∑ i : ι,q.1*(d.2 i)*(x i))=q.1*(∑ i : ι,(x i)*(d.2 i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hs2 : (∑ i : ι,d.1*(q.2 i)*(x i))=d.1*(∑ i : ι,(q.2 i)*(x i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hs1,hs2]
    ring
  calc
    _=∫ x,(-inner ℝ q.2 d.2) • (quadraticWeight q.1 q.2 x • f x)+
      (∑ i : ι,(q.1*(d.2 i)+d.1*(q.2 i)) • (quadraticWeight q.1 q.2 x • ((x i) • f x)))-
      (q.1*d.1) • (quadraticWeight q.1 q.2 x • ((‖x‖^2) • f x)) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.comp_apply,smul_apply,
        innerSL_apply_apply,channelResidualDerivative_apply,smul_eq_mul]
      simp only [smul_smul]
      rw [←Finset.sum_smul,←add_smul,←sub_smul]
      congr 1
      calc -quadraticWeight q.1 q.2 x*inner ℝ (q.2-q.1 • x) (d.2-d.1 • x)=
          quadraticWeight q.1 q.2 x*(-inner ℝ (q.2-q.1 • x) (d.2-d.1 • x)) := by ring
        _=_ := by
          rw [hp,mul_sub,mul_add,Finset.mul_sum]
          congr 1
          · congr 1
            · ring
            · apply Finset.sum_congr rfl
              intro i _
              ring
          · ring
    _=_ := by
      have hsum : Integrable (fun x => ∑ i : ι,(q.1*(d.2 i)+d.1*(q.2 i)) •
          (quadraticWeight q.1 q.2 x • ((x i) • f x))) μ :=
        integrable_finsetSum Finset.univ (fun i _ => (hXi i).smul (q.1*(d.2 i)+d.1*(q.2 i)))
      rw [integral_sub
        (f := fun x => (-inner ℝ q.2 d.2) • (quadraticWeight q.1 q.2 x • f x)+
          ∑ i : ι,(q.1*(d.2 i)+d.1*(q.2 i)) • (quadraticWeight q.1 q.2 x • ((x i) • f x)))
        (g := fun x => (q.1*d.1) • (quadraticWeight q.1 q.2 x • ((‖x‖^2) • f x)))
        ((hI.smul (-inner ℝ q.2 d.2)).add hsum) (hX2.smul (q.1*d.1)),
        integral_add (f := fun x => (-inner ℝ q.2 d.2) • (quadraticWeight q.1 q.2 x • f x))
          (g := fun x => ∑ i : ι,(q.1*(d.2 i)+d.1*(q.2 i)) • (quadraticWeight q.1 q.2 x • ((x i) • f x)))
          (hI.smul (-inner ℝ q.2 d.2)) hsum,
        integral_finsetSum Finset.univ
          (f := fun i x => (q.1*(d.2 i)+d.1*(q.2 i)) • (quadraticWeight q.1 q.2 x • ((x i) • f x)))
          (fun i _ => (hXi i).smul (q.1*(d.2 i)+d.1*(q.2 i)))]
      simp only [integral_smul]

/-- Every finite joint smoothness order holds simultaneously for all continuous
polynomially bounded observables under an arbitrary finite prior measure. -/
theorem contDiffOn_integral_weighted_polynomial_joint
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ ι → F} (hf : Continuous f) (K : ℝ) (hK : 0≤K) (n : ℕ)
    (hb : ∀ x,‖f x‖≤K*‖x‖^n) (order : ℕ) :
    ContDiffOn ℝ order (fun p : ℝ × EuclideanSpace ℝ ι =>
      ∫ x,quadraticWeight p.1 p.2 x • f x ∂μ) {p | 0<p.1} := by
  classical
  have hopen : IsOpen {p : ℝ × EuclideanSpace ℝ ι | 0<p.1} := isOpen_lt continuous_const continuous_fst
  induction order generalizing f K n with
  | zero =>
    apply contDiffOn_zero.mpr
    intro q hq
    exact (hasFDerivAt_integral_weighted_polynomial_joint μ q hq hf K hK n hb).continuousAt.continuousWithinAt
  | succ order ih =>
    rw [Nat.cast_add,Nat.cast_one]
    apply contDiffOn_succ_of_fderiv_apply
    · intro q hq
      exact (hasFDerivAt_integral_weighted_polynomial_joint μ q hq hf K hK n hb).differentiableAt.differentiableWithinAt
    · intro hn
      simp at hn
    · intro d
      have hbase := ih hf K hK n hb
      have hcoord (i : ι) := ih (f := fun x => (x i) • f x) (by fun_prop) K hK (n+1)
        (coordinate_smul_polynomial_bound hK n hb i)
      have hsq := ih (f := fun x => ‖x‖^2 • f x) (by fun_prop) K hK (n+2)
        (normSq_smul_polynomial_bound hK n hb)
      have hc0 : ContDiffOn ℝ order (fun p : ℝ × EuclideanSpace ℝ ι => -inner ℝ p.2 d.2) {p | 0<p.1} :=
        ((ContDiff.inner ℝ contDiff_snd contDiff_const).neg).contDiffOn
      have hci (i : ι) : ContDiffOn ℝ order
          (fun p : ℝ × EuclideanSpace ℝ ι => p.1*(d.2 i)+d.1*(p.2 i)) {p | 0<p.1} := by
        exact ((contDiff_fst.mul contDiff_const).add
          (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd))).contDiffOn
      have hc2 : ContDiffOn ℝ order (fun p : ℝ × EuclideanSpace ℝ ι => p.1*d.1) {p | 0<p.1} := by fun_prop
      apply (((hc0.smul hbase).add (ContDiffOn.sum (fun i _ => (hci i).smul (hcoord i)))).sub (hc2.smul hsq)).congr
      intro q hq
      rw [fderivWithin_of_isOpen hopen hq]
      exact fderiv_weighted_polynomial_apply μ q hq hf K hK n hb d

/-- Genuine joint C-infinity, obtained from all finite orders. -/
theorem contDiffOn_integral_weighted_polynomial_joint_infty
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ ι → F} (hf : Continuous f) (K : ℝ) (hK : 0≤K) (n : ℕ)
    (hb : ∀ x,‖f x‖≤K*‖x‖^n) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι =>
      ∫ x,quadraticWeight p.1 p.2 x • f x ∂μ) {p | 0<p.1} :=
  contDiffOn_infty.mpr (fun order => contDiffOn_integral_weighted_polynomial_joint μ hf K hK n hb order)

/-- The actual normalized posterior mean is jointly smooth in all real times
and observations. Gaussian damping removes any higher prior moment requirement. -/
theorem contDiff_posteriorMean_joint (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior] :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => posteriorMean prior p.1 p.2) := by
  have henc : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => (Real.exp p.1,p.2)) := by fun_prop
  have hn := (contDiffOn_integral_weighted_polynomial_joint_infty prior
    (f := fun _ => (1 : ℝ)) continuous_const 1 (by norm_num) 0 (by intro x;simp)).comp_contDiff
      henc (fun p => Real.exp_pos p.1)
  have hn' : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ ι => normalizer prior p.1 p.2) := by
    simpa only [Function.comp_def,normalizer,quadraticNormalizer,smul_eq_mul,mul_one] using hn
  have hm := (contDiffOn_integral_weighted_polynomial_joint_infty prior
    (f := id) continuous_id 1 (by norm_num) 1 (by intro x;simp)).comp_contDiff
      henc (fun p => Real.exp_pos p.1)
  have hraw := (contDiff_fst.exp).smul ((hn'.inv (fun p => (normalizer_pos prior p.1 p.2).ne')).smul hm)
  convert hraw using 1
  funext p
  rw [posteriorMean_eq_smul_integral,posterior_integral_eq_normalized]
  rfl

end SqrtDiffusion.Channel
