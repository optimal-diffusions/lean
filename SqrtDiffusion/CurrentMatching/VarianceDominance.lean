import SqrtDiffusion.CurrentMatching.VariancePolynomial

/-! A quantified form of dominance over every fixed multiple of the
critical-window scale when log(1/delta) dominates sqrt(d log d). -/
noncomputable section
open MeasureTheory ProbabilityTheory SqrtDiffusion Real Set
open scoped ENNReal
namespace SqrtDiffusion.CurrentMatching.VariancePreprocessing
open DiffusionLower DiffusionLower.CurrentManuscript Preprocessing

theorem critical_window_dominance {d : ℕ} (hd : 3≤d) {a δ m : ℝ}
    (ha : 0<a) (hm : 0≤m)
    (hScale : (480*polyV a*m/sqrt a)*sqrt ((d:ℝ)*log (d:ℝ))≤log (1/δ)) :
    m*sqrt ((d:ℝ)/log (exp 1/((d:ℝ)^(-a)))) ≤
      log (1/δ)/(480*polyV a*log (d:ℝ)) := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast (show 0<d by omega)
  have hdR := Nat.cast_nonneg (α:=ℝ) d
  have hL := log_dimension_ge_one hd
  have hL0 : 0<log (d:ℝ) := by linarith
  have hV := (poly_constants_pos ha).2.2
  have he : 0<(d:ℝ)^(-a) := rpow_pos_of_pos hd0 _
  have hLog : log (exp 1/((d:ℝ)^(-a)))=1+a*log (d:ℝ) := by
    rw [log_div (exp_pos 1).ne' he.ne',log_exp,log_rpow hd0]
    ring
  have hden : 0<a*log (d:ℝ) := mul_pos ha hL0
  have hcrit : sqrt ((d:ℝ)/log (exp 1/((d:ℝ)^(-a)))) ≤
      sqrt ((d:ℝ)/(a*log (d:ℝ))) := by
    rw [hLog]
    exact sqrt_le_sqrt (div_le_div_of_nonneg_left hdR hden (by linarith))
  have hId : sqrt ((d:ℝ)/(a*log (d:ℝ)))*(sqrt a*log (d:ℝ)) = sqrt ((d:ℝ)*log (d:ℝ)) := by
    apply (sq_eq_sq₀ (by positivity) (sqrt_nonneg _)).1
    rw [mul_pow,mul_pow,sq_sqrt (div_nonneg hdR hden.le),sq_sqrt ha.le,
      sq_sqrt (mul_nonneg hdR hL0.le)]
    field_simp
  have hR : m*sqrt ((d:ℝ)/(a*log (d:ℝ))) ≤ log (1/δ)/(480*polyV a*log (d:ℝ)) := by
    apply (le_div_iff₀ (by positivity : 0<480*polyV a*log (d:ℝ))).2
    rw [← hId] at hScale
    have heq : (480*polyV a*m/sqrt a)*
        (sqrt ((d:ℝ)/(a*log (d:ℝ)))*(sqrt a*log (d:ℝ))) =
        (m*sqrt ((d:ℝ)/(a*log (d:ℝ))))*(480*polyV a*log (d:ℝ)) := by
      field_simp [(sqrt_pos.mpr ha).ne']
    rwa [heq] at hScale
  exact (mul_le_mul_of_nonneg_left hcrit hm).trans hR

theorem polynomial_variance_dominates_window {d N : ℕ} (hd : 3≤d) {a δ m : ℝ}
    (ha : 0<a) (hδ : 0<δ) (hδ1 : δ≤1) (hm : 0≤m)
    (hScale : 4*polyU a*log (d:ℝ)≤log (1/δ))
    (hDom : (480*polyV a*m/sqrt a)*sqrt ((d:ℝ)*log (d:ℝ))≤log (1/δ))
    (hData : 2*(N:ℝ)≤(1/4:ℝ)*(2:ℝ)^(d-1))
    (A : PublicTwoStage d N) (S : Set (Input d d δ ((d:ℝ)^(-a))))
    (hClass : allTimePointwiseClass d d δ ((d:ℝ)^(-a)) ⊆ S)
    (hTerm : ∀ I∈S, publicTerminates A I)
    (hRisk : ∀ I∈S, publicConditionalLoss false A I≤(1:ℝ)/100) :
    ENNReal.ofReal (m*sqrt ((d:ℝ)/log (exp 1/((d:ℝ)^(-a)))))≤publicFreshCountOn A S :=
  (ENNReal.ofReal_le_ofReal (critical_window_dominance hd ha hm hDom)).trans
    (polynomial_variance_lower hd ha hδ hδ1 hScale hData A S hClass hTerm hRisk)

end SqrtDiffusion.CurrentMatching.VariancePreprocessing
