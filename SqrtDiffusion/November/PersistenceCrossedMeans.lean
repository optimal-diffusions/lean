import SqrtDiffusion.November.PersistencePhysicalPairOdds
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Fubini identity for the difference of two unnormalized posterior means.
Normalizers cross and cancel before any estimate is applied. -/
theorem persistence_crossed_mean_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f g A : Ω→ℂ) (if' : Integrable f μ) (ig : Integrable g μ)
    (ia : Integrable (fun x => A x*f x) μ) (ib : Integrable (fun x => A x*g x) μ) :
    (∫ xy : Ω×Ω,(A xy.1-A xy.2)*(f xy.1*g xy.2-g xy.1*f xy.2) ∂μ.prod μ)=
      2*((∫ x,A x*f x ∂μ)*(∫ x,g x ∂μ)-(∫ x,A x*g x ∂μ)*(∫ x,f x ∂μ)) := by
  let P := fun p : Ω×Ω => (A p.1*f p.1)*g p.2
  let Q := fun p : Ω×Ω => (A p.1*g p.1)*f p.2
  let R := fun p : Ω×Ω => f p.1*(A p.2*g p.2)
  let T := fun p : Ω×Ω => g p.1*(A p.2*f p.2)
  have ip : Integrable P (μ.prod μ) := ia.mul_prod ig
  have iq : Integrable Q (μ.prod μ) := ib.mul_prod if'
  have ir : Integrable R (μ.prod μ) := if'.mul_prod ib
  have it : Integrable T (μ.prod μ) := ig.mul_prod ia
  calc
    _ = ∫ p,(P p-Q p)-(R p-T p) ∂μ.prod μ := by
      apply integral_congr_ae;filter_upwards with p;dsimp [P,Q,R,T];ring
    _ = _ := by
      rw [integral_sub (show Integrable (fun p => P p-Q p) _ from ip.sub iq) (show Integrable (fun p => R p-T p) _ from ir.sub it),integral_sub ip iq,integral_sub ir it]
      rw [show (∫ q,P q ∂μ.prod μ)=_ from integral_prod_mul (fun x => A x*f x) g,
        show (∫ q,Q q ∂μ.prod μ)=_ from integral_prod_mul (fun x => A x*g x) f,
        show (∫ q,R q ∂μ.prod μ)=_ from integral_prod_mul f (fun x => A x*g x),
        show (∫ q,T q ∂μ.prod μ)=_ from integral_prod_mul g (fun x => A x*f x)]
      ring

/-- The two-start integrated comparison for the actual complex Gaussian
posterior rows, with no bounds on the segment between the starts. -/
theorem persistence_crossed_posterior_comparison (π₀ : Measure E) [IsProbabilityMeasure π₀] (s : ℝ) (z w : E)
    (t : ℂ) (d f : E×E) (A : E→ℂ) :
    let P := fun a b x => Complex.exp (persistenceLogDensity π₀ s a t b x)
    let Z := fun a b => ∫ x,P a b x ∂π₀
    let M := fun a b => ∫ x,A x*P a b x ∂π₀
    let shift := fun u : E => Complex.exp t*((⟪z-w,u⟫_ℝ:ℂ)+(Complex.exp t-1)*(⟪posteriorMean π₀ s z-posteriorMean π₀ s w,u⟫_ℝ:ℂ)+
      ((⟪d.1-f.1,u⟫_ℝ:ℂ)+Complex.I*(⟪d.2-f.2,u⟫_ℝ:ℂ)))
    Integrable (P z d) π₀ → Integrable (P w f) π₀ →
    Integrable (fun x => A x*P z d x) π₀ → Integrable (fun x => A x*P w f x) π₀ →
    ‖2*(M z d*Z w f-M w f*Z z d)‖ₑ ≤ ∫⁻ q : E×E,
      ENNReal.ofReal (‖A q.1-A q.2‖*(‖P z d q.1*P w f q.2‖+‖P w f q.1*P z d q.2‖)*
        ‖shift (exp s • q.1-exp s • q.2)‖) ∂π₀.prod π₀ := by
  intro P Z M shift iz iw az aw
  rw [←persistence_crossed_mean_integral π₀ (P z d) (P w f) A iz iw az aw]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply lintegral_mono;intro q
  dsimp only [];rw [←ofReal_norm,norm_mul,mul_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact persistence_pair_density_difference π₀ s z w t d f q.1 q.2
end SqrtDiffusion.November
