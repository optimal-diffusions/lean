import SqrtDiffusion.CurrentMatching.Auxiliary.BoundedAccuracy

/-! Physical-ball truncation preserves every original drift value strictly
inside the ball. Uniform bounds are independent of the labelled start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.Algorithm SqrtDiffusion.Algorithm.V3General
variable {L : Type*} [MeasurableSpace L] {d : ℕ} {h : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def ballTruncate (f : L → ℝ → E → E) (R : ℝ) (l : L) (u : ℝ) (y : E) : E :=
  if ‖y‖<R then f l u y else 0

theorem measurable_ballTruncate (f : L → ℝ → E → E) (R : ℝ)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2)) :
    Measurable (fun p : (L × Icc (0:ℝ) h) × E => ballTruncate f R p.1.1 p.1.2 p.2) :=
  hf.ite (measurableSet_lt measurable_snd.norm measurable_const) measurable_const

omit [MeasurableSpace L] in
theorem ballTruncate_bound (f : L → ℝ → E → E) (R beta : ℝ) (hbeta : 0≤beta)
    (hb : ∀ l (t : Icc (0:ℝ) h) y,‖y‖≤R → ‖f l t y‖≤beta) :
    ∀ l (t : Icc (0:ℝ) h) y,‖ballTruncate f R l t y‖≤beta := by
  intro l t y
  unfold ballTruncate
  split_ifs with hy
  · exact hb l t y hy.le
  · simpa only [norm_zero] using hbeta

theorem locallyBounded_of_bound (f : ℝ → E → E) (beta : ℝ) (hbeta : 0≤beta)
    (hb : ∀ (t : Icc (0:ℝ) h) y,‖f t y‖≤beta) : IsLocallyBoundedDrift h f := by
  intro p
  exact ⟨univ,isOpen_univ,mem_univ _,beta,hbeta,fun q _ => hb q.1 q.2⟩

omit [MeasurableSpace L] in
theorem locallyBounded_of_uniform_balls (f : L → ℝ → E → E)
    (hb : ∀ R : ℝ,0<R → ∃ beta : ℝ,0≤beta ∧
      ∀ l (t : Icc (0:ℝ) h) y,‖y‖≤R → ‖f l t y‖≤beta) (l : L) :
    IsLocallyBoundedDrift h (f l) := by
  intro p
  let R:=‖p.2‖+1
  obtain ⟨beta,hbeta,hbound⟩:=hb R (by dsimp [R]; positivity)
  refine ⟨{q | ‖q.2‖<R},isOpen_lt continuous_snd.norm continuous_const,?_,beta,hbeta,?_⟩
  · dsimp [R]
    linarith
  · intro q hq
    exact hbound l q.1 q.2 hq.le

theorem bounded_weak_exists (hh : 0≤h) {eta beta : ℝ} (heta : 0<eta) (hbeta : 0≤beta)
    (x : E) (f : ℝ → E → E)
    (hf : Measurable (fun p : Icc (0:ℝ) h × E => f p.1 p.2))
    (hb : ∀ (t : Icc (0:ℝ) h) y,‖f t y‖≤beta) :
    ∃ Q : Measure (Unit × VectorPath 0 h (Fin d)),
      ∃ B X : Unit × VectorPath 0 h (Fin d) → VectorPath 0 h (Fin d),
      IsWeakAdditiveSolution hh eta x f (brownianHistoryFiltration (H:=Unit) hh) Q B X := by
  have hAC : AbsolutelyContinuousOnInterval (fun _ : ℝ => x) 0 h:=
    (LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval
  have H:=isWeakAdditiveSolution_intervalACPhysState_zero hh eta beta heta hbeta (fun _ => x) hAC f hf hb
  dsimp only at H
  rw [intervalACReferenceDrift_const] at H
  exact ⟨_,_,_,H⟩

end SqrtDiffusion.CurrentMatching.Auxiliary
