import SqrtDiffusion.CurrentMatching.Auxiliary.BoundedKernel
import SqrtDiffusion.CurrentMatching.Auxiliary.Truncation
import SqrtDiffusion.CurrentMatching.Auxiliary.Sections

/-! The exact endpoint law is a Markov kernel at every label. Truncation is in
physical space, with bounds independent of the recorded starting point. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace SqrtDiffusion.CurrentMatching.Auxiliary
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open SqrtDiffusion.CurrentMatching.Stopped
variable {L Ω : Type*} [MeasurableSpace L] [MeasurableSpace Ω] {d : ℕ} {h eta : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_endpointKernel_of_witnesses (hh : 0≤h) (heta : 0<eta)
    (f : L → ℝ → E → E) (start : L → E)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2)) (hx : Measurable start)
    (hb : ∀ R : ℝ,0<R → ∃ beta : ℝ,0≤beta ∧
      ∀ l (t : Icc (0:ℝ) h) y,‖y‖≤R → ‖f l t y‖≤beta)
    (F : L → Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω))
    (Q : L → Measure Ω) (B X : L → Ω → VectorPath 0 h (Fin d))
    (hsol : ∀ l,IsWeakAdditiveSolution hh eta (start l) (f l) (F l) (Q l) (B l) (X l)) :
    ∃ K : Kernel L E,IsMarkovKernel K ∧
      ∀ l,K l=(Q l).map (fun omega => X l omega ⟨h,hh,le_rfl⟩) := by
  classical
  choose beta hbeta hbound using (fun n : ℕ => hb ((n:ℝ)+1) (by positivity))
  let fn : ℕ → L → ℝ → E → E:=fun n => ballTruncate f ((n:ℝ)+1)
  have hfn n : Measurable (fun p : (L × Icc (0:ℝ) h) × E => fn n p.1.1 p.1.2 p.2):=
    measurable_ballTruncate f ((n:ℝ)+1) hf
  have hfnBound n : ∀ l (t : Icc (0:ℝ) h) y,‖fn n l t y‖≤beta n:=
    ballTruncate_bound f ((n:ℝ)+1) (beta n) (hbeta n) (hbound n)
  have hExists (n : ℕ) (l : L) :
      ∃ Q : Measure (Unit × VectorPath 0 h (Fin d)),
      ∃ B X : Unit × VectorPath 0 h (Fin d) → VectorPath 0 h (Fin d),
      IsWeakAdditiveSolution hh eta (start l) (fn n l) (brownianHistoryFiltration (H:=Unit) hh) Q B X := by
    have hfl : Measurable (fun p : Icc (0:ℝ) h × E => fn n l p.1 p.2):=
      measurable_fixedLabel (fun l (t : Icc (0:ℝ) h) y => fn n l t y) (hfn n) l
    exact bounded_weak_exists (d:=d) hh heta (hbeta n) (start l) (fn n l) hfl (hfnBound n l)
  choose Qn Bn Xn hSoln using hExists
  choose Kn hKn hKnLaw using (fun n : ℕ => exists_bounded_endpointKernel hh heta (fn n) start
    (beta n) (hbeta n) (hfn n) hx (hfnBound n)
    (fun _ => brownianHistoryFiltration (H:=Unit) hh) (Qn n) (Bn n) (Xn n) (hSoln n))
  let _ : ∀ n,IsMarkovKernel (Kn n):=hKn
  let P : L → ProbabilityMeasure E:=fun l => weakEndpointLaw (hsol l)
  let e : VectorPath 0 h (Fin d) → E:=fun w => w ⟨h,hh,le_rfl⟩
  have he : Measurable e:=(continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable
  have hTV : ∀ l,Tendsto (fun n => SqrtDiffusion.totalVariationDistance (P l) (Kn n l)) atTop (𝓝 0) := by
    intro l
    have hFroz : ∀ n : ℕ,(weakPathLaw (hsol l)).map (physicalFreeze hh ((n:ℝ)+1))=
        (weakPathLaw (hSoln n l)).map (physicalFreeze hh ((n:ℝ)+1)) := by
      intro n
      apply weak_frozen_laws_eq_of_agree heta (by positivity)
        (hf.comp (show Measurable (fun p : Icc (0:ℝ) h × E => ((l,p.1),p.2)) from
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd))
        (measurable_fixedLabel (fun l (t : Icc (0:ℝ) h) y => fn n l t y) (hfn n) l)
        (locallyBounded_of_uniform_balls f hb l)
        (locallyBounded_of_bound (fn n l) (beta n) (hbeta n) (hfnBound n l))
        (fun t y hy => by simp only [fn,ballTruncate,ite_eq_left hy]) (hsol l) (hSoln n l)
    have H:=tendsto_tv_map_of_local_frozen_eq hh (weakPathLaw (hsol l))
      (fun n => weakPathLaw (hSoln n l)) hFroz e he
    have hKey n : Kn n l=(weakPathLaw (hSoln n l)).map e := by
      rw [hKnLaw]
      exact (weakEndpointLaw_eq (hSoln n l)).symm
    simp_rw [← hKey] at H
    exact H
  let out : Kernel L E:=⟨fun l => (P l : Measure E),measurable_probabilityFamily_of_tv_limit P Kn hTV⟩
  have hMarkov : IsMarkovKernel out:=⟨fun l => (P l).prop⟩
  exact ⟨out,hMarkov,fun l => weakEndpointLaw_eq (hsol l)⟩

theorem exists_endpointKernel (hh : 0≤h) (heta : 0<eta)
    (f : L → ℝ → E → E) (start : L → E)
    (hf : Measurable (fun p : (L × Icc (0:ℝ) h) × E => f p.1.1 p.1.2 p.2)) (hx : Measurable start)
    (hb : ∀ R : ℝ,0<R → ∃ beta : ℝ,0≤beta ∧
      ∀ l (t : Icc (0:ℝ) h) y,‖y‖≤R → ‖f l t y‖≤beta)
    (F : L → Filtration (Icc 0 h) (inferInstance : MeasurableSpace Ω))
    (hExists : ∀ l,∃ Q : Measure Ω,∃ B X : Ω → VectorPath 0 h (Fin d),
      IsWeakAdditiveSolution hh eta (start l) (f l) (F l) Q B X) :
    ∃ K : Kernel L E,IsMarkovKernel K ∧
      ∀ l,∀ (Q : Measure Ω) (B X : Ω → VectorPath 0 h (Fin d)),
      IsWeakAdditiveSolution hh eta (start l) (f l) (F l) Q B X →
      K l=Q.map (fun omega => X omega ⟨h,hh,le_rfl⟩) := by
  classical
  choose Q B X hsol using hExists
  obtain ⟨K,hK,hLaw⟩:=exists_endpointKernel_of_witnesses hh heta f start hf hx hb F Q B X hsol
  refine ⟨K,hK,?_⟩
  intro l Q' B' X' hsol'
  rw [hLaw]
  have H:=congrArg (fun μ : Measure (VectorPath 0 h (Fin d)) =>
      μ.map (fun w => w ⟨h,hh,le_rfl⟩))
    (weak_path_law_unique heta
      (hf.comp (show Measurable (fun p : Icc (0:ℝ) h × E => ((l,p.1),p.2)) from
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      (locallyBounded_of_uniform_balls f hb l) (hsol l) hsol')
  simpa only [Measure.map_map (continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable (hsol l).measurable,
    Measure.map_map (continuous_eval_const (⟨h,hh,le_rfl⟩ : Icc (0:ℝ) h)).measurable hsol'.measurable,Function.comp_def] using H

end SqrtDiffusion.CurrentMatching.Auxiliary
