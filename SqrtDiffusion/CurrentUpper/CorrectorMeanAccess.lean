import SqrtDiffusion.CurrentUpper.CorrectorReferenceMean
import SqrtDiffusion.CurrentUpper.CorrectorPhysicalLaw

/-! The physical program uses exactly the Gaussian mean of the actual
reference, regardless of the particular Borel forcing representative. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set
open SqrtDiffusion.Simulation SqrtDiffusion.Simulation.PhysicalTime SqrtDiffusion.Simulation.OneCoin
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Corrector.November

theorem parametrix_sourceGuide_eq_affineMean {d : ℕ} {h eta C : ℝ}
    (hh : 0≤h) (heta : 0<eta) (hC : 0≤C) (z : E d) (force : ℝ → E d)
    (hf : Measurable (fun t : Icc (0:ℝ) h => force t))
    (hbound : ∀ t∈Icc (0:ℝ) h,‖force t‖≤C) (mean : VectorPath 0 h (Fin d))
    (hG : IsWeakAdditiveSolution hh eta z (fun t y => force t-eta • y)
      (brownianHistoryFiltration hh) ((Measure.dirac ()).prod (vectorPathLaw hh (Fin d)))
      Prod.snd (affineReference hh heta.le mean)) :
    EqOn (parametrixSourceGuide eta h z force) (forcingExtension hh mean) (Icc (0:ℝ) h) := by
  intro t ht
  rw [forcingExtension_of_mem hh mean ht]
  have hb:=parametrix_base_mean hh heta hC z force hf hbound hG ⟨t,ht⟩
  have hm:=affineReference_firstMoment hh heta.le mean ⟨t,ht⟩
  exact hb.2.symm.trans hm.2

theorem correctorScoreProgram_for_affine_mean {d n : ℕ} {h eta C : ℝ}
    (hh : 0≤h) (heta : 0<eta) (hC : 0≤C) (s R : ℝ) (z : E d) (force : ℝ → E d)
    (hf : Measurable (fun t : Icc (0:ℝ) h => force t))
    (hbound : ∀ t∈Icc (0:ℝ) h,‖force t‖≤C) (mean : VectorPath 0 h (Fin d))
    (hG : IsWeakAdditiveSolution hh eta z (fun t y => force t-eta • y)
      (brownianHistoryFiltration hh) ((Measure.dirac ()).prod (vectorPathLaw hh (Fin d)))
      Prod.snd (affineReference hh heta.le mean))
    (gamma : ℝ → E d) (hgamma : ∀ t∈Icc (0:ℝ) h,gamma t=forcingExtension hh mean t)
    (seed : Seed d n) :
    correctorScoreProgram d n s eta R h (parametrixSourceGuide eta h z force) force seed=
      correctorScoreProgram d n s eta R h gamma force seed := by
  unfold correctorScoreProgram
  congr 1
  apply parametrixProgram_congr_interval d n eta eta h hh
  intro t ht
  exact (parametrix_sourceGuide_eq_affineMean hh heta hC z force hf hbound mean hG ht).trans (hgamma t ht).symm

end SqrtDiffusion.CurrentUpper
