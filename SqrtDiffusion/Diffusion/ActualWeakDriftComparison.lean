import SqrtDiffusion.Diffusion.CanonicalLocalWeakLaw
import SqrtDiffusion.Diffusion.WeakDriftEnergy

/-! Original arbitrary weak-solution drift comparison for the frozen manuscript.
Every local law, stopping agreement, physical pushforward and energy conversion
is derived from the original source hypotheses. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory InformationTheory Set Brownian Filter ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General
open scoped ENNReal

variable {ι Ω Ξ : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable {h eta : ℝ} {hh : 0≤h} {x : EuclideanSpace ℝ ι}
variable {f g : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
variable {F : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ω)}
variable {G : Filtration (Icc (0 : ℝ) h) (inferInstance : MeasurableSpace Ξ)}
variable {Q : Measure Ω} {R : Measure Ξ}
variable {B X : Ω → VectorPath 0 h ι} {C Y : Ξ → VectorPath 0 h ι}

/-- Actual physical weak-solution laws satisfy drift comparison in the source
KL direction with the literal physical energy and coefficient 1/(4 eta).
The extended-valued result requires no global Novikov or energy assumption. -/
theorem drift_comparison_weak_solutions
    (heta : 0<eta)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G R C Y) :
    klDiv (Q.map X) (R.map Y) ≤
      ENNReal.ofReal (1/(4*eta)) * ∫⁻ w,pathDriftEnergy f g w ∂(Q.map X) := by
  let Qc := Q.map (fun omega => ((),normalizedWeakSolutionPath eta x X omega))
  let Rc := R.map (fun omega => ((),normalizedWeakSolutionPath eta x Y omega))
  let ThetaF := canonicalDriftCoefficient (h := h) eta x f
  let ThetaG := canonicalDriftCoefficient (h := h) eta x g
  let Phi := fun omega : Unit × VectorPath 0 h ι => canonicalStatePath eta x omega.2
  have hPhi : Measurable Phi := measurable_const.add (measurable_snd.const_smul (Real.sqrt (2*eta)))
  have hQmap : Qc.map Phi=Q.map X := by
    rw [Measure.map_map hPhi (measurable_const.prodMk hsolF.measurable_normalizedPath)]
    congr 1
    funext omega
    exact canonicalStatePath_normalized eta heta x X omega
  have hRmap : Rc.map Phi=R.map Y := by
    rw [Measure.map_map hPhi (measurable_const.prodMk hsolG.measurable_normalizedPath)]
    congr 1
    funext omega
    exact canonicalStatePath_normalized eta heta x Y omega
  let : IsProbabilityMeasure Qc := (hsolF.canonical_filteredBrownian hh eta heta x f hfm hf).probability
  let : IsProbabilityMeasure Rc := (hsolG.canonical_filteredBrownian hh eta heta x g hgm hg).probability
  have hcomp := drift_comparison_general_map hh (Measure.dirac ()) Phi hPhi
    (fun n : ℕ => isStoppingTime_canonicalSpatialExit hh (by positivity : 0<(n : ℝ)+1))
    (isProgressive_canonicalDriftCoefficient hh eta x f hfm)
    (isProgressive_canonicalDriftCoefficient hh eta x g hgm)
    (canonicalDriftLocalBound hh eta heta x f hf) (canonicalDriftLocalBound hh eta heta x g hg)
    Qc Rc (hsolF.isLocalSolutionLaw heta hfm hf) (hsolG.isLocalSolutionLaw heta hgm hg)
  rw [hQmap,hRmap] at hcomp
  have hs : (Real.sqrt (2*eta))^2=2*eta := Real.sq_sqrt (by positivity)
  have hpoint (omega : Unit × VectorPath 0 h ι) (u : ℝ) :
      ENNReal.ofReal (‖intervalZero (fun t omega => ThetaF t omega-ThetaG t omega) u omega‖^2) =
        ENNReal.ofReal (1/(2*eta)) * ENNReal.ofReal
          (‖intervalZero (fun (t : Icc (0 : ℝ) h) (z : VectorPath 0 h ι) => f t (z t)-g t (z t)) u (Phi omega)‖^2) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    by_cases hu : u∈Icc (0 : ℝ) h
    · simp only [intervalZero,hu,dite_true,ThetaF,ThetaG,canonicalDriftCoefficient,Phi,
        ← smul_sub,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),mul_pow,inv_pow,hs]
      ring
    · simp only [intervalZero,hu,dite_false,norm_zero,zero_pow (by decide : 2≠0),mul_zero]
  have hint (omega : Unit × VectorPath 0 h ι) :
      (∫⁻ u in Icc (0 : ℝ) h,ENNReal.ofReal
        (‖intervalZero (fun t omega => ThetaF t omega-ThetaG t omega) u omega‖^2)) =
      ENNReal.ofReal (1/(2*eta))*pathDriftEnergy f g (Phi omega) := by
    simp_rw [hpoint omega]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hscale : ENNReal.ofReal (1/2) * (∫⁻ omega : Unit × VectorPath 0 h ι,
      (∫⁻ u in Icc (0 : ℝ) h,ENNReal.ofReal
        (‖intervalZero (fun t omega => ThetaF t omega-ThetaG t omega) u omega‖^2)) ∂Qc) =
      ENNReal.ofReal (1/(4*eta))*∫⁻ omega,pathDriftEnergy f g (Phi omega) ∂Qc := by
    simp_rw [hint]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 2
    field_simp
    ring
  have hpush : (∫⁻ omega,pathDriftEnergy f g (Phi omega) ∂Qc) =
      ∫⁻ w,pathDriftEnergy f g w ∂(Q.map X) := by
    rw [← hQmap,lintegral_map (measurable_pathDriftEnergy f g hfm hgm) hPhi]
  exact hcomp.trans_eq (hscale.trans (congrArg (fun z => ENNReal.ofReal (1/(4*eta))*z) hpush))

/-- The literal finite-energy manuscript statement: only the original physical
energy under P_f is assumed integrable. No energy under P_g is supplied. -/
theorem drift_comparison_weak_solutions_finite_energy
    (heta : 0<eta)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : IsLocallyBoundedDrift h f) (hg : IsLocallyBoundedDrift h g)
    (hsolF : IsWeakAdditiveSolution hh eta x f F Q B X)
    (hsolG : IsWeakAdditiveSolution hh eta x g G R C Y)
    (henergy : Integrable (pathDriftEnergyReal (h := h) f g) (Q.map X)) :
    klDiv (Q.map X) (R.map Y) ≤
      ENNReal.ofReal ((1/(4*eta)) * ∫ w,pathDriftEnergyReal f g w ∂(Q.map X)) := by
  have he : (∫⁻ w,pathDriftEnergy f g w ∂(Q.map X)) =
      ENNReal.ofReal (∫ w,pathDriftEnergyReal f g w ∂(Q.map X)) := by
    calc
      _ = ∫⁻ w,ENNReal.ofReal (pathDriftEnergyReal f g w) ∂(Q.map X) :=
        lintegral_congr fun w => (ofReal_pathDriftEnergyReal f g hfm hgm hf hg w).symm
      _ = _ := (ofReal_integral_eq_lintegral_ofReal henergy
        (Eventually.of_forall (pathDriftEnergyReal_nonneg f g))).symm
  have hc := drift_comparison_weak_solutions heta hfm hgm hf hg hsolF hsolG
  rw [he,← ENNReal.ofReal_mul (by positivity)] at hc
  exact hc

end SqrtDiffusion.Diffusion
