import SqrtDiffusion.CurrentMatching.DDPM.ClockedPrimitive
import SqrtDiffusion.CurrentMatching.DDPM.PhysicalDrift

/-! The literal variance-exploding original DDPM equation becomes the
strength-one normalized reverse SDE. Every ordinary drift term is derived. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SqrtDiffusion.CurrentMatching.DDPM
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι

theorem continuous_ddpmObservationNode (hab : a≤b) : Continuous (ddpmObservationNode hab) := by
  apply Continuous.subtype_mk
  exact (continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_ddpmClock a u).continuousAt)).comp continuous_subtype_val

def normalizedDDPMPath (hab : a≤b) (X : VectorPath 0 (ddpmClock a b) ι) : VectorPath a b ι:=
  ⟨fun u => Real.exp (u:ℝ) • X (ddpmObservationNode hab u),
    (Real.continuous_exp.comp continuous_subtype_val).smul (X.continuous.comp (continuous_ddpmObservationNode hab))⟩

variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]

theorem original_ddpm_time_change (hp : MemLp id 2 prior) (hab : a≤b)
    (x : E) (W X : VectorPath 0 (ddpmClock a b) ι)
    (hOriginal : ∀ t : Icc (0:ℝ) (ddpmClock a b),
      X t=x+W t-W ⟨0,le_rfl,ddpmClock_nonneg hab⟩+
        ∫ r in (0:ℝ)..(t:ℝ),ddpmDrift prior a r (forcingExtension (ddpmClock_nonneg hab) X r)) :
    ∀ u : Icc a b,normalizedDDPMPath hab X u=Real.exp a • x+Real.sqrt 2 • ddpmBrownianPath hab W u+
      ∫ v in a..(u:ℝ),(2:ℝ) • posteriorMean prior v (forcingExtension hab (normalizedDDPMPath hab X) v)-
        forcingExtension hab (normalizedDDPMPath hab X) v := by
  let g:=ddpmPanelDrift prior hab X
  have hg : Continuous g:=continuous_ddpmPanelDrift prior hp hab X
  have hPanel (t : Icc (0:ℝ) (ddpmClock a b)) :
      (∫ r in (0:ℝ)..(t:ℝ),g r)=
        ∫ r in (0:ℝ)..(t:ℝ),ddpmDrift prior a r (forcingExtension (ddpmClock_nonneg hab) X r) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.property.1] at hr
    exact ddpmPanelDrift_of_mem prior hab X ⟨hr.1,hr.2.trans t.property.2⟩
  have hState (u : Icc a b) :
      clockedPrimitiveState hab x W g u=normalizedDDPMPath hab X u := by
    unfold clockedPrimitiveState
    rw [physicalSignal_of_mem hab W u,physicalSignal_initial hab W]
    have hPanelu:=hPanel (ddpmObservationNode hab u)
    change (∫ r in (0:ℝ)..ddpmClock a u,g r)=_ at hPanelu
    rw [hPanelu]
    change Real.exp (u:ℝ) • (x+W (ddpmObservationNode hab u)-W _+_) =
      Real.exp (u:ℝ) • X (ddpmObservationNode hab u)
    rw [← hOriginal (ddpmObservationNode hab u)]
  intro u
  have H:=clockedPrimitive_equation hab x W g hg u
  have hInt : (∫ v in a..(u:ℝ),clockedPrimitiveState hab x W g v+(2*Real.exp (-v)) • g (ddpmClock a v))=
      ∫ v in a..(u:ℝ),(2:ℝ) • posteriorMean prior v (forcingExtension hab (normalizedDDPMPath hab X) v)-
        forcingExtension hab (normalizedDDPMPath hab X) v := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le u.property.1] at hv
    have hv' : v∈Icc a b:=⟨hv.1,hv.2.trans u.property.2⟩
    let q : Icc a b:=⟨v,hv'⟩
    change clockedPrimitiveState hab x W g v+(2*Real.exp (-v)) • g (ddpmClock a v)=
      (2:ℝ) • posteriorMean prior v (forcingExtension hab (normalizedDDPMPath hab X) v)-
        forcingExtension hab (normalizedDDPMPath hab X) v
    rw [hState q,forcingExtension_of_mem hab (normalizedDDPMPath hab X) hv']
    have hgAt : g (ddpmClock a v)=ddpmDrift prior a (ddpmClock a v) (X (ddpmObservationNode hab q)) := by
      change ddpmPanelDrift prior hab X (ddpmClock a v)=_
      have hmem : ddpmClock a v∈Icc (0:ℝ) (ddpmClock a b):=(ddpmObservationNode hab q).property
      rw [ddpmPanelDrift_of_mem prior hab X hmem,
        forcingExtension_of_mem (ddpmClock_nonneg hab) X hmem]
      rfl
    rw [hgAt,ddpmDrift_normalized]
    simp only [two_nsmul]
    change normalizedDDPMPath hab X q+
      ((posteriorMean prior v (normalizedDDPMPath hab X q)-normalizedDDPMPath hab X q)+
      (posteriorMean prior v (normalizedDDPMPath hab X q)-normalizedDDPMPath hab X q))=_
    module
  rw [hState u,hInt] at H
  exact H

end SqrtDiffusion.CurrentMatching.DDPM
