import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The printed pointwise drift and the two diffusion regimes in G47. -/
noncomputable section
namespace DiffusionLower.CurrentManuscript

theorem occupation_sharp_weighted_drift {η W β rate H F J V A gen : ℝ}
    (hW : 0≤W) (hβ : 0≤β) (hβmax : β≤rate*W)
    (hH : 0≤H) (hF : 0≤F) (hV : V≤H/2)
    (hGen : gen≤-(1-η)*J-η*F^2+63*A) :
    W*gen+V*β*F≤-(1-η)*(W*J)+(1/8-η)*(W*F^2)+63*(W*A)+(rate^2/2)*(W*H^2) := by
  have hCross : V*β*F≤(H/2)*(rate*W)*F :=
    mul_le_mul_of_nonneg_right (mul_le_mul hV hβmax hβ (by positivity)) hF
  have hBase := mul_le_mul_of_nonneg_left hGen hW
  have hSq := mul_nonneg hW (sq_nonneg (F-2*rate*H))
  nlinarith only [hCross,hBase,hSq]

theorem occupation_source_energy_algebra {η E J Y M Hs B rate q D L g I V₀ Vₜ : ℝ}
    (hη : 0≤η) (hη1 : η≤1) (hE : 0≤E) (hJ : 0≤J) (hM : 0≤M) (hHs : 0≤Hs)
    (hB : 0≤B) (hD : 0<D) (hL : 1≤L) (hg : 0≤g) (hI : 0≤I)
    (hSmall : rate*q≤1)
    (drift : Y≤-(1-η)*J+(1/8-η)*E+63*M+(rate^2/2)*Hs)
    (ito : Y=Vₜ-V₀)
    (fisher : η≤1/2 → E/2-B/8≤J)
    (cost : B≤18*rate*q*D*g)
    (moment : M+Hs/D≤L*D*I)
    (boundary : V₀-Vₜ≤2*L*D*g) :
    E≤10000*L*D*(g+(1+rate^2*D)*I) := by
  have hD0 := hD.le
  have hL0 : 0≤L := by linarith
  have hCost : B≤18*D*g := cost.trans (by
    have hh := mul_le_mul_of_nonneg_right hSmall (mul_nonneg hD0 hg)
    nlinarith only [hh])
  have hML : M≤L*D*I := by
    have hh := div_nonneg hHs hD0
    linarith only [moment,hh]
  have hHL : Hs≤L*D^2*I := by
    have hh : Hs/D≤L*D*I := by linarith only [moment,hM]
    have hh' := (div_le_iff₀ hD).1 hh
    nlinarith only [hh']
  have hLDg : 0≤L*D*g := by positivity
  have hBasic : E≤16*L*D*g+B/2+504*M+4*rate^2*Hs := by
    by_cases hHalf : η≤1/2
    · have hF := fisher hHalf
      have hJLoss := mul_le_mul_of_nonneg_right hHalf hJ
      have hEtaE := mul_nonneg hη hE
      nlinarith only [drift,ito,boundary,hF,hJLoss,hEtaE]
    · have hLoss := mul_nonneg (sub_nonneg.2 hη1) hJ
      have hEnergy := mul_le_mul_of_nonneg_right (le_of_not_ge hHalf) hE
      nlinarith only [drift,ito,boundary,hLoss,hEnergy,hB,hM,hLDg,
        mul_nonneg (sq_nonneg rate) hHs]
  have hMomentTerm := mul_le_mul_of_nonneg_left hML (by norm_num : (0:ℝ)≤504)
  have hSquareTerm := mul_le_mul_of_nonneg_left hHL (show 0≤4*rate^2 by positivity)
  have hDg := mul_nonneg hD0 hg
  have hLG := mul_le_mul_of_nonneg_right hL hDg
  have hP0 : 0≤L*D*I := by positivity
  have hP1 : 0≤rate^2*L*D^2*I := by positivity
  have hReduced : E≤25*L*D*g+504*L*D*I+4*rate^2*L*D^2*I := by
    nlinarith only [hBasic,hCost,hMomentTerm,hSquareTerm,hLG]
  nlinarith only [hReduced,hLDg,hP0,hP1]

end DiffusionLower.CurrentManuscript
