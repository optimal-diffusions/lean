import SqrtDiffusion.Diffusion.BrownianPredictableEventApproximation
import SqrtDiffusion.Diffusion.BrownianEndpointItoLinearity

/-! Eventwise locality of the actual bounded progressive endpoint Ito map. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open scoped Topology
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b K L : ℝ}

/-- Pointwise support of the actual finite arrays survives endpoint L2 completion.
The event is arbitrary; no restricted Brownian law is used. -/
theorem brownianEndpointIto_zero_on_event (hab : a ≤ b)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (theta : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
    (hK : 0 ≤ K) (hbound : ∀ t omega, ‖theta t omega‖ ≤ K)
    (A : Set (H × VectorPath a b ι))
    (hzero : ∀ omega ∈ A, ∀ t, theta t omega = 0) :
    ∀ᵐ omega ∂mu.prod (vectorPathLaw hab ι), omega ∈ A →
      brownianEndpointIto hab mu theta htheta hK hbound omega = 0 := by
  obtain ⟨N, times, coeff, hmono, _, _, hmeas, hb, hs, _, hc⟩ :=
    exists_brownianPredictableEventApproximation hab mu theta htheta hK hbound A hzero
  let D : ℕ → BrownianFiniteArray (H := H) (ι := ι) hab := fun n =>
    ⟨N n, times n, hmono n, coeff n, hmeas n, K, hK, hb n⟩
  have hD : Tendsto (fun n => (D n).fieldLp mu) atTop
      (𝓝 (brownianProgressiveFieldLp hab mu theta htheta hK hbound)) :=
    brownian_tendsto_toLp_of_integral_sq _
      (fun n => memLp_brownianPredictableField_two hab mu (times n) (hmono n)
        (coeff n) (hmeas n) K hK (hb n))
      (memLp_brownianProgressiveField_two hab mu theta htheta hK hbound) hc
  have hI := tendsto_brownianEndpointIto_of_fields hab mu theta htheta hK hbound D hD
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hI).exists_seq_tendsto_ae
  have hreps : ∀ᵐ omega ∂mu.prod (vectorPathLaw hab ι), ∀ n,
      (D n).endpointLp mu omega =
        brownianPredictableSum (times n) (coeff n) (Fin.last (N n)) omega := by
    rw [ae_all_iff]
    intro n
    exact (memLp_brownianPredictableSum_two hab mu (times n) (coeff n) (hmeas n)
      K hK (hb n) (Fin.last (N n))).coeFn_toLp
  filter_upwards [hns, hreps] with omega hlim hrep
  intro homega
  have hz (n : ℕ) : (D n).endpointLp mu omega = 0 := by
    rw [hrep n]
    simp [brownianPredictableSum, brownianScalarPrefix, brownianPredictableIncrement,
      hs n _ omega homega]
  have hlim0 : Tendsto (fun n => (D (ns n)).endpointLp mu omega) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hz] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hlim hlim0

/-- Equality on an event gives equality of endpoint Ito representatives there.
This is not a stopped-density or stopped-law theorem. -/
theorem brownianEndpointIto_eq_on_event (hab : a ≤ b)
    (mu : Measure H) [IsProbabilityMeasure mu]
    (theta psi : Icc a b → H × VectorPath a b ι → EuclideanSpace ℝ ι)
    (htheta : IsProgressive (brownianHistoryFiltration hab) theta)
    (hpsi : IsProgressive (brownianHistoryFiltration hab) psi)
    (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hbtheta : ∀ t omega, ‖theta t omega‖ ≤ K)
    (hbpsi : ∀ t omega, ‖psi t omega‖ ≤ L)
    (A : Set (H × VectorPath a b ι))
    (hevent : ∀ omega ∈ A, ∀ t, theta t omega = psi t omega) :
    ∀ᵐ omega ∂mu.prod (vectorPathLaw hab ι), omega ∈ A →
      brownianEndpointIto hab mu theta htheta hK hbtheta omega =
        brownianEndpointIto hab mu psi hpsi hL hbpsi omega := by
  let delta := fun t omega => theta t omega - psi t omega
  have hd : IsProgressive (brownianHistoryFiltration hab) delta :=
    fun t => (htheta t).sub (hpsi t)
  have hKL := add_nonneg hK hL
  have hbd : ∀ t omega, ‖delta t omega‖ ≤ K + L := fun t omega =>
    (norm_sub_le _ _).trans (add_le_add (hbtheta t omega) (hbpsi t omega))
  have hs := brownianEndpointIto_zero_on_event hab mu delta hd hKL hbd A
    (fun omega homega t => by simp [delta, hevent omega homega t])
  let Id := brownianEndpointIto hab mu delta hd hKL hbd
  let Ip := brownianEndpointIto hab mu psi hpsi hL hbpsi
  let It := brownianEndpointIto hab mu theta htheta hK hbtheta
  have hsum : It = Id + Ip := by
    have he := brownianEndpointIto_ae_congr hab mu
      (fun t omega => delta t omega + psi t omega) theta (hd.add hpsi) htheta
      (add_nonneg hKL hL) hK
      (fun t omega => (norm_add_le _ _).trans (add_le_add (hbd t omega) (hbpsi t omega)))
      hbtheta (Eventually.of_forall (fun p => by
        by_cases hp : p.1 ∈ Icc a b <;> simp [intervalZero, hp, delta]))
    exact he.symm.trans (brownianEndpointIto_add hab mu delta psi hd hpsi hKL hL hbd hbpsi)
  filter_upwards [hs, Lp.coeFn_add Id Ip] with omega hz hadd
  intro homega
  change It omega = Ip omega
  rw [hsum, hadd]
  change Id omega + Ip omega = Ip omega
  rw [show Id omega = 0 from hz homega, zero_add]

end SqrtDiffusion.Diffusion
