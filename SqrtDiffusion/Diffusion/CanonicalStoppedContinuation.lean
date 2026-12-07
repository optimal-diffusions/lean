import SqrtDiffusion.Diffusion.CanonicalStoppingPrefix
import SqrtDiffusion.Diffusion.CanonicalBoundedWeakLaw
import SqrtDiffusion.Diffusion.ProgressiveDriftPrimitive
import SqrtDiffusion.Diffusion.FilteredBrownianTransport
import SqrtDiffusion.Algorithm.V3GeneralDriftComparison

/-! Same-noise continuation of an actual canonical weak equation after a
stopping time. Prefix invariance, the bounded continued law and stopped-event
agreement are conclusions, with no agreement or uniqueness premise. -/
noncomputable section
namespace SqrtDiffusion.Diffusion
open MeasureTheory ProbabilityTheory Set Brownian Filter ProgressiveAverage
open SqrtDiffusion.Algorithm.V3General

variable {ι : Type*} [Fintype ι] {a b K : ℝ}
variable (hab : a≤b)
variable (Theta : Icc a b → Unit × VectorPath a b ι → EuclideanSpace ℝ ι)
variable (hTheta : IsProgressive (brownianHistoryFiltration hab) Theta)
variable (hi : ∀ omega,Integrable (fun u => intervalZero Theta u omega) volume)
variable (tau : Unit × VectorPath a b ι → WithTop (Icc a b))
variable (htau : IsStoppingTime (brownianHistoryFiltration hab) tau)
variable (hK : 0≤K) (hb : ∀ t omega,‖stopCoeff tau Theta t omega‖≤K)

/-- Keep the original recovered Brownian driver and add only the drift before
the stopping time. All primitives are the actual pathwise ordinary integrals. -/
def canonicalStoppedContinuation (omega : Unit × VectorPath a b ι) : Unit × VectorPath a b ι :=
  ((),omega.2-progressiveDriftPath Theta hi omega+
    filteredDriftPath (hab := hab) (stopCoeff tau Theta)
      (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb omega)

/-- The actual continued coordinate remains adapted to the original filtration. -/
theorem stronglyAdapted_canonicalStoppedContinuation :
    StronglyAdapted (brownianHistoryFiltration hab)
      (fun t omega => (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega).2 t) := by
  have hd : StronglyAdapted (brownianHistoryFiltration hab)
      (fun t omega => filteredDriftPath (hab := hab) (stopCoeff tau Theta)
        (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb omega t) :=
    fun t => (measurable_filteredDriftPath_at (hab := hab) (stopCoeff tau Theta)
      (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb t).stronglyMeasurable
  exact ((stronglyAdapted_brownianValue hab).sub
    (stronglyAdapted_progressiveDriftPath hab Theta hTheta hi)).add hd

/-- The actual continuation is a measurable canonical path-space map. -/
theorem measurable_canonicalStoppedContinuation :
    Measurable (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb) := by
  apply measurable_const.prodMk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (stronglyAdapted_canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb t).measurable.mono
    ((brownianHistoryFiltration hab).le t) le_rfl

/-- The continued path agrees with the original path through its stopping
time. The graph point omitted by stopCoeff is a singleton of time measure zero. -/
theorem canonicalStoppedContinuation_prefix
    (omega : Unit × VectorPath a b ι) (t : Icc a b)
    (ht : (t : WithTop (Icc a b))≤tau omega) :
    prefixObservation t omega=prefixObservation t
      (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega) := by
  apply Prod.ext
  · exact Subsingleton.elim _ _
  · apply ContinuousMap.ext
    intro r
    let u : Icc a b := ⟨r.val,r.property.1,r.property.2.trans t.property.2⟩
    have hutau : (u : WithTop (Icc a b))≤tau omega :=
      (WithTop.coe_le_coe.mpr (show u≤t from r.property.2)).trans ht
    have hI : (∫ v in a..u.val,intervalZero (stopCoeff tau Theta) v omega) =
        ∫ v in a..u.val,intervalZero Theta v omega := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne u.val] with v hv hvr
      rw [uIoc_of_le u.property.1] at hvr
      have hvI : v∈Icc a b := ⟨hvr.1.le,hvr.2.trans u.property.2⟩
      have hvu : v<u.val := lt_of_le_of_ne hvr.2 hv
      have hvτ : ((⟨v,hvI⟩ : Icc a b) : WithTop (Icc a b))<tau omega :=
        (WithTop.coe_lt_coe.mpr (show (⟨v,hvI⟩ : Icc a b)<u from hvu)).trans_le hutau
      simp only [intervalZero,hvI,dite_true,stopCoeff,not_le.mpr hvτ,ite_false]
    change omega.2 u = (omega.2 u-(∫ v in a..u.val,intervalZero Theta v omega))+
      (∫ v in a..u.val,intervalZero (stopCoeff tau Theta) v omega)
    rw [hI,sub_add_cancel]

/-- The original stopping time is unchanged by the actual continuation. -/
theorem canonicalStoppedContinuation_stopping (omega : Unit × VectorPath a b ι) :
    tau (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega)=tau omega :=
  (canonicalStoppingTime_eq_of_prefix hab tau htau omega _
    (canonicalStoppedContinuation_prefix hab Theta hTheta hi tau htau hK hb omega)).symm

/-- The literal stopped progressive coefficient is unchanged on the continued
path. Both stopping-time and coefficient prefix locality are derived. -/
theorem canonicalStoppedContinuation_coefficient (t : Icc a b) (omega : Unit × VectorPath a b ι) :
    stopCoeff tau Theta t (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega)=
      stopCoeff tau Theta t omega := by
  have hτ := canonicalStoppedContinuation_stopping hab Theta hTheta hi tau htau hK hb omega
  unfold stopCoeff
  rw [hτ]
  split_ifs with ht
  · rfl
  · exact (canonicalProgressive_eq_of_prefix hab Theta hTheta t omega _
      (canonicalStoppedContinuation_prefix hab Theta hTheta hi tau htau hK hb omega t
        (le_of_lt (lt_of_not_ge ht)))).symm

/-- The actual Brownian driver recovered from the continued stopped equation
is exactly the original recovered driver, as an everywhere full-path identity. -/
theorem canonicalStoppedContinuation_recovered (omega : Unit × VectorPath a b ι) :
    (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega).2-
      filteredDriftPath (hab := hab) (stopCoeff tau Theta)
        (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb
        (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega) =
      omega.2-progressiveDriftPath Theta hi omega := by
  have hd : filteredDriftPath (hab := hab) (stopCoeff tau Theta)
      (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb
      (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega) =
      filteredDriftPath (hab := hab) (stopCoeff tau Theta)
        (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb omega := by
    apply ContinuousMap.ext
    intro t
    change (∫ u in a..t.val,intervalZero (stopCoeff tau Theta) u
      (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb omega)) =
      ∫ u in a..t.val,intervalZero (stopCoeff tau Theta) u omega
    apply intervalIntegral.integral_congr
    intro u _
    by_cases hu : u∈Icc a b
    · simpa only [intervalZero,hu,dite_true] using
        canonicalStoppedContinuation_coefficient hab Theta hTheta hi tau htau hK hb ⟨u,hu⟩ omega
    · simp only [intervalZero,hu,dite_false]
  rw [hd]
  apply ContinuousMap.ext
  intro t
  change (omega.2 t-progressiveDriftPath Theta hi omega t+
    filteredDriftPath (hab := hab) (stopCoeff tau Theta)
      (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb omega t)-
    filteredDriftPath (hab := hab) (stopCoeff tau Theta)
      (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb omega t = _
  exact add_sub_cancel_right _ _

/-- The actual continued law is the bounded canonical stopped endpoint tilt.
Only the original actual recovered Brownian predicate is a stochastic input. -/
theorem canonicalStoppedContinuation_law
    (Q : Measure (Unit × VectorPath a b ι))
    (hB : IsFilteredBrownianPath hab (brownianHistoryFiltration hab) Q
      (fun omega => omega.2-progressiveDriftPath Theta hi omega)) :
    Q.map (canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb) =
      brownianEndpointTiltedMeasure hab (Measure.dirac ()) (stopCoeff tau Theta)
        (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb 1 := by
  have hd : StronglyAdapted (brownianHistoryFiltration hab)
      (fun t omega => filteredDriftPath (hab := hab) (stopCoeff tau Theta)
        (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb omega t) :=
    fun t => (measurable_filteredDriftPath_at (hab := hab) (stopCoeff tau Theta)
      (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb t).stronglyMeasurable
  have hadapt := (stronglyAdapted_brownianValue hab).sub hd
  have hmeas : Measurable (fun omega : Unit × VectorPath a b ι => omega.2-
      filteredDriftPath (hab := hab) (stopCoeff tau Theta)
        (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb omega) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (hadapt t).measurable.mono ((brownianHistoryFiltration hab).le t) le_rfl
  have hY := hB.map_recovered hab _
    (measurable_canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb)
    _ hmeas hadapt
    (fun s A hA => measurableSet_preimage_canonicalPast hab _
      (stronglyAdapted_canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb) s A hA)
    (Eventually.of_forall (canonicalStoppedContinuation_recovered hab Theta hTheta hi tau htau hK hb))
  exact canonical_bounded_weakLaw_eq_endpointTilt hab _ _ _ _ _ hY

/-- The actual original law agrees with its actual bounded stopped endpoint
tilt on the entire stopped sigma algebra. This agreement is a conclusion. -/
theorem canonical_weakLaw_eq_stoppedTilt_on_event
    (Q : Measure (Unit × VectorPath a b ι))
    (hB : IsFilteredBrownianPath hab (brownianHistoryFiltration hab) Q
      (fun omega => omega.2-progressiveDriftPath Theta hi omega))
    (A : Set (Unit × VectorPath a b ι)) (hA : MeasurableSet[htau.measurableSpace] A) :
    Q A = brownianEndpointTiltedMeasure hab (Measure.dirac ()) (stopCoeff tau Theta)
      (isProgressive_stopCoeff _ tau htau Theta hTheta) hK hb 1 A := by
  rw [← canonicalStoppedContinuation_law hab Theta hTheta hi tau htau hK hb Q hB,
    Measure.map_apply (measurable_canonicalStoppedContinuation hab Theta hTheta hi tau htau hK hb)
      (htau.measurableSpace_le A hA)]
  congr 1
  ext omega
  exact canonicalStopped_mem_iff_of_prefix hab tau htau A hA omega _
    (canonicalStoppedContinuation_prefix hab Theta hTheta hi tau htau hK hb omega)

end SqrtDiffusion.Diffusion
