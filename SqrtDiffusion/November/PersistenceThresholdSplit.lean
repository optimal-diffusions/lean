import SqrtDiffusion.November.PersistencePhysicalGrid
import SqrtDiffusion.November.IntrinsicPersistenceMarginal
open MeasureTheory ProbabilityTheory Set Real
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- For every η the local exact-flow comparison is needed only below the
intrinsic one-time threshold. Above it the physical terminal marginal alone
supplies exp(-p). All tests use the same reverse law and absolute clock. -/
theorem visit_persistence_below_intrinsic_threshold (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D η a b δ d hf hc σ C k p δ₀ ρ δH : ℝ} (hD : 0≤D)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖^2) ∂π₀) ≤ ENNReal.ofReal D)
    (hη : 0≤η) (hab : a≤b) (hδ : 0<δ) (endTime : b≤-log δ/2)
    (marginals : ∀ t : Icc a b, visitStateLaw π₀ hD hm hη t.2.1 = outputLaw π₀ t)
    (hd : intrinsicDimension (Fintype.card ι) δ π₀.support ≤ d)
    (hhc : 0<hc) (hσ : 0<σ) (hC : 0<C) (hk : 0<k) (hρ : 0≤ρ) (hH : 0≤δH)
    (rows : ∀ r t L, 4*σ/hc ≤ L → L ≤ 4*σ/hf → (har : a ≤ r) → (hrt : r<t) →
      (htv : t≤r+4*σ/L) → r+4*σ/L≤b → 2*C*L<32*(16*d+p) →
      Nonempty (PersistenceLocalBounds π₀ hD hm hη hrt.le htv L C k δ₀ ρ δH (visitStateLaw π₀ hD hm hη har))) :
    let P := (outputLaw π₀ a).prod (vectorPathLaw hab ι)
    let F := visitCovariance π₀ hD hm hη hab
    let δloc := δ₀+2*(exp 1*(1/2:ℝ)^k+ρ)+2*δH
    TwoTimePersistence P F a b hf hc σ (2*C) (max (exp (-p)) δloc) := by
  intro P F δloc r t L lo hi har hrt htv hvb
  have tim : t∈Icc a b := ⟨har.trans hrt.le,htv.trans hvb⟩
  by_cases below : 2*C*L<32*(16*d+p)
  · obtain ⟨row⟩ := rows r t L lo hi har hrt htv hvb below
    let _ := row.gaussian_prob
    let _ := row.clipped_prob
    have hL : 0<L := lt_of_lt_of_le (div_pos (by positivity) hhc) lo
    have out := physical_persistence_from_local_moment π₀ hD hm hη har hrt.le htv hvb row.gaussian row.clipped
      row.regular row.regular_measurable L (C*L) (2*C*L) k δ₀ ρ δH (by positivity) (by positivity)
      hk hρ hH row.exclusion row.moment row.bounded_loss row.hellinger
    have ratio : C*L/(2*C*L)=(1/2:ℝ) := by field_simp
    apply le_trans _ (le_max_right _ _)
    simpa only [F,δloc,visitCovariance,forcingExtension_of_mem hab _ (show r∈Icc a b from ⟨har,hrt.le.trans tim.2⟩),
      forcingExtension_of_mem hab _ tim, ratio] using out
  · have bound := physical_fixed_covariance_tail π₀ (p := p) hD hm hη hab ⟨t,tim⟩ hδ (tim.2.trans endTime) hd (marginals ⟨t,tim⟩)
    exact (measureReal_mono (μ := P) (fun ω h ↦ (le_of_not_gt below).trans (show 2*C*L < F t ω from h.2).le)).trans
      (bound.trans (le_max_left _ _))

end SqrtDiffusion.November
