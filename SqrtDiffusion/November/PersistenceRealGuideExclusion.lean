import SqrtDiffusion.November.PersistenceLowChargeMass
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Excluded starting mass for the minimal real guide, through first exit
and the same-time signed Gaussian estimate. The remaining geometric supplier
is the transported start law of the zero-noise probability flow. -/
theorem persistence_real_guide_excluded_mass (π₀ : Measure E) [IsProbabilityMeasure π₀]
    {D s H η δ K k cut V C t b L θ : ℝ} (hD : 0≤D) (hm : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂π₀)≤ENNReal.ofReal D)
    (hH : 0≤H) (he : η∈Icc 0 1) (hδ : 0<δ) (hK : 1≤K) (hk : 0<k) (hc : 0≤cut) (hC : 0≤C)
    (hb : 0≤b) (ht : 0<t) (hV : 0<V) (lc : L<C) (hp : 0<θ) (small : k*C≤1/2) (prec : k^2/2≤1/32)
    (q : Measure E) [IsProbabilityMeasure q] :
    let T := (1-η)*H
    let Z := startFlow π₀ hD hm s H hH
    let G := {z | PersistenceRealGuide π₀ hD hm s H η V C hH z}
    s+T≤ -log δ/2 →
    (∀ u∈Ioc 0 T,q.map (fun z => Z z u)≤outputLaw π₀ (s+u)) →
    (∀ v∈Icc 0 T,exp v*((exp (cut*v)*L+2*b+(exp (cut*v)-1+2*b)*t^2)/(2*t))<V ∧ exp v^2*(exp (cut*v)*L+b)<C) →
    exp (cut*T)*(2*θ)≤b →
    q ({z | sqrt (covarianceEnergy π₀ s z)≤L} \ G) ≤ ENNReal.ofReal T*
      (ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))*
        (ENNReal.ofReal (2*(1+V^2)^2+2*(128*K)^2)+(1+ENNReal.ofReal (exp (2*k^2*C^2+16*k^2*K))))+
        ENNReal.ofReal (((1+V^2)^2+40960)*exp (-(K/2)))*ENNReal.ofReal (exp (16*intrinsicDimension (Fintype.card ι) δ π₀.support)))/ENNReal.ofReal θ := by
  intro T Z G stop tr margins size
  let J := persistenceLowFlowCharge π₀ hD hm s H η V C cut hH
  have mJ := measurable_persistenceLowFlowCharge π₀ hD hm s H η V C cut hH
  have incl : {z | sqrt (covarianceEnergy π₀ s z)≤L} \ G ⊆ {z | ENNReal.ofReal θ≤J z} := by
    intro z hz
    change ENNReal.ofReal θ≤J z
    by_contra! h
    apply hz.2
    apply persistence_real_guide_of_low_charge π₀ hD hm hH he hc hb ht hV lc z hz.1 margins
    apply (mul_le_mul_right (mul_le_mul_right h.le 2) _).trans
    simpa only [ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal size
  have mark := meas_ge_le_lintegral_div (μ:=q) mJ.aemeasurable (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top
  have charge := persistence_mean_low_flow_charge π₀ (s:=s) (η:=η) (V:=V) hD hm hH hδ hK hk hc hC small prec q stop tr
  apply ((measure_mono incl).trans mark).trans
  rw [div_eq_mul_inv,div_eq_mul_inv];exact mul_le_mul_left charge _
end SqrtDiffusion.November
