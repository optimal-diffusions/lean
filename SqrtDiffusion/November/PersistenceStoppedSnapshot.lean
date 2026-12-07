import SqrtDiffusion.November.PersistenceGuideExcess
open MeasureTheory ProbabilityTheory Real Set
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι

/-- Weighted score source for a physical start at a given clock. -/
def persistenceExcessSource (π₀ : Measure E) [IsProbabilityMeasure π₀] (u V cut : ℝ) (z : E) : ℝ≥0∞ :=
  ∫⁻ x,ENNReal.ofReal ((1+V^2+‖posteriorFluctuation π₀ u z x‖^2)*max (persistenceFlowScore π₀ u z x-cut) 0) ∂posterior π₀ u z

theorem measurable_persistenceExcessSource (π₀ : Measure E) [IsProbabilityMeasure π₀] (u V cut : ℝ) :
    Measurable (persistenceExcessSource π₀ u V cut) := by
  let U := fun p : E×E => posteriorFluctuation π₀ u p.1 p.2
  have mU : Measurable U := (measurable_posteriorFluctuation π₀).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have mC : Measurable (fun p : E×E => posteriorCovariance π₀ u p.1) := by
    convert (measurable_posteriorCovariance π₀).comp (show Measurable (fun p : E×E => (u,p.1)) by fun_prop) using 1
    rfl
  apply Measurable.lintegral_kernel_prod_right
  dsimp only [Function.uncurry,persistenceFlowScore]
  change Measurable (fun p : E×E => ENNReal.ofReal ((1+V^2+‖U p‖^2)*max (⟪p.1-exp u • p.2,U p⟫_ℝ+operatorTrace (posteriorCovariance π₀ u p.1)-cut) 0))
  fun_prop (disch := assumption)

/-- One weighted source bound at any stopped snapshot. The only law input
is domination of the transported starting law by the contemporaneous channel.
The retained starts may depend on the whole preceding deterministic prefix. -/
theorem persistence_stopped_snapshot (π₀ : Measure E) [IsProbabilityMeasure π₀]
    (hπ : MemLp id 2 π₀) {u δ K k cut V L : ℝ} (hδ : 0<δ) (time : u≤ -log δ/2)
    (hK : 1≤K) (hk : 0<k) (hc : 0≤cut) (hL : 0≤L) (small : k*L≤1/2) (prec : k^2/2≤1/32)
    (q : Measure E) (Z : E→E) (mZ : Measurable Z) (transport : q.map Z≤outputLaw π₀ u)
    (S : Set E) (low : ∀ z∈S,sqrt (covarianceEnergy π₀ u (Z z))≤L) :
    (∫⁻ z in S,persistenceExcessSource π₀ u V cut (Z z) ∂q)
      ≤ENNReal.ofReal ((2/k)*exp (-(k*cut/4)))*
        (ENNReal.ofReal (2*(1+V^2)^2+2*(128*K)^2)+(1+ENNReal.ofReal (exp (2*k^2*L^2+16*k^2*K))))+
        ENNReal.ofReal (((1+V^2)^2+40960)*exp (-(K/2)))*ENNReal.ofReal (exp (16*intrinsicDimension (Fintype.card ι) δ π₀.support)) := by
  let B := {z | sqrt (covarianceEnergy π₀ u z)≤L}
  let G := B∩startP1 π₀ u K
  let bad := (startP1 π₀ u K)ᶜ
  let F := persistenceExcessSource π₀ u V cut
  have mb : MeasurableSet B := measurableSet_le (measurable_covarianceEnergy π₀ u).sqrt measurable_const
  have mg : MeasurableSet G := mb.inter (measurableSet_startP1 π₀ u K)
  have incl : B⊆G∪bad := fun z hz => by by_cases h : z∈startP1 π₀ u K;exact Or.inl ⟨hz,h⟩;exact Or.inr h
  calc
    _ ≤ ∫⁻ z in Z ⁻¹' B,F (Z z) ∂q := lintegral_mono' (Measure.restrict_mono low le_rfl) le_rfl
    _ = ∫⁻ y in B,F y ∂q.map Z := (setLIntegral_map mb (measurable_persistenceExcessSource π₀ u V cut) mZ).symm
    _ ≤ ∫⁻ y in G∪bad,F y ∂outputLaw π₀ u := lintegral_mono' (Measure.restrict_mono incl transport) le_rfl
    _ ≤ _ := (lintegral_union_le F G bad).trans (add_le_add
      (persistence_flow_excess_on_good π₀ hπ (cut:=cut) (V:=V) hK hk hL G mg (fun _ h => h.2) (fun _ h => h.1) small prec)
      (persistence_flow_excess_off_p1 π₀ (V:=V) hδ time (zero_le_one.trans hK) hc))
end SqrtDiffusion.November
