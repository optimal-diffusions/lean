import SqrtDiffusion.November.CorrectedDriverDyadic

set_option warningAsError true
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology InnerProductSpace
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι H : Type*} [Fintype ι] [MeasurableSpace H] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => H × VectorPath a b ι

theorem node_width (hab : a≤b) (n j : ℕ) (hj : j<2^n) :
    (node hab n (j+1)).val-(node hab n j).val=dyadicMeshWidth a b n := by
  simp only [node,min_eq_left (Nat.succ_le_of_lt hj),min_eq_left hj.le,dyadicMeshPoint_succ_sub]

theorem width_total (n : ℕ) : (2:ℝ)^n*dyadicMeshWidth a b n=b-a := by
  dsimp [dyadicMeshWidth];field_simp

def incrementMax (hab : a≤b) (w : Ω) (n : ℕ) : ℝ :=
  (Finset.range (2^n)).sup' (Finset.nonempty_range_iff.mpr (pow_ne_zero _ (by decide)))
    (fun j => ‖brownianVectorIncrement (node hab n j) (node hab n (j+1)) w‖)

omit [MeasurableSpace H] in
theorem increment_le_max (hab : a≤b) (w : Ω) (n j : ℕ) (hj : j<2^n) :
    ‖brownianVectorIncrement (node hab n j) (node hab n (j+1)) w‖ ≤ incrementMax hab w n :=
  Finset.le_sup' (fun i => ‖brownianVectorIncrement (node hab n i) (node hab n (i+1)) w‖) (Finset.mem_range.mpr hj)

omit [MeasurableSpace H] in
theorem incrementMax_tendsto (hab : a≤b) (w : Ω) : Tendsto (incrementMax hab w) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,osc⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous w.2.continuous) ε hε
  filter_upwards [(tendsto_dyadicMeshWidth a b).eventually_lt_const hδ] with n hn
  have pos := (norm_nonneg _).trans (increment_le_max hab w n 0 (by positivity))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg pos]
  unfold incrementMax
  apply (Finset.sup'_lt_iff ..).mpr
  intro j hj
  have eq : dist (node hab n (j+1)) (node hab n j)=dyadicMeshWidth a b n := by
    rw [Subtype.dist_eq,Real.dist_eq,node_width hab n j (Finset.mem_range.mp hj),abs_of_nonneg (dyadicMeshWidth_nonneg hab n)]
  exact (show dist (w.2 (node hab n (j+1))) (w.2 (node hab n j)) < ε from osc (eq.trans_lt hn))

theorem brownian_squares_ae (hab : a≤b) (μ : Measure H) [IsProbabilityMeasure μ] :
    ∀ᵐ w : Ω ∂μ.prod (vectorPathLaw hab ι),Tendsto (fun n => ∑ j∈Finset.range (2^n),
       ‖brownianVectorIncrement (node hab n j) (node hab n (j+1)) w‖^2) atTop
       (𝓝 ((b-a)*operatorTrace (ContinuousLinearMap.id ℝ E))) := by
  let I := ContinuousLinearMap.id ℝ E
  have q := dyadic_quadratic_ae hab μ (fun _ _ _ => I) (fun _ _ => measurable_const)
    (M:=1) zero_le_one (fun _ _ _ => ContinuousLinearMap.norm_id_le)
  filter_upwards [q] with w hw
  have h := (tendsto_const_nhds (x:=(b-a)*operatorTrace I) (f:=atTop (α:=ℕ))).sub hw
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  simp only [quadratic,I,ContinuousLinearMap.id_apply,real_inner_self_eq_norm_sq,Finset.sum_sub_distrib]
  have eq := Finset.sum_congr (s₁:=Finset.range (2^n)) rfl (fun j hj =>
    congrArg (fun x : ℝ => x*operatorTrace I) (node_width hab n j (Finset.mem_range.mp hj)))
  rw [eq];simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,width_total]
  ring

end SqrtDiffusion.November.CorrectedDriver
