import SqrtDiffusion.November.PersistenceWeakPathLimit
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open MeasureTheory ProbabilityTheory Real Filter Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian SqrtDiffusion.Channel
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November
variable {ι : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι
local notation "Hist" => WindowHistory E
local notation "G" n => windowHistoryReference ι n

theorem persistence_unit_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (φ : Ω → ℝ) (mφ : Measurable φ) (unit : ∀ w,φ w∈Icc 0 1) : Integrable φ μ := by
  apply (integrable_const (1:ℝ)).mono' mφ.aestronglyMeasurable
  filter_upwards with w;rw [Real.norm_of_nonneg (unit w).1];exact (unit w).2

/-- Extend a two-law continuous loss comparison to every Borel loss in
the same unit interval, with no change of coefficients. -/
theorem persistence_borel_loss {Ω : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] [(P+Q).WeaklyRegular]
    {c k : ℝ} (hc : 0≤c)
    (H : ∀ h : Ω → ℝ,Continuous h → (∀ w,h w∈Icc 0 1) → (∫ w,h w ∂P)≤c*(∫ w,h w ∂Q)+k)
    (φ : Ω → ℝ) (mφ : Measurable φ) (unit : ∀ w,φ w∈Icc 0 1) :
    (∫ w,φ w ∂P)≤c*(∫ w,φ w ∂Q)+k := by
  by_contra! bad
  let err := ((∫ w,φ w ∂P)-(c*(∫ w,φ w ∂Q)+k))/(2*(1+c))
  have pos : 0<err := div_pos (sub_pos.mpr bad) (by linarith)
  have iφ := persistence_unit_integrable (P+Q) φ mφ unit
  obtain ⟨g,approx,ig⟩ := iφ.exists_boundedContinuous_integral_sub_le pos
  let h := fun w => max 0 (min 1 (g w))
  have ch : Continuous h := continuous_const.max (continuous_const.min g.continuous)
  have uh w : h w∈Icc 0 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have close (ν : Measure Ω) [IsFiniteMeasure ν] (le : ν≤P+Q) :
      |(∫ w,φ w ∂ν)-(∫ w,h w ∂ν)|≤err := by
    have i1 := persistence_unit_integrable ν φ mφ unit
    have i2 := persistence_unit_integrable ν h ch.measurable uh
    rw [←integral_sub i1 i2]
    apply (abs_integral_le_integral_abs).trans
    have ig' := (iφ.sub ig).mono_measure le
    apply (integral_mono (i1.sub i2).abs ig'.norm ?_).trans
    · apply (integral_mono_measure le (ae_of_all _ (fun _ => norm_nonneg _)) (iφ.sub ig).norm).trans approx
    · intro w
      change |φ w-h w|≤|φ w-g w|
      dsimp [h]
      rcases le_total (g w) 0 with lo|lo
      · rw [min_eq_right (lo.trans zero_le_one),max_eq_left lo,sub_zero,abs_of_nonneg (unit w).1,
          abs_of_nonneg (by linarith [(unit w).1] : 0≤φ w-g w)];linarith
      · rcases le_total (g w) 1 with hi|hi
        · rw [min_eq_right hi,max_eq_right lo]
        · rw [min_eq_left hi,max_eq_right zero_le_one,abs_of_nonpos (sub_nonpos.mpr (unit w).2),
            abs_of_nonpos (by linarith [(unit w).2] : φ w-g w≤0)];linarith
  have p := close P (Measure.le_add_right le_rfl)
  have q := close Q (Measure.le_add_left le_rfl)
  have a := H h ch uh
  have e : err*(2*(1+c))=(∫ w,φ w ∂P)-(c*(∫ w,φ w ∂Q)+k) := div_mul_cancel₀ _ (by linarith)
  nlinarith only [e,(abs_le.mp p).2,mul_le_mul_of_nonneg_left (abs_le.mp q).1 hc,a,bad]

private theorem finite_bounded_change (v : (j : ℕ) → Hist j → E) (mv : ∀ j,Measurable (v j)) (N : ℕ)
    (cost : ℕ → ℝ) (cap : ∀ j x,‖v j x‖^2≤cost j) {p : ℝ} (hp : 0≤p)
    (budget : (1+2*p)*(∑ j∈Finset.range N,cost j)≤1)
    (φ : Hist N → ℝ) (mφ : Measurable φ) (unit : ∀ w,φ w∈Icc 0 1) :
    (∫ w,φ (persistenceRecenter v N w) ∂G N)≤exp 1*(∫ w,φ w ∂G N)+exp (-p) := by
  let := windowHistoryShifted_prob v mv N
  have b := window_innovation_loss _ _ (windowHistory_bound v mv cost cap N) hp budget (fun x => ENNReal.ofReal (φ x))
    (ENNReal.measurable_ofReal.comp mφ) (fun x => ENNReal.ofReal_le_one.mpr (unit x).2)
  have eq (μ : Measure (Hist N)) [IsFiniteMeasure μ] := ofReal_integral_eq_lintegral_ofReal (persistence_unit_integrable μ φ mφ unit)
    (ae_of_all _ (fun w => (unit w).1))
  rw [←eq _,←eq _] at b
  have nn := integral_nonneg (f:=φ) (μ:=G N) (fun w => (unit w).1)
  rw [windowExp,windowExp,←ENNReal.ofReal_mul (exp_pos _).le,←ENNReal.ofReal_add (mul_nonneg (exp_pos _).le nn) (exp_pos _).le] at b
  rw [←integral_map (measurable_persistenceRecenter v mv N).aemeasurable mφ.aestronglyMeasurable,persistenceRecenter_law v mv]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp b

/-- Whole-path bounded-loss transfer for uniformly separated additive drifts.
The drift bound is needed only on the physical interval. -/
theorem persistence_bounded_drift_loss {T : ℝ} (ht : 0<T) {a b : ℝ → E → E} (ha : PersistenceField a T)
    (hb : PersistenceField b T) (z : E) {σ R p : ℝ} (sp : 0<σ) (hp : 0≤p) (_hR : 0≤R)
    (bd : ∀ r∈Icc 0 T,∀ x,‖a r x-b r x‖≤R) (budget : (1+2*p)*(T*R^2/σ^2)≤1)
    (φ : (Path T) → ℝ) (mφ : Measurable φ) (unit : ∀ w,φ w∈Icc 0 1) :
    (∫ w,φ w ∂persistenceWeakLaw ht.le ha z σ)≤exp 1*(∫ w,φ w ∂persistenceWeakLaw ht.le hb z σ)+exp (-p) := by
  apply persistence_borel_loss _ _ (exp_pos 1).le _ φ mφ unit
  intro ψ cψ uψ
  apply le_of_tendsto_of_tendsto' (persistenceMeshPath_loss_limit ht ha z σ ψ cψ uψ)
    (((persistenceMeshPath_loss_limit ht hb z σ ψ cψ uψ).const_mul (exp 1)).add_const (exp (-p)))
  intro n
  let N := 2^n
  let d := dyadicMeshWidth 0 T n
  let v := persistenceMeshShift T a b z σ n
  let cut := fun j (w : Hist j) => if j<N then v j w else 0
  have mv := measurable_persistenceMeshShift ha hb z σ n
  have mcut j : Measurable (cut j) := by dsimp [cut];split <;> first | exact mv j | exact measurable_const
  have dd : 0<d := by dsimp [d,dyadicMeshWidth];positivity
  let cost := fun _ : ℕ => d*R^2/σ^2
  have cap (j) (x : Hist j) : ‖cut j x‖^2≤cost j := by
    dsimp [cut];split
    · rename_i hj
      have bound := bd _ (dyadicMeshPoint_mem ht.le n j hj.le) (persistenceEulerState b (dyadicMeshPoint 0 T n) d (σ*sqrt d) z j x)
      change ‖(d/(σ*sqrt d)) • _‖^2≤_
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,mul_pow,sq_sqrt dd.le]
      change _≤d*R^2/σ^2
      have e : d^2/(σ^2*d)=d/σ^2 := by field_simp
      rw [e,show d*R^2/σ^2=(d/σ^2)*R^2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) (div_nonneg dd.le (sq_nonneg σ))
    · dsimp [cost];simp;positivity
  have sum : (∑ j∈Finset.range N,cost j)=T*R^2/σ^2 := by
    dsimp [cost,N,d,dyadicMeshWidth];simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,sub_zero];field_simp
  have pre : ∀ j≤N,∀ w : Hist j,persistenceRecenter cut j w=persistenceRecenter v j w := by
    intro j
    induction j with
    | zero => intros;rfl
    | succ j ih =>
      intro hj w
      dsimp only [persistenceRecenter]
      rw [ih (Nat.le_of_succ_le hj) w.1]
      simp only [cut,ite_eq_left (show j<N from hj)]
      rfl
  let loss := fun w => ψ (persistenceMeshPath ht b z σ n w)
  have res := finite_bounded_change cut mcut N cost cap hp (sum ▸ budget) loss (cψ.measurable.comp
    (measurable_persistenceMeshPath ht hb z σ n)) (fun w => uψ _)
  dsimp only [loss] at res
  simp_rw [pre N le_rfl] at res
  simpa only [v,N,persistenceMeshPath_recenter ht a b z sp] using res

end SqrtDiffusion.November
