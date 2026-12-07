import SqrtDiffusion.Algorithm.Execution.CoarseCanonicalJeffreys
import SqrtDiffusion.Algorithm.Execution.CoarseInjectivitySuppliers
import SqrtDiffusion.Algorithm.Execution.CanonicalSignedTrace

/-! # Actual old-row vector contributions to the real signed trace

The squared-field and perturbation–field terms retain their original signs and
normalizations. The old row n≤m supplies its own field; the larger next-candidate
displacement range does not enlarge that field chronology. No sign assumption
on interpolation or partial integration weights is used.
-/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace SqrtDiffusion.Algorithm.Execution
open Predictor Posterior Parameters
variable {ι H : Type*} [Fintype ι] {J : ℕ}
variable (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
variable (hJ : 2≤J) (s h Cstar eps L b d1 : ℝ)
variable (z : H → EuclideanSpace ℝ ι) (g0 g1 : H → Fin J → EuclideanSpace ℝ ι)
variable (gs : H → Fin J → HullIndex J → Fin J → EuclideanSpace ℝ ι)
variable (w : H) (m : ℕ)
variable (hg : CoarseTrajectoryGoodPrefix prior s h eps L (16*d1) (z w) m
  (coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w))
variable (p : CoarseTrajectoryScale J b d1 h L Cstar)
variable (h3 : 3*h≤Real.log 2) (hC : 32≤Cstar) (heps : 0<eps) (hepsL : eps≤L)
include hg p h3 hC heps hepsL

/-- The literal canonical old-row field at its original paired node. -/
theorem coarseVectorTrace_field (hm : m≤J) (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J) :
    ‖canonicalCoarseField prior hJ s h n (directCoarseNode hJ s h ij) (z w)‖ ≤
      coarseTrajectoryFieldBound J b L :=
  coarseTrajectory_prefix_samples_bound prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm n hn ij.1 ij.2

/-- Actual Picard-minus-Euler displacement, retaining t−s in the trace convention. -/
theorem coarseVectorTrace_perturbation (hm : m≤J) (n : ℕ) (hn : n≤m)
    {t : ℝ} (ht : t∈Set.Icc s (s+h)) :
    ‖coarsePicardPerturbation prior hJ s h n t (z w)‖ ≤
      lebesgueLog (J-1)*coarseTrajectoryFieldBound J b L*(t-s) :=
  coarseInjectivity_causal_displacement prior hJ s h Cstar eps L b d1 z g0 g1 gs
    w m hg p h3 hC heps hepsL hm n (by omega) ht

/-- Both actual vector terms, and their signed combination, at the paired real node. -/
theorem coarseVectorTrace_nodal (hm : m≤J) (n : ℕ) (hn : n≤m) (ij : Fin J × Fin J) :
    let t := directCoarseNode hJ s h ij
    let v := Real.exp (t-s)
    let ζ := canonicalCoarseField prior hJ s h n t (z w)
    let Δ := coarsePicardPerturbation prior hJ s h n t (z w)
    0≤(v+1)/(2*v)*‖ζ‖^2 ∧
    (v+1)/(2*v)*‖ζ‖^2≤(coarseTrajectoryFieldBound J b L)^2 ∧
    |v/(v-1)*⟪Δ,ζ⟫|≤2*lebesgueLog (J-1)*(coarseTrajectoryFieldBound J b L)^2 ∧
    |(v+1)/(2*v)*‖ζ‖^2-v/(v-1)*⟪Δ,ζ⟫|≤
      (1+2*lebesgueLog (J-1))*(coarseTrajectoryFieldBound J b L)^2 := by
  dsimp only
  let t := directCoarseNode hJ s h ij
  let v := Real.exp (t-s)
  let ζ := canonicalCoarseField prior hJ s h n t (z w)
  let Δ := coarsePicardPerturbation prior hJ s h n t (z w)
  let F := coarseTrajectoryFieldBound J b L
  let Λ := lebesgueLog (J-1)
  change 0≤(v+1)/(2*v)*‖ζ‖^2 ∧ (v+1)/(2*v)*‖ζ‖^2≤F^2 ∧
    |v/(v-1)*⟪Δ,ζ⟫|≤2*Λ*F^2 ∧ |(v+1)/(2*v)*‖ζ‖^2-v/(v-1)*⟪Δ,ζ⟫|≤(1+2*Λ)*F^2
  have ht : t∈directCoarsePanel J s h ij.1 :=
    lobattoNode_mem hJ _ _ (sub_pos.mp (directCoarsePanel_width_pos J s p.step_pos ij.1)).le ij.2
  obtain ⟨a,ha,hah,hl,hr⟩ := directCoarsePanel_geometry J s p.step_pos ij.1
  have ht' : s+a≤t ∧ t≤s+a+a := by
    change directCoarseEndpoint J s h ij.1.castSucc≤t ∧ t≤directCoarseEndpoint J s h ij.1.succ at ht
    simpa only [hl,hr] using ht
  have hτ : 0<t-s := by linarith
  have hτh : t-s≤h := by linarith
  have hv : 0<v := Real.exp_pos _
  have hv1 : 1≤v := Real.one_le_exp hτ.le
  have hratio0 : 0≤v/(v-1) := div_nonneg hv.le (by dsimp [v]; linarith [Real.one_lt_exp_iff.mpr hτ])
  have hratio : v/(v-1)≤2/(t-s) := CoarseTrajectoryScale.realJeffreys_exp_ratio_le hτ hτh h3
  have hF : 0≤F := by dsimp [F,coarseTrajectoryFieldBound]; positivity
  have hΛ : 0≤Λ := lebesgueLog_nonneg _
  have hζ : ‖ζ‖≤F := coarseVectorTrace_field prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn ij
  have hΔ : ‖Δ‖≤Λ*F*(t-s) := coarseVectorTrace_perturbation prior hJ s h Cstar eps L b d1
    z g0 g1 gs w m hg p h3 hC heps hepsL hm n hn ⟨by linarith,by linarith⟩
  have hA0 : 0≤(v+1)/(2*v)*‖ζ‖^2 := by positivity
  have hA : (v+1)/(2*v)*‖ζ‖^2≤F^2 := by
    have hc : (v+1)/(2*v)≤1 := (div_le_one (by positivity)).2 (by linarith)
    calc _ ≤ 1*‖ζ‖^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
         _ ≤ F^2 := by nlinarith [norm_nonneg ζ]
  have hB : |v/(v-1)*⟪Δ,ζ⟫|≤2*Λ*F^2 := by
    rw [abs_mul,abs_of_nonneg hratio0]
    calc
      _ ≤ v/(v-1)*(‖Δ‖*‖ζ‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm Δ ζ) hratio0
      _ ≤ (2/(t-s))*((Λ*F*(t-s))*F) :=
        mul_le_mul hratio (mul_le_mul hΔ hζ (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by field_simp
  refine ⟨hA0,hA,hB,?_⟩
  calc
    _ ≤ |(v+1)/(2*v)*‖ζ‖^2|+|v/(v-1)*⟪Δ,ζ⟫| := abs_sub _ _
    _ ≤ F^2+2*Λ*F^2 := by rw [abs_of_nonneg hA0]; exact add_le_add hA hB
    _ = _ := by ring

/-- Original current-row address and its physical vector trace terms survive later rejection. -/
theorem coarseVectorTrace_raw (hm : m<J) (i j : Fin J) :
    let r := coarseEulerRecord hJ s h Cstar eps L (1/b) z g0 g1 gs prior w
    let e := coarsePicardRawEvent m i j r
    let t := e.1.time
    let v := Real.exp (t-s)
    let ζ := Channel.posteriorMean prior t e.1.point-v • Channel.posteriorMean prior s (z w)
    let Δ := e.1.point-eulerMap prior s (t-s) (z w)
    r.2.2[2+2*J+m*coarseRoundAllowance J+i.val*J+j.val]? = some e ∧
    0≤(v+1)/(2*v)*‖ζ‖^2 ∧
    (v+1)/(2*v)*‖ζ‖^2≤(coarseTrajectoryFieldBound J b L)^2 ∧
    |v/(v-1)*⟪Δ,ζ⟫|≤2*lebesgueLog (J-1)*(coarseTrajectoryFieldBound J b L)^2 ∧
    |(v+1)/(2*v)*‖ζ‖^2-v/(v-1)*⟪Δ,ζ⟫|≤
      (1+2*lebesgueLog (J-1))*(coarseTrajectoryFieldBound J b L)^2 := by
  dsimp only
  refine ⟨(coarseTrajectory_raw_row prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm i j).1,?_⟩
  have hr := coarseTrajectory_prefix_reaches prior hJ s h Cstar eps L b (16*d1) z g0 g1 gs w m hg hm
  rw [coarsePicardRawEvent_point prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j,
    coarsePicardRawEvent_time prior hJ s h Cstar eps L (1/b) z g0 g1 gs m w hr i j]
  exact coarseVectorTrace_nodal prior hJ s h Cstar eps L b d1 z g0 g1 gs w m hg
    p h3 hC heps hepsL hm.le m le_rfl (i,j)

end SqrtDiffusion.Algorithm.Execution
