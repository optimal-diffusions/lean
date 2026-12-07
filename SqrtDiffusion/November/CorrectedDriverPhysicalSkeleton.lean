import SqrtDiffusion.November.CorrectedDriverSkeleton
import SqrtDiffusion.November.CorrectedDriverRatioLimit

set_option warningAsError true
set_option maxHeartbeats 750000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι

def gaussianEuler (g : ℕ→E→E) (σ : ℝ) (hab : a≤b) (n : ℕ) : ℕ→Ω→E
  | 0,w => w.1
  | j+1,w => g j (gaussianEuler g σ hab n j w) + σ • brownianVectorIncrement (node hab n j) (node hab n (j+1)) w

theorem gaussianEuler_adapted (g : ℕ→E→E) (mg : ∀ j,Measurable (g j))
    (σ : ℝ) (hab : a≤b) (n j : ℕ) :
    Measurable[brownianHistoryFiltration hab (node hab n j)] (gaussianEuler g σ hab n j) := by
  let u := node hab n
  let F := brownianHistoryFiltration (H:=E) (ι:=ι) hab
  have mono : Monotone u := fun _ _ h => monotone_dyadicMeshPoint hab n (min_le_min_right _ h)
  induction j with
  | zero => exact measurable_label_at hab _ id measurable_id
  | succ j ih =>
    have z : Measurable[F (u (j+1))] (brownianVectorIncrement (H:=E) (ι:=ι) (u j) (u (j+1))) :=
      (measurable_brownianValue_at (H:=E) (ι:=ι) hab le_rfl).sub (measurable_brownianValue_at (H:=E) (ι:=ι) hab (mono (Nat.le_succ j)))
    exact (((mg j).comp ih).mono (F.mono (mono (Nat.le_succ j))) le_rfl).add (z.const_smul σ)

private theorem coords_measurable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] (k : ℕ)
    (Y : ℕ → A → B) (m : ∀ i : Fin (k+1), Measurable (Y i)) :
    Measurable (fun w (i : Fin (k+1)) => Y i w) := measurable_pi_iff.mpr m

/-- Finite ordered nodal law of an Euler scheme on the actual dyadic Wiener
filtration. One and the same formula covers either channel start and drift. -/
theorem gaussianEuler_law (μ : Measure E) [IsProbabilityMeasure μ] (q : E→ℝ) (mQ : Measurable q)
    (law : μ=volume.withDensity (fun x => ENNReal.ofReal (q x)))
    (g : ℕ→E→E) (mg : ∀ j,Measurable (g j)) {σ : ℝ} (hσ : σ≠0) (hab : a<b) (n : ℕ) :
    let P := μ.prod (vectorPathLaw hab.le ι)
    let c := σ*sqrt (dyadicMeshWidth a b n)
    P.map (fun w (i : Fin (2^n+1)) => gaussianEuler g σ hab.le n i w) =
      volume.withDensity (skeletonDensity q g c (2^n)) := by
  intro P c
  let h := dyadicMeshWidth a b n
  let u := node hab.le n
  let X := gaussianEuler g σ hab.le n
  let Z := fun j w => (sqrt h)⁻¹ • brownianVectorIncrement (H:=E) (ι:=ι) (u j) (u (j+1)) w
  let F := brownianHistoryFiltration (H:=E) (ι:=ι) hab.le
  have mono : Monotone u := fun _ _ h => monotone_dyadicMeshPoint hab.le n (min_le_min_right _ h)
  have hp : 0<h := div_pos (sub_pos.mpr hab) (by positivity)
  have sh : sqrt h≠0 := (sqrt_pos.mpr hp).ne'
  have mX j : Measurable[F (u j)] (X j) := gaussianEuler_adapted g mg σ hab.le n j
  have mz j : Measurable (Z j) := (measurable_brownianVectorIncrement (H:=E) (ι:=ι) (u j) (u (j+1))).const_smul ((sqrt h)⁻¹)
  have mf j (hj : j<2^n) :
      IndepFun (fun w (i : Fin (j+1)) => X i w) (Z j) P ∧ P.map (Z j)=stdGaussian E := by
    have mx : Measurable[F (u j)] (fun w (i : Fin (j+1)) => X i w) := @coords_measurable _ _ (F (u j)) _ j X
      fun i => (mX i).mono (F.mono (mono (Nat.le_of_lt_succ i.2))) le_rfl
    have width : (u (j+1)).val-(u j).val=h := node_width hab.le n j hj
    have lt : u j < u (j+1) := by change (u j).val < (u (j+1)).val;linarith
    have fact := window_brownian_fresh (ι:=ι) hab.le μ lt (fun w (i : Fin (j+1)) => X i w) mx
    dsimp only at fact
    rw [width] at fact
    exact fact
  have init : P.map (X 0)=volume.withDensity (fun x => ENNReal.ofReal (q x)) := by
    change (μ.prod (vectorPathLaw hab.le ι)).map Prod.fst=_
    rw [Measure.map_fst_prod,measure_univ,one_smul,law]
  have step (j : ℕ) (_ : j<2^n) (w : Ω) : X (j+1) w=g j (X j w)+c • Z j w := by
    change g j (X j w)+σ • _=g j (X j w)+(σ*sqrt h) • ((sqrt h)⁻¹ • _)
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ sh,mul_one]
  exact skeleton_density (N:=2^n) P q mQ g mg (s:=c) (mul_ne_zero hσ sh) X Z
    (fun j => (mX j).mono (F.le _) le_rfl) mz init step (fun j hj => (mf j hj).1) (fun j hj => (mf j hj).2) (2^n) le_rfl

theorem physical_euler_eq (π₀ : Measure E) [IsProbabilityMeasure π₀] (η : ℝ) (hab : a≤b) (n j : ℕ) (w : Ω) :
    eulerState π₀ η hab n j w = gaussianEuler
      (fun k x => x+dyadicMeshWidth a b n • reverseDrift π₀ η (node hab n k) x) (sqrt (2*η)) hab n j w := by
  induction j with
  | zero => simp [eulerState,finiteVariation,forcedNoise,gaussianEuler]
  | succ k ih =>
    rw [gaussianEuler,←ih]
    have eq := euler_step π₀ η hab n k w
    rw [sub_eq_iff_eq_add.mp eq];abel

end SqrtDiffusion.November.CorrectedDriver
