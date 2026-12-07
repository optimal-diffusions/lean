import SqrtDiffusion.November.PersistenceEulerHistory

open MeasureTheory ProbabilityTheory Real Set Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι] [MeasurableSpace U]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι
local notation "Hist" => WindowHistory E

def persistenceObserved {Ω : Type*} (inc : ℕ → Ω → E) : (j : ℕ) → Ω → Hist j
  | 0,_ => PUnit.unit
  | j+1,w => (persistenceObserved inc j w,inc j w)

def persistenceObsTime {T : ℝ} (ht : 0≤T) (n j : ℕ) : Icc 0 T :=
  ⟨dyadicMeshPoint 0 T n (min j (2^n)),dyadicMeshPoint_mem ht _ _ (min_le_right _ _)⟩

def persistenceObsCell {T : ℝ} (ht : 0≤T) (n j : ℕ) (w : U × Path T) :=
  (sqrt (dyadicMeshWidth 0 T n))⁻¹ • (w.2 (persistenceObsTime ht n (j+1))-w.2 (persistenceObsTime ht n j))

theorem persistenceObserved_law {T : ℝ} (ht : 0<T) (μ : Measure U) [IsProbabilityMeasure μ] (n j : ℕ) (hj : j≤2^n) :
    (μ.prod (vectorPathLaw ht.le ι)).map (persistenceObserved (persistenceObsCell ht.le n) j) = windowHistoryReference ι j := by
  let t := persistenceObsTime ht.le n
  let g := persistenceObsCell (U:=U) (ι:=ι) ht.le n
  let F := brownianHistoryFiltration (H:=U) (ι:=ι) ht.le
  let P := μ.prod (vectorPathLaw ht.le ι)
  have mono : Monotone t := fun _ _ h => monotone_dyadicMeshPoint ht.le n (min_le_min_right _ h)
  have mg i : Measurable[F (t (i+1))] (g i) := ((measurable_brownianValue_at ht.le le_rfl).sub
    (measurable_brownianValue_at ht.le (mono (Nat.le_succ i)))).const_smul ((sqrt (dyadicMeshWidth 0 T n))⁻¹)
  have mh i : Measurable[F (t i)] (persistenceObserved g i) := by
    induction i with
    | zero => exact measurable_const
    | succ k ih => exact (ih.mono (F.mono (mono (Nat.le_succ k))) le_rfl).prodMk (mg k)
  induction j with
  | zero =>
    change P.map (fun _ => PUnit.unit)=Measure.dirac _
    simp
  | succ j ih =>
    have step : (t (j+1)).val-(t j).val=dyadicMeshWidth 0 T n := by
      simp only [t,persistenceObsTime,min_eq_left hj,min_eq_left (Nat.le_of_succ_le hj),dyadicMeshPoint_succ_sub]
    have pos : 0<dyadicMeshWidth 0 T n := by dsimp [dyadicMeshWidth];positivity
    have lt : t j<t (j+1) := by change (t j).val<(t (j+1)).val;linarith
    obtain ⟨ind,law⟩ := window_brownian_fresh ht.le μ lt (persistenceObserved g j) (mh j)
    simp only [step] at ind law
    have m := (mh j).mono (F.le _) le_rfl
    have m' := (mg j).mono (F.le _) le_rfl
    change IndepFun (persistenceObserved g j) (g j) P at ind
    have eq := (indepFun_iff_map_prod_eq_prod_map_map m.aemeasurable m'.aemeasurable).mp ind
    change P.map (g j)=stdGaussian E at law
    change P.map (fun w => (persistenceObserved g j w,g j w))=_
    rw [eq,law,ih (Nat.le_of_succ_le hj)]
    rfl

omit [MeasurableSpace U] in
theorem persistenceObserved_state {T : ℝ} (ht : 0<T) (b : ℝ → E → E) (z : E) (σ : ℝ)
    (n j : ℕ) (hj : j≤2^n) (w : U × Path T) :
    let d := dyadicMeshWidth 0 T n
    let t := dyadicMeshPoint 0 T n
    persistenceEulerState b t d (σ*sqrt d) z j (persistenceObserved (persistenceObsCell ht.le n) j w)=
      persistenceEuler b T (forcingExtension ht.le (persistenceNoisePath ht.le z σ w.2)) n j := by
  intro d t
  let q := fun i => persistenceObsTime ht.le n i
  let noise := persistenceNoisePath ht.le z σ w.2
  have atnode i (hi : i≤2^n) : forcingExtension ht.le noise (t i)=z+σ • (w.2 (q i)-w.2 ⟨0,le_rfl,ht.le⟩) := by
    rw [forcingExtension_of_mem _ _ (dyadicMeshPoint_mem ht.le n i hi)]
    simp only [q,persistenceObsTime,min_eq_left hi]
    rfl
  induction j with
  | zero =>
    change z=forcingExtension ht.le noise 0
    rw [forcingExtension_of_mem _ _ ⟨le_rfl,ht.le⟩]
    simp [noise,persistenceNoisePath]
  | succ j ih =>
    have jj := Nat.le_of_succ_le hj
    change _+(σ*sqrt d) • (persistenceObsCell ht.le n j w)+d • _=
      _+(forcingExtension ht.le noise (t (j+1))-forcingExtension ht.le noise (t j))+d • _
    simp only [persistenceObserved] at *
    rw [ih jj,atnode _ hj,atnode _ jj]
    change _+(σ*sqrt d) • ((sqrt d)⁻¹ • (w.2 (q (j+1))-w.2 (q j)))+_=_
    have sd : sqrt d≠0 := (sqrt_pos.mpr (by dsimp [d,dyadicMeshWidth];positivity)).ne'
    rw [smul_smul,mul_assoc,mul_inv_cancel₀ sd,mul_one,smul_sub]
    simp only [smul_sub];abel

end SqrtDiffusion.November
