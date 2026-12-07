import SqrtDiffusion.November.PersistenceEulerOccupationLimit
import Mathlib.Analysis.SpecialFunctions.Bernstein

open MeasureTheory ProbabilityTheory Real Set Filter Function
open SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped Topology unitInterval
noncomputable section
namespace SqrtDiffusion.November
variable {ι U : Type*} [Fintype ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "Path" T => VectorPath 0 T ι
local notation "Hist" => WindowHistory E

def persistenceNode (X : (k : ℕ) → Hist k → E) (i : ℕ) : (n : ℕ) → Hist n → E
  | 0,w => X 0 w
  | n+1,w => if i=n+1 then X (n+1) w else persistenceNode X i n w.1

omit [Fintype ι] in
theorem measurable_persistenceNode (X : (k : ℕ) → Hist k → E) (mX : ∀ k,Measurable (X k)) (i n : ℕ) :
    Measurable (persistenceNode X i n) := by
  induction n with
  | zero => exact mX 0
  | succ n ih =>
    by_cases h : i=n+1
    · simpa only [persistenceNode,ite_eq_left h] using mX (n+1)
    · change Measurable (fun w : Hist n × E => if i=n+1 then X (n+1) w else persistenceNode X i n w.1)
      simp only [ite_eq_right h];exact ih.comp measurable_fst

omit [Fintype ι] in
theorem persistenceNode_observed (X : (k : ℕ) → Hist k → E) {Ω : Type*} (inc : ℕ → Ω → E)
    (i n : ℕ) (h : i≤n) (w : Ω) :
    persistenceNode X i n (persistenceObserved inc n w)=X i (persistenceObserved inc i w) := by
  induction n with
  | zero => obtain rfl : i=0 := Nat.eq_zero_of_le_zero h;rfl
  | succ n ih =>
    by_cases e : i=n+1
    · subst i;simp [persistenceNode]
    · simpa only [persistenceNode,ite_eq_right e,persistenceObserved] using ih (by omega)

omit [Fintype ι] in
theorem persistenceNode_recenter (X Y : (k : ℕ) → Hist k → E) (v : (k : ℕ) → Hist k → E)
    (eq : ∀ k w,Y k (persistenceRecenter v k w)=X k w) (i n : ℕ) (w : Hist n) :
    persistenceNode Y i n (persistenceRecenter v n w)=persistenceNode X i n w := by
  induction n with
  | zero => exact eq 0 w
  | succ n ih =>
    by_cases h : i=n+1
    · simpa only [persistenceNode,ite_eq_left h] using eq (n+1) w
    · simpa only [persistenceNode,ite_eq_right h,persistenceRecenter] using ih w.1

def persistenceBernstein (N : ℕ) (y : Fin (N+1) → E) : C(I,E) :=
  ⟨fun x => ∑ k : Fin (N+1),bernstein N k x • y k,by fun_prop⟩

theorem persistenceBernstein_le (N : ℕ) (y z : Fin (N+1) → E) {ε : ℝ} (he : 0≤ε) (err : ∀ k,‖y k-z k‖≤ε) :
    ‖persistenceBernstein N y-persistenceBernstein N z‖≤ε := by
  apply (ContinuousMap.norm_le _ he).mpr
  intro x
  change ‖(∑ k : Fin (N+1),bernstein N k x • y k)-(∑ k : Fin (N+1),bernstein N k x • z k)‖≤ε
  rw [←Finset.sum_sub_distrib]
  simp_rw [←smul_sub]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (g:=fun k : Fin (N+1) => bernstein N k x*ε) (fun k _ => ?_)).trans_eq
  · rw [←Finset.sum_mul,bernstein.probability,one_mul]
  · rw [norm_smul,Real.norm_of_nonneg bernstein_nonneg]
    exact mul_le_mul_of_nonneg_left (err k) bernstein_nonneg

def persistenceUnitToTime {T : ℝ} (ht : 0≤T) : C(I,Icc (0:ℝ) T) :=
  ⟨fun x => ⟨T*x.val,mul_nonneg ht x.2.1,by simpa using mul_le_mul_of_nonneg_left x.2.2 ht⟩,by fun_prop⟩

def persistenceTimeToUnit {T : ℝ} (ht : 0<T) : C(Icc (0:ℝ) T,I) :=
  ⟨fun x => ⟨x.val/T,div_nonneg x.2.1 ht.le,(div_le_one ht).mpr x.2.2⟩,by fun_prop⟩

def persistenceSamplePath {T : ℝ} (ht : 0<T) (X : (k : ℕ) → Hist k → E) (N : ℕ) (w : Hist N) : Path T :=
  (persistenceBernstein N (fun k => persistenceNode X k N w)).comp (persistenceTimeToUnit ht)

theorem measurable_persistenceSamplePath {T : ℝ} (ht : 0<T) (X : (k : ℕ) → Hist k → E)
    (m : ∀ k,Measurable (X k)) (N : ℕ) : Measurable (persistenceSamplePath ht X N) := by
  apply ContinuousMap.measurable_iff_eval.mpr;intro t
  change Measurable (fun w => ∑ k : Fin (N+1),bernstein N k (persistenceTimeToUnit ht t) • persistenceNode X k N w)
  exact Finset.measurable_fun_sum _ (fun (k : Fin (N+1)) _ => (measurable_persistenceNode X m k N).const_smul (bernstein N k (persistenceTimeToUnit ht t)))

set_option maxHeartbeats 800000 in
theorem persistenceSamplePath_limit {T : ℝ} (ht : 0<T) {b : ℝ → E → E} (hb : PersistenceField b T)
    (z : E) (noiseScale : ℝ) (w : U × Path T) :
    let W := persistenceNoisePath ht.le z noiseScale w.2
    let Y n := persistenceEulerState b (dyadicMeshPoint 0 T n) (dyadicMeshWidth 0 T n) (noiseScale*sqrt (dyadicMeshWidth 0 T n)) z
    Tendsto (fun n => persistenceSamplePath ht (Y n) (2^n) (persistenceObserved (persistenceObsCell ht.le n) (2^n) w))
      atTop (𝓝 (persistenceSolve ht.le hb W)) := by
  intro W Y
  let X := persistenceSolve ht.le hb W
  let f := X.comp (persistenceUnitToTime ht.le)
  let t := persistenceTimeToUnit ht
  let orig := fun n => (bernsteinApproximation (2^n) f).comp t
  have eq : f.comp t=X := by ext v : 1;change X _=X _;congr 1;ext;change T*(v.val/T)=v.val;field_simp
  have good : Tendsto orig atTop (𝓝 X) := by
    rw [←eq]
    exact (ContinuousMap.continuous_precomp t).continuousAt.tendsto.comp
      ((bernsteinApproximation_uniform f).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(2:ℕ))))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [persistenceEuler_uniform ht.le hb W (half_pos he), (Metric.tendsto_nhds.mp good (ε/2) (half_pos he))] with n hn bn
  let obs := persistenceObserved (persistenceObsCell ht.le n) (2^n) w
  let y := fun k : Fin (2^n+1) => persistenceNode (Y n) k (2^n) obs
  have correct (k : Fin (2^n+1)) : persistenceNode (Y n) k (2^n) obs =
      persistenceEuler b T (forcingExtension ht.le W) n k := by
    rw [persistenceNode_observed _ _ _ _ k.is_le w]
    exact persistenceObserved_state ht b z noiseScale n k k.is_le w
  have near : ‖persistenceBernstein (2^n) y-bernsteinApproximation (2^n) f‖≤ε/2 := by
    have exactNodes : bernsteinApproximation (2^n) f=persistenceBernstein (2^n) (fun k => f (bernstein.z k)) := by
      ext x : 1;exact bernsteinApproximation.apply _ _ _
    rw [exactNodes]
    apply persistenceBernstein_le _ _ _ (half_pos he).le
    intro k
    have h := hn k k.is_le
    have e : (persistenceUnitToTime ht.le (bernstein.z k)).val=dyadicMeshPoint 0 T n k := by
      dsimp [persistenceUnitToTime,bernstein.z,dyadicMeshPoint];push_cast;ring
    dsimp only [y]
    rw [correct]
    change ‖_-X (persistenceUnitToTime ht.le (bernstein.z k))‖≤_
    have ht' := (persistenceUnitToTime ht.le (bernstein.z k)).2
    rw [←forcingExtension_of_mem ht.le X ht',e]
    exact h.le
  apply (dist_triangle _ (orig n) X).trans_lt
  apply lt_of_le_of_lt (add_le_add ?_ (le_rfl (a:=dist (orig n) X))) (show ε/2+dist (orig n) X<ε by linarith)
  rw [dist_eq_norm]
  change ‖(persistenceSamplePath ht (Y n) (2^n) obs)-(orig n)‖≤ε/2
  apply (ContinuousMap.norm_le _ (half_pos he).le).mpr
  intro r
  exact (ContinuousMap.norm_le _ (half_pos he).le).mp near (t r)

end SqrtDiffusion.November
