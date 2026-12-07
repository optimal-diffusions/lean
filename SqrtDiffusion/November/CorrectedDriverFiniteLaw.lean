import SqrtDiffusion.November.CorrectedDriverSkeletonRatio

set_option warningAsError true
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory Real Set Filter
open SqrtDiffusion.Channel SqrtDiffusion.Diffusion SqrtDiffusion.Diffusion.Brownian
open scoped ENNReal Topology
noncomputable section
namespace SqrtDiffusion.November.CorrectedDriver
variable {ι : Type*} [Fintype ι] {a b : ℝ}
local notation "E" => EuclideanSpace ℝ ι
local notation "Ω" => E × VectorPath a b ι
local notation "Space" n => (Fin (2^n+1) → E)
variable (π₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure π₀]

private theorem measurable_slice {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (K : ℝ × A → B) (m : Measurable K) (u : ℝ) : Measurable (fun x => K (u,x)) :=
  m.comp (measurable_const.prodMk measurable_id)

theorem measurable_forwardMean (h₂ : MemLp id 2 π₀) (η : ℝ) (hab : a≤b) (n j : ℕ) :
    Measurable (forwardMean π₀ η hab n j) := by
  let K : ℝ × E → E := fun p => reverseDrift π₀ η p.1 p.2
  have m := measurable_slice K (measurable_reverseDrift_joint π₀ h₂ η) (node hab n j).val
  exact measurable_id.add (m.const_smul (dyadicMeshWidth a b n))

theorem measurable_backwardMean (h₂ : MemLp id 2 π₀) (η : ℝ) (hab : a≤b) (n j : ℕ) :
    Measurable (backwardMean π₀ η hab n j) := by
  let K : ℝ × E → E := fun p => posteriorMean π₀ p.1 p.2
  have m := measurable_slice K (continuous_posteriorMean_joint π₀ h₂).measurable (node hab n (2^n-j)).val
  exact measurable_id.add ((m.neg.add ((m.sub measurable_id).const_smul η)).const_smul (dyadicMeshWidth a b n))

private theorem density_measurable (t : ℝ) : Measurable (outputDensity π₀ t) :=
  measurable_slice (fun p : ℝ×E => outputDensity π₀ p.1 p.2) (measurable_outputDensity π₀) t

private theorem log_meas {q : E→ℝ} (mq : Measurable q) {g : ℕ→E→E} (mg : ∀ j,Measurable (g j)) (c : ℝ) (N : ℕ) :
    Measurable (logSkeleton q g c N) := by
  apply ((mq.comp (measurable_pi_apply 0)).log).add
  apply Finset.measurable_fun_sum
  intro i _
  exact ((noiseDensity_measurable _).comp
    ((measurable_pi_apply i.succ).sub ((mg i).comp (measurable_pi_apply i.castSucc)))).log

def forwardNodes (η : ℝ) (hab : a≤b) (n : ℕ) (w : Ω) (i : Fin (2^n+1)) :=
  eulerState π₀ η hab n i w

def reversedNodes (η : ℝ) (hab : a≤b) (n : ℕ) (w : Ω) (i : Fin (2^n+1)) :=
  gaussianEuler (backwardMean π₀ η hab n) (sqrt (2*η)) hab n i.rev w

def logQuotient (η : ℝ) (hab : a≤b) (n : ℕ) (x : Space n) :=
  let c := sqrt (2*η)*sqrt (dyadicMeshWidth a b n)
  logSkeleton (outputDensity π₀ a) (forwardMean π₀ η hab n) c (2^n) x -
    logSkeleton (outputDensity π₀ b) (backwardMean π₀ η hab n) c (2^n) (fun i => x i.rev)

private def nodeRev (N : ℕ) := MeasurableEquiv.piCongrLeft (fun _ : Fin (N+1) => E) Fin.revPerm

omit [Fintype ι] in
private theorem rev_apply (N : ℕ) (x : Fin (N+1)→E) :
    nodeRev N x=fun i => x i.rev := by
  funext i
  simpa only [nodeRev,Fin.revPerm_apply,Fin.rev_rev] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin (N+1) => E) Fin.revPerm x i.rev)

omit [Fintype ι] in
private theorem rev_symm_apply (N : ℕ) (x : Fin (N+1)→E) :
    (nodeRev N).symm x=fun i => x i.rev := by
  apply (nodeRev N).injective
  rw [MeasurableEquiv.apply_symm_apply,rev_apply];simp

theorem logQuotient_measurable (h₂ : MemLp id 2 π₀) (η : ℝ) (hab : a≤b) (n : ℕ) :
    Measurable (logQuotient π₀ η hab n) :=
  (log_meas (density_measurable π₀ a) (measurable_forwardMean π₀ h₂ η hab n) _ _).sub
    ((log_meas (density_measurable π₀ b) (measurable_backwardMean π₀ h₂ η hab n) _ _).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.rev))

theorem forwardNodes_measurable (h₂ : MemLp id 2 π₀) (η : ℝ) (hab : a≤b) (n : ℕ) :
    Measurable (forwardNodes π₀ η hab n) := measurable_pi_iff.mpr fun i =>
      (euler_adapted π₀ h₂ η hab n i).mono ((brownianHistoryFiltration hab).le _) le_rfl

/-- On the full finite nodal space, the reversed Euler law from the opposite
channel is the actual forward law weighted by exp(-logQuotient). -/
theorem reversedNodes_law (h₂ : MemLp id 2 π₀) {η : ℝ} (ep : 0<η) (hab : a<b) (n : ℕ) :
    let Pf := (outputLaw π₀ a).prod (vectorPathLaw hab.le ι)
    let Pb := (outputLaw π₀ b).prod (vectorPathLaw hab.le ι)
    Pb.map (reversedNodes π₀ η hab.le n) =
      (Pf.map (forwardNodes π₀ η hab.le n)).withDensity
        (fun x => ENNReal.ofReal (exp (-(logQuotient π₀ η hab.le n x)))) := by
  intro Pf Pb
  let N := 2^n
  let σ := sqrt (2*η)
  have sp : σ≠0 := (sqrt_pos.mpr (by positivity)).ne'
  let c := σ*sqrt (dyadicMeshWidth a b n)
  have cp : c≠0 := mul_ne_zero sp (sqrt_pos.mpr (div_pos (sub_pos.mpr hab) (by positivity))).ne'
  let f := forwardMean π₀ η hab.le n
  let g := backwardMean π₀ η hab.le n
  let sf := skeletonDensity (outputDensity π₀ a) f c N
  let sb := skeletonDensity (outputDensity π₀ b) g c N
  let Y := fun w (i : Fin (N+1)) => gaussianEuler g σ hab.le n i w
  have mf := measurable_forwardMean π₀ h₂ η hab.le n
  have mg := measurable_backwardMean π₀ h₂ η hab.le n
  have yM : Measurable Y := measurable_pi_iff.mpr fun i =>
    (gaussianEuler_adapted g mg σ hab.le n i).mono ((brownianHistoryFiltration hab.le).le _) le_rfl
  have eqF : Pf.map (forwardNodes π₀ η hab.le n)=volume.withDensity sf := by
    have eq : forwardNodes π₀ η hab.le n=(fun w (i : Fin (N+1)) => gaussianEuler f σ hab.le n i w) := by
      funext w i;exact physical_euler_eq π₀ η hab.le n i w
    rw [eq];exact gaussianEuler_law (outputLaw π₀ a) (outputDensity π₀ a) (density_measurable π₀ a)
      (outputLaw_eq_withDensity π₀ a) f mf sp hab n
  have eqB : Pb.map Y=volume.withDensity sb := gaussianEuler_law (outputLaw π₀ b) (outputDensity π₀ b)
    (density_measurable π₀ b) (outputLaw_eq_withDensity π₀ b) g mg sp hab n
  let e := nodeRev (ι:=ι) N
  have eqR : reversedNodes π₀ η hab.le n=e ∘ Y := by funext w;exact (rev_apply N (Y w)).symm
  have mSf : Measurable sf := measurable_skeletonDensity _ (density_measurable π₀ a) _ mf c N
  have mSb := measurable_skeletonDensity _ (density_measurable π₀ b) _ mg c N
  have me : Measurable (fun x => ENNReal.ofReal (exp (-(logQuotient π₀ η hab.le n x)))) := (logQuotient_measurable π₀ h₂ η hab.le n).neg.exp.ennreal_ofReal
  have ev : (volume : Measure (Fin (N+1)→E)).map e=volume := (volume_measurePreserving_piCongrLeft (fun _ : Fin (N+1) => E) Fin.revPerm).map_eq
  rw [eqR,←Measure.map_map e.measurable yM,eqB,map_withDensity_equiv _ e sb mSb,
    ev,eqF,←withDensity_mul volume (f:=sf) (g:=fun x => ENNReal.ofReal (exp (-(logQuotient π₀ η hab.le n x)))) mSf me]
  congr 1;funext x
  change sb ((nodeRev N).symm x) = sf x* _
  rw [rev_symm_apply]
  dsimp only [sb,sf]
  rw [skeletonDensity_log (outputDensity_pos π₀ b) _ cp,skeletonDensity_log (outputDensity_pos π₀ a) _ cp,←ENNReal.ofReal_mul (exp_pos _).le,←exp_add]
  congr 2
  dsimp only [logQuotient,f,g,c,σ,N];ring

theorem logQuotient_forward_ae {D η : ℝ} (hD : 0≤D) (hm : (∫⁻ z,ENNReal.ofReal (‖z‖^2) ∂π₀)≤ENNReal.ofReal D)
    (ep : 0<η) (hab : a<b) :
    ∀ᵐ w ∂(outputLaw π₀ a).prod (vectorPathLaw hab.le ι),
      Tendsto (fun n => logQuotient π₀ η hab.le n (forwardNodes π₀ η hab.le n w)) atTop (𝓝 0) := by
  filter_upwards [sum_log_cellRatio_ae π₀ hD hm ep hab] with w hw
  apply hw.congr'
  filter_upwards with n
  rw [show logQuotient π₀ η hab.le n (forwardNodes π₀ η hab.le n w)=_ from ordered_log_ratio π₀ ep hab n _]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

end SqrtDiffusion.November.CorrectedDriver
