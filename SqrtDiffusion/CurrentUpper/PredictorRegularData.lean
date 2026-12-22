import SqrtDiffusion.CurrentUpper.PredictorCalibration

/-! Direct source regularity supplies startup and actual square-stencil
consistency for the literal calibrated mesh. -/
noncomputable section
namespace SqrtDiffusion.CurrentUpper
open MeasureTheory Set SqrtDiffusion.Posterior SqrtDiffusion.Predictor SqrtDiffusion.Predictor.NovemberCausal
open SqrtDiffusion.NovemberGridPadding.SinglePath
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- The physical startup boundary equals the source h 2^-J exactly. -/
theorem elapsedTime_startup (H : ℝ) {m : ℕ} (hm : 0<m) (J : ℕ) :
    elapsedTime H m J m=H*(1/2:ℝ)^J := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have he : normalizedTime m m=gridCoord m 1 0 := by
    simpa only [gridIndex,one_mul,add_zero] using normalizedTime_index hm 1 hm
  rw [elapsedTime,he]
  simp only [gridCoord,one_ne_zero,ite_false,blockScale_one,Nat.cast_zero,add_zero,one_mul]
  unfold timeUnit
  rw [div_pow,one_pow]
  field_simp [hmR]

/-- Normalize the already proved physical exact-data consistency to the
literal stored earlier stencil, without a second interpolation error. -/
theorem regular_stencil_consistency
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h ell D lev Creg Cm : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (hC : 1≤Creg) (hCm : 4*Creg≤Cm)
    (z : EuclideanSpace ℝ ι) (hz : RegularPoint prior (s:=s) hDprior hmom hh ell D lev Creg z)
    {m J r i : ℕ} (hm : 0<m) (hr : 0<r) (hstencil : 2*r^2 ≤ m)
    (hmesh : Cm*(r:ℝ)^2≤m) (hi : m ≤ i) (hiN : i<(J+1)*m)
    {θ : ℝ} (hθ : θ∈Icc (0:ℝ) 1) :
    let mesh := squareMesh h m J r hm hstencil
    let v := exactCenteredVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    ‖vectorInterpolate SquareSpaced.node (fun j => v (mesh.time (mesh.stencil i j))) θ-
      v (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ)‖≤24*Real.sqrt lev*(1/2:ℝ)^r := by
  intro mesh v
  have hc := regular_quadratic_consistency prior hDprior hmom hh hC hCm z hz hm hr hmesh hi hiN hθ.1 hθ.2
  have hstep : mesh.time (i+1)-mesh.time i≠0 := ne_of_gt (sub_pos.2 (elapsedTime_lt_succ hh hm J i))
  dsimp only at hc
  change ‖vectorInterpolate (fun j => mesh.time i+(mesh.time (i+1)-mesh.time i)*SquareSpaced.node j)
    (fun j => v (mesh.time i+(mesh.time (i+1)-mesh.time i)*SquareSpaced.node j))
    (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ)-
    v (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ)‖≤24*Real.sqrt lev*(1/2:ℝ)^r at hc
  rw [SquareSpaced.interpolate_affine _ _ _ _ hstep] at hc
  have htime (j : Fin (r+1)) : mesh.time (mesh.stencil i j)=
      mesh.time i+(mesh.time (i+1)-mesh.time i)*SquareSpaced.node j := by
    have hs := (squareStencil_spec h (J:=J) hm hstencil hi j).2
    change elapsedTime h m J (squareStencilIndex m i j)=
      elapsedTime h m J i+(elapsedTime h m J (i+1)-elapsedTime h m J i)*SquareSpaced.node j
    rw [hs]
    unfold SquareSpaced.node
    ring
  simp_rw [htime]
  exact hc

/-- The literal calibrated source mesh has both exact numerical accuracy
margins; only the regularity hypotheses and admissible scalar ell eta h D
bound are used to obtain the actual velocity estimates. -/
theorem source_regular_numerical_controls (T : SourcePredictorTuning)
    (prior : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure prior]
    {Dprior s h ell D lev η : ℝ} (hDprior : 0≤Dprior)
    (hmom : (∫⁻ x,ENNReal.ofReal (‖x‖^2) ∂prior)≤ENNReal.ofReal Dprior)
    (hh : 0<h) (hell : 0≤ell) (hD : 0≤D) (hlev : 0≤lev)
    (hη : 0<η) (hη1 : η≤1) (hsmall : ell*η*h*D≤1)
    (z : EuclideanSpace ℝ ι)
    (hz : RegularPoint prior (s:=s) hDprior hmom hh ell D lev
      (sourceRegularityCoefficient T.tuning.analytic.amp) z) :
    let r := Nat.ceil (T.tuning.Cr*Real.log (Real.exp 1/η))
    let J := paperPaidDepth T.tuning.CJ η
    let m := paperPaidRows T.tuning.Cr T.tuning.Cm η
    let H := T.tuning.mesh hη hη1
    let mesh := squareMesh h m J r H.2.2.1 H.2.2.2.1
    let v := exactCenteredVelocity prior hDprior hmom (le_add_of_nonneg_right (a:=s) hh.le) z
    (∀ t∈Icc (0:ℝ) (mesh.time m),‖v t‖≤Real.sqrt (η*lev)/800) ∧
    (∀ i<(J+1)*m,m ≤ i → ∀ θ∈Icc (0:ℝ) 1,
      ‖vectorInterpolate SquareSpaced.node (fun j => v (mesh.time (mesh.stencil i j))) θ-
        v (mesh.time i+(mesh.time (i+1)-mesh.time i)*θ)‖≤Real.sqrt (η*lev)/16) := by
  intro r J m H mesh v
  have hC := (sourceRegularityCoefficient_bounds T.tuning.analytic.amp_pos).1
  have hm := H.2.2.1
  have hr := H.1
  have hstencil := H.2.2.2.1
  have hmesh : T.tuning.Cm*(r:ℝ)^2≤m := Nat.le_ceil _
  have hmargin := T.consistency_margins hη hη1 hlev
  constructor
  · intro t ht
    have ht' : t∈Icc (0:ℝ) (h*(1/2:ℝ)^J) := by
      change t∈Icc (0:ℝ) (elapsedTime h m J m) at ht
      rw [elapsedTime_startup h hm J] at ht
      exact ht
    exact (regular_startup_consistency prior hDprior hmom hh hell hD
      (zero_le_one.trans hC) hη hη1 hsmall z hz J ht').trans hmargin.1
  · intro i hi hmi θ hθ
    exact (regular_stencil_consistency prior hDprior hmom hh hC T.cmreg z hz hm hr hstencil
      hmesh hmi hi hθ).trans hmargin.2

end SqrtDiffusion.CurrentUpper
