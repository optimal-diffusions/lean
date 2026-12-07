import SqrtDiffusion.Algorithm.DigestionOuterConfidence
import SqrtDiffusion.Algorithm.DigestionLocalTuning

/-! Freeze the Table 1 constants before confidence and problem data. The
only choice of step size is a simultaneous minimum of fixed positive
selector, persistence, and local analytic reserves. -/
noncomputable section
open SqrtDiffusion.Posterior
open SqrtDiffusion.NovemberGridPadding.SinglePath
namespace SqrtDiffusion.Algorithm.Digestion

def nativeBankSmallA : ℝ :=
  min (1/(32*nativeBankRadiusCoefficient 17)) ((1/32:ℝ)/8)

def nativeBankSmallB : ℝ :=
  (1/8:ℝ)^2/(72^2*2*nativeBankMomentConstant*nativeBankRadiusCoefficient 17)

theorem nativeBankRadiusCoefficient_pos : 0 < nativeBankRadiusCoefficient 17 := by
  have hk := (conditioningRadiusCoefficient_control (C₀:=17) (rate:=2)
    (by norm_num : (0:ℝ)<1/32)).1
  unfold nativeBankRadiusCoefficient
  positivity

theorem nativeBankSmallA_pos : 0 < nativeBankSmallA := by
  unfold nativeBankSmallA
  have h := nativeBankRadiusCoefficient_pos
  exact lt_min (by positivity) (by norm_num)

theorem nativeBankSmallB_pos : 0 < nativeBankSmallB := by
  unfold nativeBankSmallB
  have hs := nativeBankRadiusCoefficient_pos
  have hM := nativeBankMomentConstant_pos
  positivity

abbrev nativeCapGuard : ℕ := 4000001
abbrev nativeCapCoefficient : ℝ := 2*(2*(nativeCapGuard:ℝ)+3)
abbrev nativeOccupationCoefficient : ℝ := 48640000000000

def LocalTuning.nativeTable (T : LocalTuning) : FixedTableConstants where
  cSigma := T.sigmaScale
  CK := nativeCapCoefficient
  CO := nativeOccupationCoefficient
  Ca := T.ca⁻¹
  Cclip := T.clip
  Csel := 1
  CJ := T.CJ
  Cr := T.Cr
  Cm := T.Cm

theorem LocalTuning.nativeTable_install (T : LocalTuning) (C ds ε δ η : ℝ) :
    T.nativeTable.install C ds ε δ η =
      T.parameters ds ε δ η C nativeCapCoefficient nativeOccupationCoefficient 1 := rfl

structure NativeTablePredata where
  tuning : LocalTuning
  bankSmallA : 4*tuning.sigmaScale ≤ nativeBankSmallA
  bankSmallB : 4*tuning.sigmaScale ≤ nativeBankSmallB
  persistenceSmall : 16*tuning.sigmaScale ≤ (1/16200000:ℝ)^2

theorem exists_native_table_predata : Nonempty NativeTablePredata := by
  let room := min (nativeBankSmallA/4) (min (nativeBankSmallB/4) ((1/16200000:ℝ)^2/16))
  have hR : 0 < room := by
    unfold room
    exact lt_min (div_pos nativeBankSmallA_pos (by norm_num))
      (lt_min (div_pos nativeBankSmallB_pos (by norm_num)) (by norm_num))
  obtain ⟨T, hT⟩ := exists_localTuning_below hR
  have hA := hT.trans (min_le_left (nativeBankSmallA/4) _)
  have hB := hT.trans ((min_le_right (nativeBankSmallA/4) _).trans (min_le_left (nativeBankSmallB/4) _))
  have hP := hT.trans ((min_le_right (nativeBankSmallA/4) _).trans
    (min_le_right (nativeBankSmallB/4) ((1/16200000:ℝ)^2/16)))
  exact ⟨⟨T,by linarith only [hA],by linarith only [hB],by linarith only [hP]⟩⟩

end SqrtDiffusion.Algorithm.Digestion
