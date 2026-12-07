import SqrtDiffusion.Algorithm.V3KLAuxSampler
import SqrtDiffusion.Algorithm.V3KLAuxEnergy
import SqrtDiffusion.Algorithm.V3KLAuxLocal
import SqrtDiffusion.Algorithm.V3KLAssembly

/-! # `prop:auxiliary-kl` for the concrete auxiliary sampler

`docs/implementation/V3-kl-aux.md`.  `auxiliary_kl_v3` proves `AuxSamplerStatement` for the concrete sampler
`auxSampler` (strength one, Euler candidate, bounded-drift simulation on `M_aux` intervals).
-/

set_option linter.unusedSectionVars false
noncomputable section
namespace SqrtDiffusion.Algorithm.V3KL.Aux
open SqrtDiffusion.Algorithm.Execution SqrtDiffusion.Algorithm.Execution.CorrectorV3
open SqrtDiffusion.Algorithm.V3ClaimAWire
open MeasureTheory ProbabilityTheory InformationTheory Set ScoreProgram
open scoped ENNReal
open SqrtDiffusion SqrtDiffusion.Diffusion SqrtDiffusion.Simulation SqrtDiffusion.Simulation.OneCoin

variable {d : ℕ}

theorem stepKL (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score))
    (C R umin Lu ε : ℝ) (hC : 512 ≤ C) (hR : 0 < R) (hLu : 0 < Lu) (hε : 0 < ε) (hε1 : ε < 1) (j : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    klDiv (reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1)
        (le_add_of_nonneg_right (div_pos hLu (auxM_pos Lu)).le : auxTime umin Lu j ≤ auxTime umin Lu j + auxH Lu) z)
      (auxKernel score C R umin Lu ε j z) ≤
      ENNReal.ofReal (auxEps Lu ε ^ 2) + ENNReal.ofReal (1 / 2) *
        stepEnergy prior hD hmom R (auxTime umin Lu j) (auxH Lu) (div_pos hLu (auxM_pos Lu)) score z
          (Oracle.normalizedField score (auxTime umin Lu j) z) := by
  have hM1 := one_le_auxM Lu
  have hM0 := auxM_pos Lu
  have hh0 : 0 < auxH Lu := div_pos hLu hM0
  have hεs0 : 0 < auxEps Lu ε := by unfold auxEps; positivity
  have hεs1 : auxEps Lu ε < 1 / 4 := by
    unfold auxEps
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have := local_step_klDiv_le (le_refl 2) (auxTime umin Lu j) (auxH Lu) R prior hD hmom score hscore z
    (Oracle.normalizedField score (auxTime umin Lu j) z) hh0 hR C (auxEps Lu ε) hC hεs0 hεs1
  rw [auxKernel_apply score hscore]
  simp only [run_auxStep_value]
  exact this


theorem exp_seven_ge : (1024 : ℝ) ≤ Real.exp 7 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  have h27 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  calc (1024 : ℝ) ≤ 2.7 ^ 7 := by norm_num
    _ ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h27 7

/-- The choice of the radius makes the clipping tail at most `ε / (1 + L_u)`. -/
theorem tail_arith {Caux dstar Lu ε : ℝ} (hCaux : 16384 ≤ Caux) (hd : 0 ≤ dstar) (hLu : 0 ≤ Lu)
    (hε : 0 < ε) (hε1 : ε < 1) :
    1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * auxRadiusSq Caux dstar Lu ε) ≤ ε / (1 + Lu) := by
  have h1 : 1 ≤ (1 + Lu) / ε := by rw [le_div_iff₀ hε]; linarith
  set L := Real.log ((1 + Lu) / ε) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg h1
  have hexpL : Real.exp L = (1 + Lu) / ε := Real.exp_log (by positivity)
  have ha : 16 ≤ Caux / 1024 := by rw [le_div_iff₀ (by norm_num)]; linarith
  rw [le_div_iff₀ (by positivity)]
  have key : 1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * auxRadiusSq Caux dstar Lu ε) * (1 + Lu) =
      ε * (1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * auxRadiusSq Caux dstar Lu ε + L)) := by
    rw [Real.exp_add, hexpL]; field_simp
  rw [key]
  have : 1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * auxRadiusSq Caux dstar Lu ε + L) ≤ 1 := by
    have hexp : 16 * dstar - (1 / 1024 : ℝ) * auxRadiusSq Caux dstar Lu ε + L ≤ -7 := by
      unfold auxRadiusSq
      rw [← hL]
      set a := Caux / 1024 with hadef
      have : (1 / 1024 : ℝ) * (Caux * (dstar + 1 + L)) = a * (dstar + 1 + L) := by rw [hadef]; ring
      rw [this]
      nlinarith [mul_nonneg hd (sub_nonneg.2 ha), mul_nonneg hL0 (sub_nonneg.2 (by linarith : (1:ℝ) ≤ a))]
    calc 1024 * Real.exp (16 * dstar - (1 / 1024 : ℝ) * auxRadiusSq Caux dstar Lu ε + L)
        ≤ Real.exp 7 * Real.exp (-7) := by
          apply mul_le_mul exp_seven_ge (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  nlinarith


theorem chainLaw_congr {S : Type*} [MeasurableSpace S] (μ : Measure S) (K K' : ℕ → Kernel S S) (n : ℕ)
    (h : ∀ i < n, K i = K' i) : chainLaw μ K n = chainLaw μ K' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [chainLaw_succ]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- The concrete auxiliary sampler: its run law (output multiplied by `√δ`, number of score evaluations). -/
def auxSampler (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) (δ C R umin Lu ε : ℝ) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × ℕ) :=
  ⟨(auxRunLaw score C R umin Lu ε (max 1 ⌈Lu⌉₊)).map (fun ω => (Real.sqrt δ • ω.1, ω.2)), by
    have := isProbabilityMeasure_auxRunLaw score hscore C R umin Lu ε (max 1 ⌈Lu⌉₊)
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun ω : EuclideanSpace ℝ (Fin d) × ℕ => (Real.sqrt δ • ω.1, ω.2))).aemeasurable).mpr this⟩

theorem auxSampler_output (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) (δ C R umin Lu ε : ℝ) :
    output (auxSampler score hscore δ C R umin Lu ε : Measure (EuclideanSpace ℝ (Fin d) × ℕ)) =
      (chainLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (auxKernel score C R umin Lu ε)
        (max 1 ⌈Lu⌉₊)).map (fun x => Real.sqrt δ • x) := by
  have e : (auxSampler score hscore δ C R umin Lu ε : Measure (EuclideanSpace ℝ (Fin d) × ℕ)) =
      (auxRunLaw score C R umin Lu ε (max 1 ⌈Lu⌉₊)).map (fun ω => (Real.sqrt δ • ω.1, ω.2)) := rfl
  unfold output
  rw [e, Measure.map_map measurable_fst (by fun_prop), ← auxRunLaw_map_fst score hscore C R umin Lu ε,
    Measure.map_map (by fun_prop) measurable_fst]
  rfl


theorem auxTime_succ (umin Lu : ℝ) (j : ℕ) : auxTime umin Lu (j + 1) = auxTime umin Lu j + auxH Lu := by
  unfold auxTime; push_cast; ring

/-- The chain rule bound for the exact chain against the numerical chain. -/
theorem chain_kl_le (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score))
    (C R umin Lu ε : ℝ) (hC : 512 ≤ C) (hR : 0 < R) (hLu : 0 < Lu) (hε : 0 < ε) (hε1 : ε < 1)
    {B : ℝ≥0∞}
    (hB : ∀ j < max 1 ⌈Lu⌉₊, ∀ u (hu : u ∈ Ioc 0 (auxH Lu)),
      ∫⁻ p, ENNReal.ofReal (gapInt prior R (auxTime umin Lu j) score
          (Oracle.normalizedField score (auxTime umin Lu j) p.1) u p.2)
        ∂(Channel.outputLaw prior (auxTime umin Lu j) ⊗ₘ
          reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1)
            (le_add_of_nonneg_right hu.1.le : auxTime umin Lu j ≤ auxTime umin Lu j + u)) ≤ B) :
    klDiv (Channel.outputLaw prior (auxTime umin Lu (max 1 ⌈Lu⌉₊)))
        (chainLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (auxKernel score C R umin Lu ε) (max 1 ⌈Lu⌉₊)) ≤
      klDiv (Channel.outputLaw prior umin) (stdGaussian (EuclideanSpace ℝ (Fin d))) +
        (max 1 ⌈Lu⌉₊ : ℕ) • (ENNReal.ofReal (auxEps Lu ε ^ 2) +
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (auxH Lu) * B)) := by
  have hM1 := one_le_auxM Lu
  have hM0 := auxM_pos Lu
  have hh0 : 0 < auxH Lu := div_pos hLu hM0
  set n := max 1 ⌈Lu⌉₊ with hn
  have hab : ∀ j, auxTime umin Lu j ≤ auxTime umin Lu j + auxH Lu := fun j => le_add_of_nonneg_right hh0.le
  let Kex : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := fun j =>
    reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1) (hab j)
  have hKex : ∀ j, IsMarkovKernel (Kex j) := fun j => inferInstance
  have hL : ∀ j, IsMarkovKernel (auxKernel score C R umin Lu ε j) := fun j => auxKernel_isMarkov score hscore C R umin Lu ε j
  classical
  let K' : ℕ → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := fun j =>
    if j < n then Kex j else auxKernel score C R umin Lu ε j
  have hK' : ∀ j, IsMarkovKernel (K' j) := fun j => by
    unfold K'; split_ifs
    · exact hKex j
    · exact hL j
  have hq0 : Channel.outputLaw prior (auxTime umin Lu 0) = Channel.outputLaw prior umin := by
    simp [auxTime]
  have hmarg : ∀ i ≤ n, chainLaw (Channel.outputLaw prior umin) K' i =
      Channel.outputLaw prior (auxTime umin Lu i) := by
    intro i
    induction i with
    | zero => intro _; rw [chainLaw_zero, hq0]
    | succ i ih =>
      intro hi
      have hin : i < n := hi
      rw [chainLaw_succ, ih hin.le]
      have hK : K' i = Kex i := by simp only [K', ite_eq_left hin]
      rw [hK, auxTime_succ]
      exact reverseTransitionKernel_channel_transport prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1) (hab i)
  let c : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun i z =>
    if i < n then ENNReal.ofReal (auxEps Lu ε ^ 2) + ENNReal.ofReal (1 / 2) *
      stepEnergy prior hD hmom R (auxTime umin Lu i) (auxH Lu) hh0 score z
        (Oracle.normalizedField score (auxTime umin Lu i) z) else 0
  have hc : ∀ i, Measurable (c i) := by
    intro i
    by_cases hi : i < n
    · have := measurable_stepEnergy prior hD hmom score hscore R (auxTime umin Lu i) (auxH Lu) hh0
      simp only [c, ite_eq_left hi]
      exact measurable_const.add (this.const_mul _)
    · simp only [c, ite_eq_right hi]; exact measurable_const
  have hstep : ∀ i, ∀ᵐ a ∂(chainLaw (Channel.outputLaw prior umin) K' i),
      klDiv (K' i a) (auxKernel score C R umin Lu ε i a) ≤ c i a := by
    intro i
    refine Filter.Eventually.of_forall fun a => ?_
    by_cases hi : i < n
    · simp only [K', c, ite_eq_left hi]
      exact stepKL prior hD hmom score hscore C R umin Lu ε hC hR hLu hε hε1 i a
    · simp only [K', c, ite_eq_right hi]
      rw [klDiv_self]
  have hmain := klDiv_chainLaw_le (Channel.outputLaw prior umin) (stdGaussian (EuclideanSpace ℝ (Fin d))) K'
    (auxKernel score C R umin Lu ε) c hc hstep n
  rw [hmarg n le_rfl] at hmain
  refine hmain.trans (add_le_add le_rfl ?_)
  have hterm : ∀ i ∈ Finset.range n, ∫⁻ a, c i a ∂(chainLaw (Channel.outputLaw prior umin) K' i) ≤
      ENNReal.ofReal (auxEps Lu ε ^ 2) + ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (auxH Lu) * B) := by
    intro i hi
    have hin : i < n := Finset.mem_range.mp hi
    rw [hmarg i hin.le]
    have hcm := measurable_stepEnergy prior hD hmom score hscore R (auxTime umin Lu i) (auxH Lu) hh0
    have hcq : IsProbabilityMeasure (Channel.outputLaw prior (auxTime umin Lu i)) := inferInstance
    simp only [c, ite_eq_left hin]
    rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ hcm, measure_univ, mul_one]
    gcongr
    exact lintegral_stepEnergy_le prior hD hmom score hscore R (auxTime umin Lu i) (auxH Lu) hh0
      (hB i hin)
  calc ∑ i ∈ Finset.range n, ∫⁻ a, c i a ∂(chainLaw (Channel.outputLaw prior umin) K' i)
      ≤ ∑ i ∈ Finset.range n, (ENNReal.ofReal (auxEps Lu ε ^ 2) +
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (auxH Lu) * B)) := Finset.sum_le_sum hterm
    _ = n • (ENNReal.ofReal (auxEps Lu ε ^ 2) +
          ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (auxH Lu) * B)) := by simp


theorem rhs_eq (n : ℕ) {ε a h b : ℝ} (hε : 0 ≤ ε) (ha : 0 ≤ a) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    ENNReal.ofReal ε + n • (ENNReal.ofReal a + ENNReal.ofReal (1 / 2) * (ENNReal.ofReal h * ENNReal.ofReal b)) =
      ENNReal.ofReal (ε + n * (a + 1 / 2 * (h * b))) := by
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hh, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add ha (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add hε (by positivity)]

theorem final_arith {n Lu ε εsc T : ℝ} (hn : 1 ≤ n) (hLu : 0 < Lu) (hε : 0 < ε) (hε1 : ε < 1)
    (hTε : T ≤ ε / (1 + Lu)) (he : Real.exp 2 ≤ 8) :
    ε + n * ((ε / (4 * n)) ^ 2 + 1 / 2 * (Lu / n * (3 * (T + 4 * Real.exp 2 * εsc ^ 2 + 4 * εsc ^ 2)))) ≤
      60 * (ε + Lu * εsc ^ 2) := by
  have hn0 : 0 < n := by linarith
  have h1 : n * (ε / (4 * n)) ^ 2 ≤ ε / 16 := by
    have : n * (ε / (4 * n)) ^ 2 = ε ^ 2 / (16 * n) := by field_simp; ring
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h2 : Lu * T ≤ ε := by
    have : Lu * T ≤ Lu * (ε / (1 + Lu)) := mul_le_mul_of_nonneg_left hTε hLu.le
    refine this.trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : n * (1 / 2 * (Lu / n * (3 * (T + 4 * Real.exp 2 * εsc ^ 2 + 4 * εsc ^ 2)))) =
      3 / 2 * (Lu * T) + 3 / 2 * (Lu * ((4 * Real.exp 2 + 4) * εsc ^ 2)) := by
    field_simp; ring
  have h4 : Lu * ((4 * Real.exp 2 + 4) * εsc ^ 2) ≤ Lu * (36 * εsc ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hLu.le
  rw [mul_add, h3]
  nlinarith [mul_nonneg hLu.le (sq_nonneg εsc)]


/-- **`prop:auxiliary-kl` for the concrete auxiliary sampler.** -/
theorem auxiliary_kl_v3 (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) (sc : KLScales) {umin umax δ ε Csim Caux : ℝ}
    (hLu : sc.Lu = umax - umin) (hLu0 : 0 < sc.Lu) (hδ : 0 < δ) (humax : umax = -Real.log δ / 2)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support ≤ sc.dstar)
    (hsc : ∀ t ∈ Icc umin umax, ∫⁻ x, ENNReal.ofReal (scoreErr prior score t x ^ 2)
      ∂(Channel.outputLaw prior t) ≤ ENNReal.ofReal (sc.epsSc ^ 2))
    (hε0 : 0 < ε) (hε1 : ε < 1) (hCsim : 512 ≤ Csim) (hCaux : 16384 ≤ Caux) :
    AuxSamplerStatement ((Channel.outputLaw prior umax).map (fun x => Real.sqrt δ • x))
      (auxSampler score hscore δ Csim (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε)) umin sc.Lu ε)
      (klDiv (Channel.outputLaw prior umin) (stdGaussian (EuclideanSpace ℝ (Fin d))))
      sc (8 * Csim) Caux 60 ε := by
  have hM1 := one_le_auxM sc.Lu
  have hM0 := auxM_pos sc.Lu
  have hh0 : 0 < auxH sc.Lu := div_pos hLu0 hM0
  have hh1 : auxH sc.Lu ≤ 1 := by unfold auxH; rw [div_le_one hM0]; exact le_auxM sc.Lu
  have hR2 : 0 < auxRadiusSq Caux sc.dstar sc.Lu ε := by
    have h1 : 1 ≤ (1 + sc.Lu) / ε := by rw [le_div_iff₀ hε0]; linarith
    have := Real.log_nonneg h1
    unfold auxRadiusSq
    have := sc.one_le_dstar
    apply mul_pos (by linarith); linarith
  have hR : 0 < Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε) := Real.sqrt_pos.mpr hR2
  refine ⟨fun hκ => ?_, ?_⟩
  · set R := Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε) with hRdef
    have hRsq : R ^ 2 = auxRadiusSq Caux sc.dstar sc.Lu ε := Real.sq_sqrt hR2.le
    set n := max 1 ⌈sc.Lu⌉₊ with hn
    have hncast : (n : ℝ) = auxM sc.Lu := rfl
    have hnh : (n : ℝ) * auxH sc.Lu = sc.Lu := by
      rw [hncast]; unfold auxH; field_simp
    have hsn : auxTime umin sc.Lu n = umax := by
      unfold auxTime; rw [hnh]; linarith
    set τ' := 1024 * Real.exp (16 * sc.dstar - (1 / 1024 : ℝ) * R ^ 2) with hτ'
    have hτε : τ' ≤ ε / (1 + sc.Lu) := by
      rw [hτ', hRsq]; exact tail_arith hCaux (by linarith [sc.one_le_dstar]) hLu0.le hε0 hε1
    set B : ℝ≥0∞ := ENNReal.ofReal (3 * (τ' + 4 * Real.exp 2 * sc.epsSc ^ 2 + 4 * sc.epsSc ^ 2)) with hBdef
    have hB : ∀ j < n, ∀ u (hu : u ∈ Ioc 0 (auxH sc.Lu)),
        ∫⁻ p, ENNReal.ofReal (gapInt prior R (auxTime umin sc.Lu j) score
            (Oracle.normalizedField score (auxTime umin sc.Lu j) p.1) u p.2)
          ∂(Channel.outputLaw prior (auxTime umin sc.Lu j) ⊗ₘ
            reverseTransitionKernel prior hD hmom (zero_le_one : (0 : ℝ) ≤ 1)
              (le_add_of_nonneg_right hu.1.le : auxTime umin sc.Lu j ≤ auxTime umin sc.Lu j + u)) ≤ B := by
      intro j hj u hu
      have hj1 : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
      have hup : auxTime umin sc.Lu j + u ≤ umax := by
        have : auxTime umin sc.Lu j + auxH sc.Lu ≤ umax := by
          rw [← auxTime_succ, ← hsn]
          unfold auxTime
          have := mul_le_mul_of_nonneg_right hj1 hh0.le
          push_cast
          nlinarith
        linarith [hu.2]
      have hlo : umin ≤ auxTime umin sc.Lu j := by
        unfold auxTime; nlinarith [mul_nonneg (Nat.cast_nonneg j) hh0.le]
      exact pair_gap_le prior hD hmom score hscore hu.1 (hu.2.trans hh1) hR.le hδ
        (by rw [← humax]; exact hup) hdim
        (hsc _ ⟨hlo, by linarith [hu.1, hup]⟩) (hsc _ ⟨by linarith [hu.1], hup⟩)
    have hchain := chain_kl_le prior hD hmom score hscore Csim R umin sc.Lu ε hCsim hR hLu0 hε0 hε1 hB
    rw [hsn] at hchain
    have hLm : ∀ j, IsMarkovKernel (auxKernel score Csim R umin sc.Lu ε j) :=
      fun j => auxKernel_isMarkov score hscore Csim R umin sc.Lu ε j
    have hcp : IsProbabilityMeasure
        (chainLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (auxKernel score Csim R umin sc.Lu ε) n) :=
      isProbabilityMeasure_chainLaw _ _ n
    have hdp : klDiv ((Channel.outputLaw prior umax).map (fun x => Real.sqrt δ • x))
        (output (auxSampler score hscore δ Csim R umin sc.Lu ε : Measure (EuclideanSpace ℝ (Fin d) × ℕ))) ≤
        klDiv (Channel.outputLaw prior umax)
          (chainLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) (auxKernel score Csim R umin sc.Lu ε) n) := by
      rw [auxSampler_output]
      exact klDiv_map_le _ _ (by fun_prop)
    refine hdp.trans (hchain.trans ?_)
    have hb0 : 0 ≤ 3 * (τ' + 4 * Real.exp 2 * sc.epsSc ^ 2 + 4 * sc.epsSc ^ 2) := by positivity
    have hεs0 : 0 ≤ auxEps sc.Lu ε ^ 2 := sq_nonneg _
    calc klDiv (Channel.outputLaw prior umin) (stdGaussian (EuclideanSpace ℝ (Fin d))) +
          n • (ENNReal.ofReal (auxEps sc.Lu ε ^ 2) + ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (auxH sc.Lu) * B))
        ≤ ENNReal.ofReal ε + n • (ENNReal.ofReal (auxEps sc.Lu ε ^ 2) +
            ENNReal.ofReal (1 / 2) * (ENNReal.ofReal (auxH sc.Lu) * B)) := add_le_add hκ le_rfl
      _ = ENNReal.ofReal (ε + n * (auxEps sc.Lu ε ^ 2 + 1 / 2 * (auxH sc.Lu *
            (3 * (τ' + 4 * Real.exp 2 * sc.epsSc ^ 2 + 4 * sc.epsSc ^ 2))))) :=
          rhs_eq n hε0.le hεs0 hh0.le hb0
      _ ≤ ENNReal.ofReal (60 * (ε + sc.Lu * sc.epsSc ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          have := final_arith (n := auxM sc.Lu) (Lu := sc.Lu) (ε := ε) (εsc := sc.epsSc) (T := τ') hM1 hLu0 hε0 hε1
            hτε exp_two_le_eight
          rw [hncast]
          unfold auxEps auxH
          exact this
  · have hcnt := auxRunLaw_countLE hscore Csim (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε)) umin sc.Lu ε
      hCsim hLu0 hε0 hε1
    have e : (auxSampler score hscore δ Csim (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε)) umin sc.Lu ε :
        Measure (EuclideanSpace ℝ (Fin d) × ℕ)) =
        (auxRunLaw score Csim (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu ε)) umin sc.Lu ε (max 1 ⌈sc.Lu⌉₊)).map
          (fun ω => (Real.sqrt δ • ω.1, ω.2)) := rfl
    unfold CountLE
    rw [e]
    refine (ae_map_iff (by fun_prop : Measurable
      (fun ω : EuclideanSpace ℝ (Fin d) × ℕ => (Real.sqrt δ • ω.1, ω.2))).aemeasurable ?_).mpr hcnt
    exact measurableSet_le (measurable_from_top.comp measurable_snd) measurable_const

/-- `auxiliary_kl_v3` at the accuracy `ε = ε_H` of `alg:kl-sampler`: the hypothesis of `thm_kl_of_inputs`. -/
theorem auxiliary_kl_v3_epsH (prior : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure prior]
    {D : ℝ} (hD : 0 ≤ D) (hmom : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂prior) ≤ ENNReal.ofReal D)
    (score : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hscore : Measurable (Function.uncurry score)) (sc : KLScales) {umin umax δ Csim Caux : ℝ}
    (hLu : sc.Lu = umax - umin) (hLu0 : 0 < sc.Lu) (hδ : 0 < δ) (humax : umax = -Real.log δ / 2)
    (hdim : Channel.intrinsicDimension (Fintype.card (Fin d)) δ prior.support ≤ sc.dstar)
    (hsc : ∀ t ∈ Icc umin umax, ∫⁻ x, ENNReal.ofReal (scoreErr prior score t x ^ 2)
      ∂(Channel.outputLaw prior t) ≤ ENNReal.ofReal (sc.epsSc ^ 2))
    (hCsim : 512 ≤ Csim) (hCaux : 16384 ≤ Caux) :
    AuxSamplerStatement ((Channel.outputLaw prior umax).map (fun x => Real.sqrt δ • x))
      (auxSampler score hscore δ Csim (Real.sqrt (auxRadiusSq Caux sc.dstar sc.Lu sc.epsH)) umin sc.Lu sc.epsH)
      (klDiv (Channel.outputLaw prior umin) (stdGaussian (EuclideanSpace ℝ (Fin d))))
      sc (8 * Csim) Caux 60 sc.epsH :=
  auxiliary_kl_v3 prior hD hmom score hscore sc hLu hLu0 hδ humax hdim hsc sc.epsH_pos
    (by linarith [sc.epsH_le]) hCsim hCaux

end SqrtDiffusion.Algorithm.V3KL.Aux
