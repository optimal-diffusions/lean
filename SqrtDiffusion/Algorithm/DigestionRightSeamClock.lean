import SqrtDiffusion.Algorithm.DigestionRightSeam

/-! The physical parametrix time deck avoids every finite knot. The proof
uses the actual Gaussian-generated uniform at each fresh nested clock,
after conditioning on the older clock. It never assumes the nested times
are independent. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open SqrtDiffusion.Simulation
open SqrtDiffusion.Corrector.RemainingDrift
namespace SqrtDiffusion.Algorithm.Digestion

def SeamSafe (d : ℕ) (good : ℝ → Prop) : ℝ → List (OneCoin.StepSeed d) → Prop
  | _, [] => True
  | t,q::qs =>
    let u := t*(1-(gaussianCoin q.1)^2)
    good u ∧ SeamSafe d good u qs

theorem gaussianCoin_ne_ae (a : ℝ) : ∀ᵐ g ∂gaussianCoinLaw, gaussianCoin g ≠ a := by
  have H : ∀ᵐ v ∂gaussianCoinLaw.map gaussianCoin, v ≠ a := by
    rw [gaussianCoin_law,ae_iff]
    have he : {v : ℝ | ¬ v ≠ a} = {a} := by ext; simp
    rw [he,uniformCoin]
    exact measure_singleton a
  exact ae_of_ae_map measurable_gaussianCoin.aemeasurable H

theorem nested_firstClock_ne_ae (d : ℕ) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∀ᵐ q : OneCoin.StepSeed d ∂gaussianCoinLaw.prod (stdGaussian (OneCoin.E d)),
      t*(1-(gaussianCoin q.1)^2) ≠ a := by
  refine (Measure.quasiMeasurePreserving_fst.ae (gaussianCoin_ne_ae (Real.sqrt (1-a/t)))).mono ?_
  intro q hn he
  apply hn
  have hsq : (gaussianCoin q.1)^2 = 1-a/t := by
    have hx : a = (1-(gaussianCoin q.1)^2)*t := by rw [mul_comm] at he; exact he.symm
    rw [hx,mul_div_cancel_right₀ _ ht.ne']
    ring
  rw [← hsq,Real.sqrt_sq (gaussianCoin_nonneg _)]

theorem nested_firstClock_pos_ae (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ q : OneCoin.StepSeed d ∂gaussianCoinLaw.prod (stdGaussian (OneCoin.E d)),
      0 < t*(1-(gaussianCoin q.1)^2) := by
  refine (Measure.quasiMeasurePreserving_fst.ae OneCoin.gaussianCoin_interior_ae).mono ?_
  intro q hq
  have hplus : 0 < 1+gaussianCoin q.1 := by linarith only [hq.1]
  have hsq : (gaussianCoin q.1)^2 < 1 := by
    nlinarith only [mul_pos (sub_pos.mpr hq.2) hplus]
  exact mul_pos ht (sub_pos.mpr hsq)

theorem measurableSet_seamSafe {X : Type} [MeasurableSpace X] (d n : ℕ)
    (S : Set ℝ) (hS : MeasurableSet S)
    (t : X → ℝ) (q : X → Fin n → OneCoin.StepSeed d) (ht : Measurable t) (hq : Measurable q) :
    MeasurableSet {x | SeamSafe d (· ∈ S) (t x) (List.ofFn (q x))} := by
  induction n generalizing t with
  | zero => simp [SeamSafe]
  | succ n ih =>
    let u := fun x => t x*(1-(gaussianCoin ((q x) 0).1)^2)
    have hval := measurable_gaussianCoin.comp (((measurable_pi_apply 0).comp hq).fst)
    have hu : Measurable u := ht.mul (measurable_const.sub (hval.pow_const 2))
    have htail : Measurable (fun x => fun i : Fin n => q x i.succ) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp hq
    have hU : MeasurableSet {x : X | u x ∈ S} := hS.preimage hu
    simpa only [List.ofFn_succ,SeamSafe,u,Set.ofPred_and] using
      hU.inter (ih u _ hu htail)

set_option maxHeartbeats 450000 in
theorem seamSafe_pi_ae (d n : ℕ) (S : Set ℝ) (hS : MeasurableSet S)
    (hRow : ∀ t > 0, ∀ᵐ q : OneCoin.StepSeed d ∂gaussianCoinLaw.prod (stdGaussian (OneCoin.E d)),
      t*(1-(gaussianCoin q.1)^2) ∈ S)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ q ∂(Measure.pi fun _ : Fin n => gaussianCoinLaw.prod (stdGaussian (OneCoin.E d))),
      SeamSafe d (· ∈ S) t (List.ofFn q) := by
  let μ := gaussianCoinLaw.prod (stdGaussian (OneCoin.E d))
  induction n generalizing t with
  | zero => simp [SeamSafe]
  | succ n ih =>
    let f := fun w : OneCoin.StepSeed d × (Fin n → OneCoin.StepSeed d) =>
      t*(1-(gaussianCoin w.1.1)^2)
    have hf : Measurable f :=
      measurable_const.mul (measurable_const.sub ((measurable_gaussianCoin.comp
        measurable_fst.fst).pow_const 2))
    have hEvent : MeasurableSet {w : OneCoin.StepSeed d × (Fin n → OneCoin.StepSeed d) |
        f w ∈ S ∧ SeamSafe d (· ∈ S) (f w) (List.ofFn w.2)} :=
      (hS.preimage hf).inter (measurableSet_seamSafe d n S hS f Prod.snd hf measurable_snd)
    have hProd : ∀ᵐ w ∂μ.prod (Measure.pi fun _ : Fin n => μ),
        f w ∈ S ∧ SeamSafe d (· ∈ S) (f w) (List.ofFn w.2) := by
      rw [Measure.ae_prod_iff_ae_ae hEvent]
      refine ((hRow t ht).and (nested_firstClock_pos_ae d ht)).mono ?_
      intro q hq
      exact (ih hq.2).mono (fun _ htail => ⟨hq.1,htail⟩)
    have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0 : Fin (n+1))
    have H := he.quasiMeasurePreserving.ae hProd
    apply H.mono
    intro q hq
    change f (q 0,fun j => q (Fin.succAbove 0 j)) ∈ S ∧
      SeamSafe d (· ∈ S) (f (q 0,fun j => q (Fin.succAbove 0 j)))
        (List.ofFn (fun j => q (Fin.succAbove 0 j))) at hq
    simpa only [List.ofFn_succ,SeamSafe,f,Fin.succAbove_zero] using hq

theorem actual_seamSafe_ae (d n count : ℕ) (clock : ℕ → ℝ)
    {η h : ℝ} (hh : 0 < h) (he : η < 1) :
    ∀ᵐ q ∂OneCoin.seedLaw d n,
      SeamSafe d (fun t => ∀ i < count, lag η t ≠ clock i) h (List.ofFn q.1) := by
  let S : Set ℝ := ⋂ i : Fin count, {t : ℝ | lag η t ≠ clock i.val}
  have hs : MeasurableSet S := MeasurableSet.iInter fun i =>
    (measurableSet_eq_fun
      (show Measurable (lag η) from measurable_const.mul measurable_id)
      measurable_const).compl
  have hRow (t : ℝ) (ht : 0 < t) : ∀ᵐ q : OneCoin.StepSeed d
      ∂gaussianCoinLaw.prod (stdGaussian (OneCoin.E d)), t*(1-(gaussianCoin q.1)^2) ∈ S := by
    simp only [S,mem_iInter,mem_ofPred_eq]
    apply Filter.eventually_all.mpr
    intro i
    refine (nested_firstClock_ne_ae d ht (clock i.val/(1-η))).mono ?_
    intro q hn hc
    apply hn
    simp only [lag] at hc
    apply (eq_div_iff (sub_ne_zero.mpr he.ne')).2
    linarith only [hc,show t*(1-(gaussianCoin q.1)^2)*(1-η) =
      (1-η)*(t*(1-(gaussianCoin q.1)^2)) by ring]
  have h : ∀ᵐ q ∂OneCoin.seedLaw d n, SeamSafe d (· ∈ S) h (List.ofFn q.1) :=
    Measure.quasiMeasurePreserving_fst.ae (seamSafe_pi_ae d n S hs hRow hh)
  have hEq : (· ∈ S) = (fun t => ∀ i < count, lag η t ≠ clock i) := by
    funext t
    apply propext
    simp only [S,mem_iInter,mem_ofPred_eq]
    exact ⟨fun H i hi => H ⟨i,hi⟩,fun H i => H i.val i.isLt⟩
  simpa only [hEq] using h

end SqrtDiffusion.Algorithm.Digestion
