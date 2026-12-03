module

public import Mathlib.Tactic -- imports all of the tactics in Lean's maths library
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.WithDensity


open MeasureTheory
open ProbabilityTheory

variable (X : Type*)
variable [MeasurableSpace X]
variable (μ : Measure X)


-- this probability density is our target distribution p*
-- the properties measurable_density and integral_eq_one make the density a probability density
structure TargetDensity (X : Type*) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) where
  density : X → ENNReal
  measurable_density : Measurable density
  integral_eq_one : ∫⁻ (x : X) in Set.univ, density x ∂μ = 1
  density_ne_top : ∀ x, density x ≠ ⊤

-- define probability measure π := ∫ density dμ
noncomputable def TargetDensity.π
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (PD : TargetDensity X μ) : Measure X :=
  μ.withDensity PD.density

-- now we prove that π is a probability measure
theorem TargetDensity.π_prob_measure (PD : TargetDensity X μ) :
  IsProbabilityMeasure (PD.π) := by
    apply MeasureTheory.IsProbabilityMeasure.mk
    unfold TargetDensity.π
    rw [withDensity_apply]
    · apply PD.integral_eq_one
    · exact MeasurableSet.univ

structure ProposalDensity (X : Type*) [MeasurableSpace X]
    (μ : Measure X) where
  density : X → X → ENNReal
  measurable_density : Measurable (Function.uncurry density)
  integral_eq_one : ∀ x, ∫⁻ x', density x' x ∂μ = 1
  density_ne_top : ∀ x x', density x x' ≠ ⊤

structure MetropolisHastings (X : Type*) [MeasurableSpace X]
    (μ : Measure X) where
    p : TargetDensity X μ
    q : ProposalDensity X μ

noncomputable def MetropolisHastings.α
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x x' : X) :=
  min 1 (
    (MH.p.density x' * MH.q.density x x') /
    (MH.p.density x * MH.q.density x' x)
  )

noncomputable def MetropolisHastings.acc_prob
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x : X) : ENNReal :=
  ∫⁻ x', MH.α x x' * MH.q.density x' x ∂μ

noncomputable def MetropolisHastings.kernel
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x : X) (A : Set X) : ENNReal :=
  (∫⁻ x' in A, MH.α x x' * MH.q.density x' x ∂μ)
    + (1 - MH.acc_prob x) * Measure.dirac x A

noncomputable def MetropolisHastings.acc_f
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x x' : X) : ENNReal :=
  MH.p.density x * MH.α x x' * MH.q.density x' x

theorem MetropolisHastings.acc_symmetry (MH : MetropolisHastings X μ) :
    ∀ x x' : X, MH.p.density x * MH.q.density x' x * MH.α x x' =
    MH.p.density x' * MH.q.density x x' * MH.α x' x := by
    intro x x'
    unfold MetropolisHastings.α
    by_cases h1 :
      MH.p.density x * MH.q.density x' x = 0
    · rw [h1, zero_mul, ENNReal.zero_div]
      simp
    · rw [mul_min, mul_one, ← mul_div_assoc]
      rw [mul_comm
        (MH.p.density x * MH.q.density x' x)
        (MH.p.density x' * MH.q.density x x')]
      rw [ENNReal.mul_div_cancel_right]
      by_cases h2 :
        MH.p.density x' * MH.q.density x x' = 0
      · rw [h2, zero_mul]
        simp
      · nth_rw 1 [← mul_one (MH.p.density x' * MH.q.density x x')]
        have hbtop : MH.p.density x' * MH.q.density x x' ≠ ⊤ := by
          exact ENNReal.mul_ne_top (MH.p.density_ne_top x')
            (MH.q.density_ne_top x x')
        nth_rw 1 [← ENNReal.mul_div_cancel_right
          (a := MH.p.density x * MH.q.density x' x) h2 hbtop]
        rw [mul_comm, mul_div_assoc, ← mul_min, min_comm]
      · exact h1
      · exact ENNReal.mul_ne_top (MH.p.density_ne_top x)
          (MH.q.density_ne_top x' x)

theorem MetropolisHastings.p_measurable_prod (MH : MetropolisHastings X μ) :
    Measurable (fun z : X × X => MH.p.density z.1) := by
  exact MH.p.measurable_density.comp measurable_fst

theorem MetropolisHastings.q_measurable_prod (MH : MetropolisHastings X μ) :
    Measurable (fun z : X × X => MH.q.density z.2 z.1) := by
    exact MH.q.measurable_density.comp measurable_swap

theorem MetropolisHastings.α_measurable_prod
    (MH : MetropolisHastings X μ) :
    Measurable (fun z : X × X => MH.α z.1 z.2) := by
  simp only [MetropolisHastings.α]
  have hp : Measurable MH.p.density := MH.p.measurable_density
  have hq : Measurable (Function.uncurry MH.q.density) :=
    MH.q.measurable_density
  fun_prop

theorem MetropolisHastings.acc_f_measurable
    (MH : MetropolisHastings X μ) :
    Measurable (fun z : X × X => MH.acc_f z.1 z.2) := by
  unfold MetropolisHastings.acc_f
  have hp : Measurable (fun z : X × X => MH.p.density z.1) :=
    MH.p.measurable_density.comp measurable_fst
  have hα := MH.α_measurable_prod
  have hq := MH.q_measurable_prod
  exact (hp.mul hα).mul hq

-- the accepted part of the kernel is measurable in x
theorem MetropolisHastings.accepted_measurable
    (MH : MetropolisHastings X μ) [SFinite μ] (T : Set X) :
    Measurable (fun x => ∫⁻ x' in T, MH.α x x' * MH.q.density x' x ∂μ) := by
  apply Measurable.lintegral_prod_right
  exact MH.α_measurable_prod.mul MH.q_measurable_prod

-- π(dx) = p*(x) λ(dx)
theorem MetropolisHastings.lintegral_π_eq
    (MH : MetropolisHastings X μ) [SFinite μ]
    (S T : Set X) (hS : MeasurableSet S) :
    ∫⁻ x in S, (∫⁻ x' in T, MH.α x x' * MH.q.density x' x ∂μ) ∂MH.p.π
    = ∫⁻ x in S, ∫⁻ x' in T,
        MH.p.density x * MH.α x x' * MH.q.density x' x ∂μ ∂μ := by
  unfold TargetDensity.π
  rw [restrict_withDensity hS,
    lintegral_withDensity_eq_lintegral_mul (μ.restrict S)
      MH.p.measurable_density
      (MetropolisHastings.accepted_measurable X μ MH T)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, mul_assoc]
  rw [← lintegral_const_mul']
  exact MH.p.density_ne_top x


theorem MetropolisHastings.accepted_flow_symmetry
    (MH : MetropolisHastings X μ) [SFinite μ]
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, (∫⁻ x' in B, MH.α x x' * MH.q.density x' x ∂μ) ∂MH.p.π
    = ∫⁻ x' in B, (∫⁻ x in A, MH.α x' x * MH.q.density x x' ∂μ) ∂MH.p.π := by
  -- π(dx) = p*(x) λ(dx) on both sides
  rw [MetropolisHastings.lintegral_π_eq X μ MH A B hA,
    MetropolisHastings.lintegral_π_eq X μ MH B A hB]
  -- swap the order of integration on the left (Tonelli)
    -- swap the order of integration on the left (Tonelli)
  rw [lintegral_lintegral_swap]
  · -- pointwise detailed balance
    apply lintegral_congr
    intro x'
    apply lintegral_congr
    intro x
    rw [mul_right_comm,
      MetropolisHastings.acc_symmetry X μ MH x x',
      mul_right_comm]
  · exact MH.acc_f_measurable.aemeasurable

-- since δx(T) = 1_T(x), the integral over S reduces to one over T ∩ S
theorem MetropolisHastings.rejected_flow_eq
    (MH : MetropolisHastings X μ)
    (S T : Set X) (hT : MeasurableSet T) :
    ∫⁻ x in S, (1 - MH.acc_prob x) * Measure.dirac x T ∂MH.p.π
    = ∫⁻ x in T ∩ S, (1 - MH.acc_prob x) ∂MH.p.π := by
  rw [← setLIntegral_indicator hT]
  apply lintegral_congr
  intro x
  rw [Measure.dirac_apply' x hT]
  by_cases hx : x ∈ T
  · simp [hx]
  · simp [hx]

theorem MetropolisHastings.rejected_flow_symmetry
    (MH : MetropolisHastings X μ)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, (1 - MH.acc_prob x) * Measure.dirac x B ∂MH.p.π
    = ∫⁻ x in B, (1 - MH.acc_prob x) * Measure.dirac x A ∂MH.p.π := by
  rw [MetropolisHastings.rejected_flow_eq X μ MH A B hB,
    MetropolisHastings.rejected_flow_eq X μ MH B A hA,
    Set.inter_comm]

theorem MetropolisHastings.detailed_balance
    (MH : MetropolisHastings X μ) [SFinite μ]
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, MH.kernel x B ∂MH.p.π = ∫⁻ x in B, MH.kernel x A ∂MH.p.π := by
  unfold MetropolisHastings.kernel
  rw [lintegral_add_left (MetropolisHastings.accepted_measurable X μ MH B)]
  rw [lintegral_add_left (MetropolisHastings.accepted_measurable X μ MH A)]
  rw [MH.accepted_flow_symmetry X μ A B hA hB, MH.rejected_flow_symmetry X μ A B hA hB]

-- the total acceptance probability is at most 1
theorem MetropolisHastings.acc_prob_le_one
    (MH : MetropolisHastings X μ) (x : X) :
    MH.acc_prob x ≤ 1 := by
  unfold MetropolisHastings.acc_prob
  rw [← MH.q.integral_eq_one x]
  apply lintegral_mono
  intro x'
  apply mul_le_of_le_one_left'
  unfold MetropolisHastings.α
  apply min_le_left

theorem MetropolisHastings.acc_prob_measurable
    (MH : MetropolisHastings X μ) [SFinite μ] :
    Measurable MH.acc_prob := by
  unfold MetropolisHastings.acc_prob
  apply Measurable.lintegral_prod_right
  exact MH.α_measurable_prod.mul MH.q_measurable_prod

-- K packaged as a Mathlib kernel
noncomputable def MetropolisHastings.markovKernel
    (MH : MetropolisHastings X μ) [SFinite μ] : Kernel X X where
  toFun x := μ.withDensity (fun x' => MH.α x x' * MH.q.density x' x)
    + (1 - MH.acc_prob x) • Measure.dirac x
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [Measure.add_apply, Measure.smul_apply, withDensity_apply _ hA,
      smul_eq_mul]
    apply Measurable.add
    · exact MetropolisHastings.accepted_measurable X μ MH A
    · apply Measurable.mul
      · exact (MetropolisHastings.acc_prob_measurable X μ MH).const_sub 1
      · simp only [Measure.dirac_apply' _ hA]
        exact measurable_one.indicator hA

-- it agrees with your kernel on measurable sets
theorem MetropolisHastings.markovKernel_apply
    (MH : MetropolisHastings X μ) [SFinite μ]
    (x : X) (A : Set X) (hA : MeasurableSet A) :
    MetropolisHastings.markovKernel X μ MH x A = MH.kernel x A := by
  change (μ.withDensity (fun x' => MH.α x x' * MH.q.density x' x)
    + (1 - MH.acc_prob x) • Measure.dirac x) A = MH.kernel x A
  rw [Measure.add_apply, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]
  rfl

instance MetropolisHastings.isMarkovKernel
    (MH : MetropolisHastings X μ) [SFinite μ] :
    IsMarkovKernel (MetropolisHastings.markovKernel X μ MH) := by
  constructor
  intro x
  constructor
  rw [MetropolisHastings.markovKernel_apply X μ MH x Set.univ MeasurableSet.univ]
  unfold MetropolisHastings.kernel
  rw [setLIntegral_univ, Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one]
  change MH.acc_prob x + (1 - MH.acc_prob x) = 1
  apply add_tsub_cancel_of_le
  exact MetropolisHastings.acc_prob_le_one X μ MH x

theorem MetropolisHastings.isReversible
    (MH : MetropolisHastings X μ) [SFinite μ] :
    Kernel.IsReversible (MetropolisHastings.markovKernel X μ MH) MH.p.π := by
  intro A B hA hB
  simp only [MetropolisHastings.markovKernel_apply X μ MH _ A hA,
    MetropolisHastings.markovKernel_apply X μ MH _ B hB]
  exact MetropolisHastings.detailed_balance X μ MH A B hA hB

theorem MetropolisHastings.invariant
    (MH : MetropolisHastings X μ) [SFinite μ] :
    Kernel.Invariant (MetropolisHastings.markovKernel X μ MH) MH.p.π := by
  apply Kernel.IsReversible.invariant
  exact MetropolisHastings.isReversible X μ MH
