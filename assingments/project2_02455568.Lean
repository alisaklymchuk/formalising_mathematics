/-
Copyright (c) 2026 Alisa Klymchuk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alisa Klymchuk
-/
module

import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Metropolis–Hastings algorithm

This file formalises the Metropolis–Hastings algorithm on a measurable
space, given a reference measure, a target probability density, and a
proposal density.

## Main definitions

* `TargetDensity`: a measurable probability density with respect to a
  reference measure.
* `ProposalDensity`: a measurable transition density.
* `MetropolisHastings.α`: the Metropolis–Hastings acceptance probability.
* `MetropolisHastings.kernel`: the resulting Markov transition kernel.
* `MetropolisHastings.markovKernel`: the same kernel as a Mathlib `Kernel`.

## Main results

* `MetropolisHastings.accepted_flow_symmetry`: the accepted part of the
  kernel is reversible.
* `MetropolisHastings.rejected_flow_symmetry`: the rejected part of the
  kernel is reversible.
* `MetropolisHastings.detailed_balance`: detailed balance of the
  Metropolis–Hastings kernel with respect to the target probability measure.
* `MetropolisHastings.isReversible`: the kernel is a reversible Markov kernel.
* `MetropolisHastings.invariant`: the target probability measure is invariant
  under the kernel.
-/

open MeasureTheory
open ProbabilityTheory

variable {X : Type*}
variable [MeasurableSpace X]
variable {μ : Measure X}

/-- this probability density is our target distribution p*
the properties measurable_density and integral_eq_one make the density a probability density -/
structure TargetDensity (X : Type*) [MeasurableSpace X]
    (μ : MeasureTheory.Measure X) where
  density : X → ENNReal
  measurable_density : Measurable density
  integral_eq_one : ∫⁻ (x : X) in Set.univ, density x ∂μ = 1
  density_ne_top : ∀ x, density x ≠ ⊤

instance : CoeFun (TargetDensity X μ)
    (fun _ => X → ENNReal) where
  coe := TargetDensity.density

/-- probability measure π := ∫ density dμ -/
noncomputable def TargetDensity.π
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (PD : TargetDensity X μ) : Measure X :=
  μ.withDensity PD.density

/-- now we prove that π is a probability measure -/
theorem TargetDensity.π_prob_measure (PD : TargetDensity X μ) :
    IsProbabilityMeasure (PD.π) := by
  apply MeasureTheory.IsProbabilityMeasure.mk
  unfold TargetDensity.π
  rw [withDensity_apply]
  · apply PD.integral_eq_one
  · exact MeasurableSet.univ

/-- define proposal density as the conditional probability
of choosing a new sample x' given the old sample x -/
structure ProposalDensity (X : Type*) [MeasurableSpace X]
    (μ : Measure X) where
  density : X → X → ENNReal
  measurable_density : Measurable (Function.uncurry density)
  integral_eq_one : ∀ x, ∫⁻ x', density x' x ∂μ = 1
  density_ne_top : ∀ x x', density x x' ≠ ⊤

instance : CoeFun (ProposalDensity X μ)
    (fun _ => X → X → ENNReal) where
  coe := ProposalDensity.density

/-- the Metropolis Hastings model, equipped with
the target density (which we want to sample from)
and proposal density (which we can sample from) -/
structure MetropolisHastings (X : Type*) [MeasurableSpace X]
    (μ : Measure X) where
  target : TargetDensity X μ
  proposal : ProposalDensity X μ

/-- acceptance probability -/
noncomputable def MetropolisHastings.α
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x x' : X) :=
  min 1 (
    (MH.target x' * MH.proposal x x') /
    (MH.target x * MH.proposal x' x)
  )

/-- probability of accepting a proposal from a state x
(aka probability of leaving state x) -/
noncomputable def MetropolisHastings.acc_prob
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x : X) : ENNReal :=
  ∫⁻ x', MH.α x x' * MH.proposal x' x ∂μ

/-- Metropolis-Hastings Kernel -/
noncomputable def MetropolisHastings.kernel
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x : X) : Measure X :=
  μ.withDensity (fun x' => MH.α x x' * MH.proposal x' x)
    + (1 - MH.acc_prob x) • Measure.dirac x

/-- the kernel evaluated on a measurable set A -/
theorem MetropolisHastings.kernel_apply
    (MH : MetropolisHastings X μ) (x : X) (A : Set X) (hA : MeasurableSet A) :
    MH.kernel x A = (∫⁻ x' in A, MH.α x x' * MH.proposal x' x ∂μ)
      + (1 - MH.acc_prob x) * Measure.dirac x A := by
  unfold MetropolisHastings.kernel
  rw [Measure.add_apply, Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul]

/-- acc_f = p∗(x)q(x′ | x)α(x, x′) -/
noncomputable def MetropolisHastings.acc_f
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x x' : X) : ENNReal :=
  MH.target x * MH.α x x' * MH.proposal x' x

/-- p∗(x)q(x′ | x)α(x, x′) = p∗(x′)q(x | x′)α(x′, x) -/
theorem MetropolisHastings.acc_symmetry (MH : MetropolisHastings X μ) :
    ∀ x x' : X, MH.target x * MH.proposal x' x * MH.α x x' =
    MH.target x' * MH.proposal x x' * MH.α x' x := by
  intro x x'
  unfold MetropolisHastings.α
  by_cases h1 : MH.target x * MH.proposal x' x = 0
  · rw [h1, zero_mul, ENNReal.zero_div]
    simp
  · rw [mul_min, mul_one, ← mul_div_assoc]
    rw [mul_comm
      (MH.target x * MH.proposal x' x)
      (MH.target x' * MH.proposal x x')]
    rw [ENNReal.mul_div_cancel_right]
    · by_cases h2 : MH.target x' * MH.proposal x x' = 0
      · rw [h2, zero_mul]
        simp
      · nth_rw 1 [← mul_one (MH.target x' * MH.proposal x x')]
        have hbtop : MH.target x' * MH.proposal x x' ≠ ⊤ := by
          exact ENNReal.mul_ne_top (MH.target.density_ne_top x')
            (MH.proposal.density_ne_top x x')
        nth_rw 1 [← ENNReal.mul_div_cancel_right
          (a := MH.target x * MH.proposal x' x) h2 hbtop]
        rw [mul_comm, mul_div_assoc, ← mul_min, min_comm]
    · exact h1
    · exact ENNReal.mul_ne_top (MH.target.density_ne_top x)
        (MH.proposal.density_ne_top x' x)

/-- proposal q defined on a product space X × X is measurable -/
theorem MetropolisHastings.q_measurable_prod (MH : MetropolisHastings X μ) :
    Measurable (Function.uncurry (fun x x' => MH.proposal.density x' x)) := by
  exact MH.proposal.measurable_density.comp measurable_swap

/-- acceptance probability is jointly measurable -/
theorem MetropolisHastings.α_measurable_prod
    (MH : MetropolisHastings X μ) :
    Measurable (Function.uncurry MH.α) := by
  unfold MetropolisHastings.α Function.uncurry
  have hp : Measurable MH.target.density := MH.target.measurable_density
  have hq : Measurable (Function.uncurry MH.proposal.density) :=
    MH.proposal.measurable_density
  fun_prop

/-- acc_f is jointly measurable -/
theorem MetropolisHastings.acc_f_measurable
    (MH : MetropolisHastings X μ) :
    Measurable (Function.uncurry MH.acc_f) := by
  unfold MetropolisHastings.acc_f
  exact
    ((MH.target.measurable_density.comp measurable_fst).mul
      MH.α_measurable_prod).mul MH.q_measurable_prod

/-- the accepted part of the kernel integral is measurable -/
theorem MetropolisHastings.acc_int_measurable
    (MH : MetropolisHastings X μ) [SFinite μ] (T : Set X) :
    Measurable (fun x => ∫⁻ x' in T, MH.α x x' * MH.proposal x' x ∂μ) := by
  apply Measurable.lintegral_prod_right
  exact MH.α_measurable_prod.mul MH.q_measurable_prod

/-- ∫_S (∫_T f(x, x') dμ(x')) dπ(x) = ∫_S ∫_T p(x) f(x, x') dμ(x') dμ(x)
(because π(dx) = p*(x) μ(dx)) -/
theorem MetropolisHastings.lintegral_π_eq
    (MH : MetropolisHastings X μ) [SFinite μ]
    (S T : Set X) (hS : MeasurableSet S) :
    ∫⁻ x in S, (∫⁻ x' in T, MH.α x x' * MH.proposal x' x ∂μ) ∂MH.target.π
    = ∫⁻ x in S, ∫⁻ x' in T,
        MH.target x * MH.α x x' * MH.proposal x' x ∂μ ∂μ := by
  unfold TargetDensity.π
  rw [restrict_withDensity hS,
    lintegral_withDensity_eq_lintegral_mul (μ.restrict S)
      MH.target.measurable_density
      (MetropolisHastings.acc_int_measurable MH T)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply, mul_assoc]
  rw [← lintegral_const_mul']
  exact MH.target.density_ne_top x

/-- the part of the kernel corresponding to accepting a proposal is reversible -/
theorem MetropolisHastings.accepted_flow_symmetry
    (MH : MetropolisHastings X μ) [SFinite μ]
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, (∫⁻ x' in B, MH.α x x' * MH.proposal x' x ∂μ) ∂MH.target.π
    = ∫⁻ x' in B, (∫⁻ x in A, MH.α x' x * MH.proposal x x' ∂μ) ∂MH.target.π := by
  rw [MetropolisHastings.lintegral_π_eq MH A B hA,
    MetropolisHastings.lintegral_π_eq MH B A hB]
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro x'
    apply lintegral_congr
    intro x
    rw [mul_right_comm,
      MetropolisHastings.acc_symmetry MH x x',
      mul_right_comm]
  · exact MH.acc_f_measurable.aemeasurable

/-- since δx(T) = 1_T(x), the integral over S reduces to one over T ∩ S -/
theorem MetropolisHastings.rejected_flow_eq
    (MH : MetropolisHastings X μ)
    (S T : Set X) (hT : MeasurableSet T) :
    ∫⁻ x in S, (1 - MH.acc_prob x) * Measure.dirac x T ∂MH.target.π
    = ∫⁻ x in T ∩ S, (1 - MH.acc_prob x) ∂MH.target.π := by
  rw [← setLIntegral_indicator hT]
  apply lintegral_congr
  intro x
  rw [Measure.dirac_apply' x hT]
  by_cases hx : x ∈ T
  · simp [hx]
  · simp [hx]

/-- the part of the kernel corresponding to rejecting a proposal is reversible -/
theorem MetropolisHastings.rejected_flow_symmetry
    (MH : MetropolisHastings X μ)
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, (1 - MH.acc_prob x) * Measure.dirac x B ∂MH.target.π
    = ∫⁻ x in B, (1 - MH.acc_prob x) * Measure.dirac x A ∂MH.target.π := by
  rw [MetropolisHastings.rejected_flow_eq MH A B hB,
    MetropolisHastings.rejected_flow_eq MH B A hA, Set.inter_comm]

/-- MH Kernel satisfies detailed balance -/
theorem MetropolisHastings.detailed_balance
    (MH : MetropolisHastings X μ) [SFinite μ]
    (A B : Set X) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫⁻ x in A, MH.kernel x B ∂MH.target.π = ∫⁻ x in B, MH.kernel x A ∂MH.target.π := by
  simp only [MetropolisHastings.kernel_apply MH _ A hA,
    MetropolisHastings.kernel_apply MH _ B hB]
  rw [lintegral_add_left (MetropolisHastings.acc_int_measurable MH B)]
  rw [lintegral_add_left (MetropolisHastings.acc_int_measurable MH A)]
  rw [MH.accepted_flow_symmetry A B hA hB, MH.rejected_flow_symmetry A B hA hB]

/-- the total acceptance probability is at most 1 -/
theorem MetropolisHastings.acc_prob_le_one
    (MH : MetropolisHastings X μ) (x : X) :
    MH.acc_prob x ≤ 1 := by
  unfold MetropolisHastings.acc_prob
  rw [← MH.proposal.integral_eq_one x]
  apply lintegral_mono
  intro x'
  apply mul_le_of_le_one_left'
  unfold MetropolisHastings.α
  apply min_le_left

/-- measurability of the acceptance probability -/
theorem MetropolisHastings.acc_prob_measurable
    (MH : MetropolisHastings X μ) [SFinite μ] :
    Measurable MH.acc_prob := by
  unfold MetropolisHastings.acc_prob
  apply Measurable.lintegral_prod_right
  exact MH.α_measurable_prod.mul MH.q_measurable_prod

/-- K packaged as a Mathlib kernel -/
noncomputable def MetropolisHastings.markovKernel
    (MH : MetropolisHastings X μ) [SFinite μ] : Kernel X X where
  toFun := MH.kernel
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [MetropolisHastings.kernel_apply MH _ A hA]
    apply Measurable.add
    · exact MetropolisHastings.acc_int_measurable MH A
    · apply Measurable.mul
      · exact (MetropolisHastings.acc_prob_measurable MH).const_sub 1
      · simp only [Measure.dirac_apply' _ hA]
        exact measurable_one.indicator hA

/-- K is a Markov kernel -/
instance MetropolisHastings.isMarkovKernel
    (MH : MetropolisHastings X μ) [SFinite μ] :
    IsMarkovKernel (MetropolisHastings.markovKernel MH) := by
  constructor
  intro x
  constructor
  change MH.kernel x Set.univ = 1
  rw [MetropolisHastings.kernel_apply MH x Set.univ MeasurableSet.univ,
    setLIntegral_univ, Measure.dirac_apply_of_mem (Set.mem_univ x), mul_one]
  change MH.acc_prob x + (1 - MH.acc_prob x) = 1
  apply add_tsub_cancel_of_le
  exact MetropolisHastings.acc_prob_le_one MH x

/-- K is reversible with respect to the target probability measure π -/
theorem MetropolisHastings.isReversible
    (MH : MetropolisHastings X μ) [SFinite μ] :
    Kernel.IsReversible (MetropolisHastings.markovKernel MH) MH.target.π := by
  intro A B hA hB
  exact MetropolisHastings.detailed_balance MH A B hA hB

/-- MH Kernel leaves the target density π invariant -/
theorem MetropolisHastings.invariant
    (MH : MetropolisHastings X μ) [SFinite μ] :
    Kernel.Invariant (MetropolisHastings.markovKernel MH) MH.target.π := by
  apply Kernel.IsReversible.invariant
  exact MetropolisHastings.isReversible MH
