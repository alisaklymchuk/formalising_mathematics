module

public import Mathlib.Tactic -- imports all of the tactics in Lean's maths library
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.WithDensity


open MeasureTheory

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

-- define probability measure π := ∫ density dμ
noncomputable def TargetDensity.π
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (PD : TargetDensity X μ) : Measure X :=
  μ.withDensity PD.density


#print MeasureTheory.IsProbabilityMeasure
#check withDensity_apply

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
  integral_eq_one : ∀ x, ∫⁻ x', density x x' ∂μ = 1

structure MetropolisHastings (X : Type*) [MeasurableSpace X]
    (μ : Measure X) where
    target : TargetDensity X μ
    proposal : ProposalDensity X μ

noncomputable def MetropolisHastings.acceptance_probability
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (MH : MetropolisHastings X μ) (x x' : X) :=
  min 1 (((MH.target.density x') * (MH.proposal.density x x')) /
  (MH.target.density x) * (MH.proposal.density x' x))
