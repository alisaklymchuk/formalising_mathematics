module

public import Mathlib.Tactic -- imports all of the tactics in Lean's maths library
public import Mathlib.MeasureTheory.Integral.Lebesgue
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.MeasureTheory.Measure.WithDensity

variable (X : Type*)
variable [MeasurableSpace X]

variable (λ : Measure X)

structure ProbabilityDensity (X : Type*) [MeasurableSpace X]
    (λ : Measure X) where
  density : X → ℝ≥0∞
  measurable_density : Measurable density
  integral_eq_one : ∫⁻ x, density x ∂λ = 1
