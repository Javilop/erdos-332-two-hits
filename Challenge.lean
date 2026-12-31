/-
D_A and HasBoundedGaps follow FormalConjectures/ErdosProblems/332.lean at
dcfa7ca3db5d975578c930a07ceb4fe03eaa857f. Apache License 2.0.
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Javi Lopez. Developed with OpenAI Codex (Astra).
-/
module
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Order.Bounds.Lattice
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# An exact two-hit test for recurring differences

One existential parameter followed by finite samples in the ternary
integers with digits zero or one. The test characterizes all inputs.
The sample size is optimal against countable lists of sound two-hit
rules. We also include the earlier sufficient condition on unfiltered
samples under its own name, uniformCondition.
-/

@[expose] public section
namespace Erdos332
open Set
open scoped Classical
noncomputable section
set_option autoImplicit false

noncomputable def D_A (A : Set ℕ) : Set ℤ :=
  { d : ℤ | Set.Infinite { (a, b) : ℕ × ℕ | a ∈ A ∧ b ∈ A ∧ (a : ℤ) - (b : ℤ) = d } }

def HasBoundedGaps (S : Set ℤ) : Prop :=
  ∃ M : ℕ, M > 0 ∧ ∀ z : ℤ, ∃ s ∈ S, z ≤ s ∧ s < z + (M : ℤ)

/-- Exactly one natural parameter is chosen before the samples.
The displayed condition contains only arithmetic and positive tests on entries of A. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ F : Set ℕ, F.Finite → F.ncard ≤ 2*M →
    (∀ x ∈ F, ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i) →
    (∃ d : ℕ, 0 < d ∧ ∀ i < M, ∃ x ∈ F, x+(d+i) ∈ F) →
    ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

/-- A single size H, with a possibly different shift for every sample.
The test uses only memberships, never the set of recurring differences. -/
def uniformCondition (A : Set ℕ) : Prop :=
  ∃ H ≥ 2, ∀ F : Set ℕ, F.Finite → F.ncard = H →
    (∀ x ∈ F, ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i) →
    ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

def BanachZero (A : Set ℕ) : Prop :=
  ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z + N)).ncard ≤ N

namespace Probe

def C : Set ℕ := {x | ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i}

def eligible (M : ℕ) (F : Set ℕ) :=
  F.Finite ∧ F ⊆ C ∧ F.ncard ≤ 2*M ∧ ∃ d : ℕ, 0 < d ∧
    ∀ i < M, ∃ x ∈ F, x+(d+i) ∈ F

end Probe
open Probe

theorem erdos_332_exact (A : Set ℕ) : erdos_332.answer A ↔ HasBoundedGaps (D_A A) := by
  sorry

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  sorry

theorem erdos_332_common {ι : Type} (A : ι → Set ℕ) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} ↔
    ∃ M : ℕ, 0 < M ∧ ∀ F : Set ℕ, eligible M F →
      ∃ x ∈ F, ∃ y ∈ F, x < y ∧ ∀ i, ∃ t : ℕ, t+x ∈ A i ∧ t+y ∈ A i := by
  sorry

theorem erdos_332_cost (M K : ℕ) (hm : 0 < M) :
    let passes := fun (A : Set ℕ) (P : Set (Set ℕ)) =>
      ∀ F ∈ P, ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A
    let gap := fun (m : ℕ) (A : Set ℕ) =>
      ∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(m:ℤ)
    (∃ P : ℕ → Set (Set ℕ),
      (∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard ∧ F.ncard ≤ K) ∧
      (∀ i, ∀ A, passes A (P i) → HasBoundedGaps (D_A A)) ∧
      ∀ A, (∀ l : ℕ, ∃ n : ℕ, ∀ N ≥ n, ∀ z : ℕ, l * (A ∩ Ico z (z+N)).ncard ≤ N) →
        gap M A → (∀ k < M, ¬gap k A) → ∃ i, passes A (P i)) ↔ 2*M ≤ K := by
  sorry

theorem erdos_332_coverage (M : ℕ) (hm : 0 < M) :
    (∀ A : Set ℕ, (∀ z : ℤ, ∃ s ∈ D_A A, z ≤ s ∧ s < z+(M:ℤ)) →
      ∀ F : Set ℕ, eligible M F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) ∧
    (∀ A : Set ℕ, (∀ F : Set ℕ, eligible M F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) →
      HasBoundedGaps (D_A A)) := by
  sorry

theorem erdos_332_unbounded (K : ℕ) :
    ∃ A : Set ℕ, BanachZero A ∧
      (∀ F : Set ℕ, eligible 2 F →
        ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A) ∧
      ¬∀ z : ℤ, ∃ d ∈ D_A A, z ≤ d ∧ d < z+(K:ℤ) := by
  sorry

theorem erdos_332_catalogue : BanachZero C ∧
    ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x+z=2*y → x=y := by
  sorry

theorem erdos_332_uniform (A : Set ℕ) : uniformCondition A → HasBoundedGaps (D_A A) := by
  sorry

theorem erdos_332_simultaneous {ι : Type} [Finite ι] (A : ι → Set ℕ)
    (h : ∀ i, uniformCondition (A i)) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  sorry

theorem erdos_332_strict :
    ((∀ A : Set ℕ, (¬∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ,
       K * (A ∩ Ico z (z+N)).ncard ≤ N) → uniformCondition A)) ∧
    (∃ A : Set ℕ, uniformCondition A ∧
      (∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ, K * (A ∩ Ico z (z+N)).ncard ≤ N) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=2*y → x=y) := by
  sorry

/-- A classification of systems of demands. In the negative direction all sets
in the counterexample can have zero upper Banach density. -/
theorem erdos_332_all_samples {ι : Type} (P : ι → Set (Set ℕ))
    (hf : ∀ i, ∀ F ∈ P i, F.Finite ∧ 2 ≤ F.ncard) :
    let tests := fun (A : ι → Set ℕ) => ∀ i, ∀ F ∈ P i,
      ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A i ∧ t+y ∈ A i
    let sufficient := ∀ A : ι → Set ℕ, tests A →
      HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)}
    let spans := ∀ T : ι → Set ℕ,
      (∀ M : ℕ, ∃ t : ℕ, ∀ d : ℕ, t < d → d ≤ t+M → ∃ i, d ∈ T i) →
      ∃ i, ∃ d : ℕ, ∀ N, ∃ F ∈ P i, ∃ a ∈ F, ∃ b ∈ F, a < b ∧ b-a = d ∧ N < a ∧
        (∀ x ∈ F, a ≤ x ∧ x ≤ b) ∧ ∀ x ∈ F, ∀ y ∈ F, x < y → y-x ∈ T i
    (sufficient ↔ spans) ∧
      (¬spans → ∃ A : ι → Set ℕ, tests A ∧
        (∀ i, ∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ,
          K * (A i ∩ Ico z (z+N)).ncard ≤ N) ∧
        ¬HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)}) := by
  sorry

end
end Erdos332
