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
# Two hits on a translate of every finite ternary sample

A sufficient condition for Erdős problem 332. It follows from positive
upper Banach density and also holds on a progression-free example of
zero upper Banach density. There is a simultaneous version. The last
target classifies arbitrary systems of two-hit demands and gives sparse
counterexamples whenever the sufficiency test fails.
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

/-- A single size H, with a possibly different shift for every sample.
The test uses only memberships, never the set of recurring differences. -/
def erdos_332.answer (A : Set ℕ) : Prop :=
  ∃ H ≥ 2, ∀ F : Set ℕ, F.Finite → F.ncard = H →
    (∀ x ∈ F, ∃ E : Finset ℕ, x = ∑ i ∈ E, (3:ℕ)^i) →
    ∃ t : ℕ, ∃ x ∈ F, ∃ y ∈ F, x < y ∧ t+x ∈ A ∧ t+y ∈ A

theorem erdos_332 (A : Set ℕ) : erdos_332.answer A → HasBoundedGaps (D_A A) := by
  sorry

theorem erdos_332_simultaneous {ι : Type} [Finite ι] (A : ι → Set ℕ)
    (h : ∀ i, erdos_332.answer (A i)) :
    HasBoundedGaps {z | ∀ i, z ∈ D_A (A i)} := by
  sorry

theorem erdos_332_strict :
    ((∀ A : Set ℕ, (¬∀ K : ℕ, ∃ L : ℕ, ∀ N ≥ L, ∀ z : ℕ,
       K * (A ∩ Ico z (z+N)).ncard ≤ N) → erdos_332.answer A)) ∧
    (∃ A : Set ℕ, erdos_332.answer A ∧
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
