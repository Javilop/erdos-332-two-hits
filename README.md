# An exact two-hit test for recurring differences · Erdős 332

[Four-page paper](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/499e7e1dfabf0ca7e0362479c22f5edb7d02594f/probes/ARITY.pdf) · [Earlier sufficient condition](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/499e7e1dfabf0ca7e0362479c22f5edb7d02594f/patches/BLOCKS.pdf) · [Independent replay of both papers](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/499e7e1dfabf0ca7e0362479c22f5edb7d02594f/probes/README.md) · [Upstream question](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/332.lean)

**Javi Lopez** · 31 December 2026

Mathematics, implementation and checks by OpenAI Codex (Astra).

For any subset A of the natural numbers let D(A) be the integers with infinitely many representations as a difference from A. The main question asks for sufficient conditions on A under which D(A) has bounded gaps.

**Choose one M ≥ 1.** Take every sample F of at most 2M integers with ternary digits zero or one whose positive differences contain M consecutive integers. For each F there must be a nonnegative translate meeting A in at least two places. Any pair in F may work.

**Some M works if and only if D(A) has bounded gaps.** The run is a finite test on the sample alone. For A we ask only for a single successful translate per sample. For instance, if precisely the positive odd distances recur among the positive distances, M = 2 works. No assumption of density, recurrence or regularity is built into the test.

For any family of inputs, even infinite, the same equivalence holds for the intersection of their recurring difference sets when the successful pair of positions is shared by all inputs. The translation can differ for each input.

## Sharpness

Let m(A) be the least M for which every integer interval [z,z+M) meets D(A), or infinity if none works. The rule at M accepts all inputs with m(A) ≤ M. Passing at M = 2 is compatible with arbitrarily large finite m(A).

If the samples are smaller than 2M, even a countable list of sound two-hit rules misses some single input with zero upper Banach density and m(A) = M. Here each rule may prescribe an arbitrary family of finite samples, with no restriction on location. Every input passing any one rule must have syndetic recurring differences. This describes the precise class in which the bound is sharp.

## What is compared

The [147-line challenge](Challenge.lean) fixes the answer through finite sums of distinct powers of three. It uses the two upstream definitions and the upstream main theorem signature verbatim. Each of the eleven statements has an isolated placeholder in the challenge. [Solution](Solution.lean) and [Audit332](Audit332.lean) have no placeholders and do not import Challenge.

| Lean target in Erdos332 | Meaning |
| --- | --- |
| [erdos_332_exact](Challenge.lean#L67) | Necessary and sufficient entry criterion on arbitrary A |
| [erdos_332](Challenge.lean#L70) | Sufficient direction with the upstream signature |
| [erdos_332_common](Challenge.lean#L73) | Exact shared-pair condition for arbitrary collections |
| [erdos_332_cost](Challenge.lean#L79) | Optimal 2M against countable lists, even on sparse inputs |
| [erdos_332_coverage](Challenge.lean#L91) | Coverage for gap bound M and qualitative soundness |
| [erdos_332_unbounded](Challenge.lean#L100) | No uniform gap estimate from the test parameter |
| [erdos_332_catalogue](Challenge.lean#L107) | Zero upper Banach density and no nonconstant three-term progression |
| [erdos_332_uniform](Challenge.lean#L111) | Earlier unfiltered sufficient condition |
| [erdos_332_simultaneous](Challenge.lean#L114) | Finite collections with separate unfiltered conditions |
| [erdos_332_strict](Challenge.lean#L119) | Strict weakening of positive upper Banach density |
| [erdos_332_all_samples](Challenge.lean#L129) | Classification of sound systems with sparse counterexamples |

The [earlier revision](https://github.com/Javilop/erdos-332-two-hits/tree/13c6b823f2b17ba087d7320bf0890d96d3a33c65) used the unfiltered sufficient condition as its proposed answer. That predicate is retained as `uniformCondition`. The current `erdos_332.answer` is the stronger result in the sense of coverage. The question is open-ended and evaluation of the scope remains a human judgment. No assertion is made about the separate density optimization or a change of community status.

## Reproduce

With Lean 4.36.0, Python 3.11+ and the pinned dependencies available, run

```sh
python3 -IBS verify.py --sources
lake exe cache get Mathlib.Data.Int.Interval Mathlib.Data.Set.Finite.Lattice Mathlib.Order.Bounds.Lattice Mathlib.Order.Interval.Finset.Nat Mathlib.Data.Set.Card Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Data.Nat.Pairing Mathlib.Tactic.Choose Mathlib.Data.Fintype.Order
lake build Challenge Solution Audit332
lake env python3 -B verify.py
lake env leanchecker --fresh -v Audit332
```

[Audit332](Audit332.lean) checks 35 axiom reports. Only `propext`, `Quot.sound` and `Classical.choice` are permitted. The [comparison configuration](comparator.json) fixes all eleven statements with no unspecified definitions. The [preflight workflow](.github/workflows/palomar-preflight.yml) uses the pinned Palomar pipeline on Linux.

Local controls compiled 26 altered challenges for comparison against the same proof export. These include the ternary base, admissible sizes, shared-pair quantifiers, interval endpoints, completeness direction and exact cost. Local comparison used our own prebuilt exports and the default kernel on macOS with the comparator sandbox disabled. The Linux workflow supplies a separate check.

## Related work

The [source snapshot](reference/332.lean.txt) includes a variant about regular approximations by pairs of progressions. Our earlier [gap-increase work](https://github.com/google-deepmind/formal-conjectures/issues/12655) gives sufficient conditions through consecutive gaps. The independent [two-colour proposal](https://github.com/google-deepmind/formal-conjectures/pull/12720) uses eventual monochromatic shifts and density. Here the exact condition uses positive membership on ternary samples, with a matching lower bound in that test class. See [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml) for sources.
