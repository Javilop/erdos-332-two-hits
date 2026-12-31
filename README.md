# Two hits suffice for recurring differences

**Javi Lopez** · 31 December 2026

Mathematics, implementation and checks by OpenAI Codex (Astra).

[Erdős problem 332](https://www.erdosproblems.com/332) asks for sufficient
conditions on a set A of natural numbers. Write D(A) for the signed integers
that occur infinitely often as differences of elements of A.

**Choose one H ≥ 2.** Take any H distinct nonnegative integers whose ternary
digits are all 0 or 1. Some nonnegative translate of these H numbers must put
at least two of them in A. Both the shift and the pair can change with the
sample. This condition implies that D(A) meets every interval of a fixed
positive length. The same conclusion holds for the intersection of the D(A)
of any finite list of sets satisfying the condition, each with its own H.

The test uses membership in A. It makes no assumption on D(A) or on
recurrence. It is strictly weaker than positive upper Banach density. For
example, take A to be the set of numbers with those ternary digits, starting
with 0, 1, 3, 4, 9, 10, 12, 13. It passes with H = 2 using shift zero,
has zero upper Banach density and contains no nonconstant three-term
arithmetic progression.

**Scope.** This is a proposed answer to an open-ended question. The
condition on A is sufficient. The exact equivalence below classifies
*which families of tests suffice* for all inputs. It does not characterize
each A individually. Whether the answer has the scope intended by Erdős
and Graham remains a matter for mathematical review.

[Paper and full development](https://github.com/Javilop/erdos-332-syndetic-completeness/blob/70ea42ced850dceda8397a54a5ed082d70677005/patches/BLOCKS.pdf)
· [Source modules](https://github.com/Javilop/erdos-332-syndetic-completeness/tree/70ea42ced850dceda8397a54a5ed082d70677005/patches)
· [Upstream question](https://github.com/google-deepmind/formal-conjectures/blob/dcfa7ca3db5d975578c930a07ceb4fe03eaa857f/FormalConjectures/ErdosProblems/332.lean)

## What is compared

The [81-line challenge](Challenge.lean) fixes the answer explicitly as a
predicate over finite sums of distinct powers of three. It uses the two
upstream definitions and the upstream main theorem signature verbatim. The
four isolated statement placeholders are outside the proof dependencies.
The [solution](Solution.lean) imports only Mathlib modules. All target names
below are in namespace `Erdos332`.

| Target | Claim |
| --- | --- |
| [`erdos_332`](Challenge.lean#L45) | The two-hit hypothesis implies bounded gaps, including on the negative half-line. |
| [`erdos_332_simultaneous`](Challenge.lean#L48) | Finite intersections have bounded gaps under the same test. |
| [`erdos_332_strict`](Challenge.lean#L53) | Positive upper Banach density implies the test, with a progression-free witness to strictness. |
| [`erdos_332_all_samples`](Challenge.lean#L63) | Exact classification for arbitrary systems of finite two-hit tests, with sparse counterexamples whenever it fails. |

The paper's general digit alphabets, sharp quota thresholds, descriptive
complexity and automata results lie outside these four comparisons.

## How the proof works

1. **Density.** Suppose a finite sample F in [0,M] never scores twice.
   On pairs (x,a) with x in F and a in A inside [z+M,z+N), the map
   (x,a) ↦ a−x is injective into [z,z+N). Restoring the first M positions
   gives H·|A ∩ [z,z+N)| ≤ N + HM for H = |F|. The estimate is uniform
   in z. Thus every H above the reciprocal of the positive upper Banach
   density suffices. Lean uses integer inequalities for the zero-density
   predicate and derives existence of a suitable H.
2. **Recurrence.** Add a fresh high ternary digit to an entire sample.
   Its translates now give two hits arbitrarily far out. Some pair occurs
   infinitely often. Joining two ternary numbers when their difference
   recurs gives a graph with finite independence number. Finite Ramsey
   gives the same property for the common graph.
3. **Gaps.** Arbitrarily long gaps would let us double an independent
   set repeatedly. Balanced ternary allows two high-digit shifts whose
   difference sits well inside the chosen gap. All cross-differences
   then miss the common set, contradicting the independence bound.
4. **Classification.** Give each index i a family of finite samples, all
   of size at least two. For every collection of sets Tᵢ of positive
   integers with union containing arbitrarily long intervals, some index
   must have tests of one fixed span arbitrarily far out, with every
   positive pair difference in its Tᵢ. Only finitely many normalized
   shapes have a given span, so this is Theorem 3's repeated-shape test.
   If it fails, one can place isolated pairs at increasing distances so
   that every demand is met while each forbidden positive difference
   occurs only finitely often. The constructed inputs all have zero upper
   Banach density. The index type in this comparison may be infinite.

## Reproduce

Lean 4.36.0 and Mathlib v4.36.0 are pinned. From the repository root run

```sh
python3 -B verify.py --sources
lake exe cache get
lake build Challenge Solution Audit332
lake env python3 -B verify.py
lake env leanchecker --fresh -v Audit332
```

The [CI workflow](.github/workflows/verify.yml) requests just the imported
Mathlib modules and their dependencies. Audit332 imports Solution and checks
18 axiom reports. Only `propext`, `Quot.sound` and `Classical.choice` are
permitted. The [comparison configuration](comparator.json) fixes all four
statements. It has no unspecified definitions. The separate
[preflight workflow](.github/workflows/palomar-preflight.yml) uses the
pinned Palomar pipeline on Linux.

Local checks included 14 altered statements or definitions, each compiled
and rejected against the same proof export. These cover the base, quantifier
on H, signed order, interval endpoint, distinctness, common intersection,
progression, density interval, endpoints, thickness, containment,
equivalence and the two counterexample clauses. The local macOS comparison
used our own prebuilt exports with the default kernel and the comparator
sandbox disabled. It is a development check. See the Linux run for
the independent pipeline.

## Relation to other work

The [source snapshot](reference/332.lean.txt) also contains a variant
about regular approximations by pairs of progressions. Here the hypothesis
is a finite membership test on ternary samples. Our earlier
[gap-increase work](https://github.com/google-deepmind/formal-conjectures/issues/12655)
uses inequalities on consecutive gaps. The separate
[two-colour proposal](https://github.com/google-deepmind/formal-conjectures/pull/12720)
asks when an individual input has syndetic recurring differences. Our
fourth target quantifies over all inputs passing a prescribed system of
tests. No priority claim is made for the general density or packing facts.
See [NOTICE](NOTICE) and [formalization.yaml](formalization.yaml) for sources.
