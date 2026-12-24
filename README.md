# Reciprocal Equilateral Geometry

`ReciprocalEquilateralGeometry.lean` formalizes the exact constructions in the revised manuscript and the nineteen-crossing site diagram.

- The 112 × 112 square is checked cell by cell. The additive triples, fourteen canonical partitions, and signed partition are also checked.
- The seven equilateral loci give the 21 squared separations, the measures `1:4:9:12`, the Fibonacci sequence `3:5:8:13:21`, and the equilibrium `13/26 = 1/2`. The 21- and 84-triangle subdivisions cover the same elementary grid, and the 168 circles have distinct center-radius pairs.
- The geometric proofs cover reflection, golden-ratio scaling, alternating equilateral lobes, and their shared contacts. A parabola through each pair of contacts and its triangle apex gives an exact interpolation for the visible wave.
- `manuscriptLobe` provides the nine intervals between the first ten crossings. `siteLobe` provides the eighteen intervals between the first nineteen crossings in six groups of three.

The ordinate definitions use successive infima of exact zero heights of Mathlib's `riemannZeta`. The source contains no decimal replacements for those heights. `CertifiedZetaHeights` specifies the analytic input: the heights are attained at zeros on the critical line, in order, with no omitted smaller positive ordinate. Lean proves that any such certificate gives the exact ordinates and the stated crossings. The manuscript and diagram do not supply proofs of those analytic certificates.

## Build

Use Elan with the included Lean 4.24.0 toolchain.

```sh
lake exe cache get Mathlib.Data.List.Sort Mathlib.NumberTheory.LSeries.RiemannZeta \
  Mathlib.Tactic.Linarith Mathlib.Tactic.NormNum Mathlib.Tactic.Ring
lake build
```

The larger finite certificates use Lean's `native_decide`.
