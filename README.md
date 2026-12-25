# Rigidity and stability in tilings of finite abelian groups

Lean proofs and finite checks for the paper by Hiro Nakanishi.

## Reproduce the checks

Install Lean with elan and use the toolchain specified in this repository. The first
build needs internet access to fetch the dependencies pinned in the Lake manifest.
Use Python 3.10 or newer and GNU Make. Run the commands in the repository root.

~~~sh
make check
lake exe cache get
make audit
~~~

The Python programs use the standard library. The Lean audit builds the imported
EPDF modules, checks the additional proofs, compares the axioms of 92 selected
declarations with [the recorded output](verification/axioms.txt), and checks
[the dependency diagram](verification/dependencies.md) against the proof terms.
The three allowed axioms in the record are propext, Classical.choice and Quot.sound.

## Correspondence with the paper

| Result | Starting point |
| --- | --- |
| Rigidity, nearest subgroups and stability | [Audit.lean](verification/Audit.lean) lists the declarations imported from EPDF |
| Prime-plane classification and replacement of a factor | [PrimePlane.lean](EPDF/PrimePlane.lean) and the declarations in Audit.lean |
| Section 7.3, mean distance on prime planes with varying family size | [PlaneLimit.lean](verification/PlaneLimit.lean), plane_distance and plane_stability |
| Section 8.1, periods and the Hajós property | [PeriodsLimit.lean](verification/PeriodsLimit.lean), period_residual, far_periods, far_aperiodic, hajos_count, hajos_bound and hajos_stability |
| Three-point bound and finite subgroup criterion | [OddClosure.lean](verification/OddClosure.lean), in particular gap_bound_three and small_error_closed |
| Theorem 2 for any finite abelian tile | [TilingGap.lean](verification/TilingGap.lean), tiles_iff, tile_repair, tile_preserve and arbitrary_tile |
| Theorem 2, simultaneous replacement in any pairwise tiling family | [TilingGap.lean](verification/TilingGap.lean), simultaneous |
| Sharp cutoff at 2/9, arbitrary complements, mean distance and both endpoints | [TilingGap.lean](verification/TilingGap.lean) and [SharpCutoff.lean](verification/SharpCutoff.lean) |
| Gold graphs for every fixed family size and the superquadratic comparison | [GoldSelection.lean](verification/GoldSelection.lean) |
| Equality in the distance bound and density | [Equality.lean](verification/Equality.lean) |
| Odd families and the distance limits | [OddClosure.lean](verification/OddClosure.lean) and [Matched.lean](verification/Matched.lean) |
| Alternative proof using cliques | [Graph.lean](verification/Graph.lean), [Cayley.lean](verification/Cayley.lean), [GraphLimit.lean](verification/GraphLimit.lean) |
| Finite parity estimate and character sum on a union of lines | [Review.lean](verification/Review.lean) |
| Collinear triples | [Projective.lean](EPDF/Projective.lean) uses a secant count |
| Examples, Algorithms 1 and 2, and exhaustive small cases | [examples.py](verification/examples.py) and [review.py](verification/review.py) |
| Order 351 example and simultaneous replacement for unequal sizes (Python) | [unequal_tiles.py](verification/unequal_tiles.py) |

In Section 8.1, periodCount sums the sizes of the translation stabilizers
minus one per factor. The lemma periods_eq_erase identifies those translations
with the nonzero periods in [Periods.lean](EPDF/Periods.lean). Apply
period_residual to the fit given by EPDF.Critical.means to obtain the
unnormalized residual bound. The proof of hajos_stability uses the Hajós
property of the ambient groups directly. It does not assume the periodicity
of the chosen factors. The classification of such groups is not formalized.
The more general period_stability allows any eventually positive uniform
lower bound on the ratio of periodCount to the number of factors.
For fixed family size, periodic_eventually_closed uses just one periodic
factor at each sufficiently large index.

The theorem arbitrary_tile uses unique **sum** representations. It does not require equal factor sizes, symmetry or zero in either set. The theorem simultaneous applies this result to each selected factor in a pair, allowing arbitrary index sets. The theorem pair treats the ExactFamily specialization. For equal-sized T and H, twice the number of points of T outside H is the size of the symmetric difference. The finite estimate hajos_bound gives mean distance at most nine times the square root of twice the normalized residual.

The selected declarations cover mathematical results. Some arguments differ from
the proofs printed in the paper. The Python implementations and the manuscript
itself are outside the Lean audit. Finite enumeration checks the indicated orders
only. The projective tests enumerate all pairs in PG(3,2) and individual four-point
sets in PG(3,3).
