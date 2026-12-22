# Lean proof: directed girth and acyclic sets

Lean 4 and Mathlib v4.37.0-rc2. Everything stated in [Statement.lean](DirectedGirth/Statement.lean) and [ConsequencesStatement.lean](DirectedGirth/ConsequencesStatement.lean) is proved. `N` is the number of vertices.

| Lean theorem | Says |
| --- | --- |
| `polynomialTheorem` | For every `C > 0` there is `c > 0` such that, for large `N`, directed girth at least `C log log N` forces an acyclic set of size `N ^ c` |
| `constructionTheorem` | For every `ε > 0` and large `N` there is a digraph of directed girth at least `(1 - ε) log log N / log log log N` in which every acyclic set has size at most `N ^ ε` |
| `lowerTheorem` | Directed girth `g ≥ 4` forces an acyclic set of size `exp ((log N) ^ (1 - 1 / ⌊g / 2⌋) / 4)` |
| `exactLowerTheorem` | The inequalities behind it, `ε ^ h log N ≥ log (4 / 3)` and, for odd `g`, `ε ^ h log N ≥ log (1 / (ε log 3))` |
| `fixedGirthTheorem` | For every `g ≥ 4` there is `C` such that for every `N ≥ 1` some digraph of directed girth at least `g` has no acyclic set larger than `exp (C (log N) ^ (1 - 1 / (g - 1)))` |
| `sharpPolynomialTheorem` | In `polynomialTheorem` every `c < exp (-2 / C)` works |
| `dichromaticTheorem` | For every `δ > 0` there is `C` such that, for large `N`, directed girth at least `C log log N` gives dichromatic number at most `N ^ δ` |

## What to read

The two statement files contain definitions only. Each was committed before the proofs of its theorems and has not changed since. A digraph is a relation `V → V → Prop`. Loops count as cycles of length one and pairs of opposite arcs as cycles of length two, so directed girth at least three excludes both.

## What is trusted

The definitions in the two statement files, the Lean kernel and Mathlib. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry` and no `native_decide`.

## Files

| File | Contents |
| --- | --- |
| `Cycles` | Closed walks contain cycles; unions of acyclic sets |
| `Lower` | Growth of balls and the lower bounds |
| `Seed` | Acyclic sets in a power of the directed cycle, by linear algebra |
| `Words` | Lexicographic powers of the directed cycle have no short closed walks |
| `Code`, `Hits` | A code of large distance, and maps that meet every large set early |
| `Tuples` | Few tuples of words are acyclic |
| `Shearer` | Shearer's inequality for events, by Hölder's inequality |
| `Product` | The product over intersecting families and the random sample |
| `Parameters`, `Rates` | The choice of the parameters and the two constructions |
| `Consequences` | The two consequences of the lower bound |
| `Audit` | Statements and axioms |

The proof follows Section 3 of the paper, with the same constants. Theorem 3.1 of the paper is `core'` in `Rates.lean`. Shearer's inequality is proved in the form that is needed, by Hölder's inequality.

## Check

```sh
LEAN_PACKAGE_DIR=/path/to/.lake/packages ./check.sh
```

This is a clean build with warnings as errors, a comparison with [audit.txt](audit.txt) and a second pass through the kernel. Without a prebuilt Mathlib use `lake exe cache get && lake build`.

AI systems wrote this proof. No person has checked it. The code is under the [MIT license](LICENSE).
