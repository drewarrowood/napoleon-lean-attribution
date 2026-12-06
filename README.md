# napoleon-lean-attribution

For any three points in the complex plane, the centroids of the equilateral triangles erected on the three sides, all to the left or all to the right, form an equilateral triangle.

Lean checks the steps from the stated definitions; it does not check that the definitions match the classical statement, and it says nothing about who discovered the theorem or why it bears Napoleon's name.

## Statements

Points are complex numbers. On the directed side from `z` to `w`,

```text
centroid s z w = (z + w) / 2 + s * I * (w - z)
apex s z w     = (z + w) / 2 + 3 * s * I * (w - z)
```

`I * (w - z)` points to the left of `z → w`. The two shifts with `s ^ 2 = 1 / 12` are

* `innerShift = √3 / 6`, to the left of each directed side;
* `outerShift = -√3 / 6`, to the right.

`positivelyOriented A B C` means `C` lies to the left of `A → B`. For such a triangle the interior is the left side of `A → B`, `B → C`, and `C → A`, so `innerShift` is inward and `outerShift` is outward. That comparison is proved (`left_im_cycle`, `centroid_offset_im`, `outer_centroids_lie_outward`, `inner_centroids_lie_inward`).

`napoleon_outer` and `napoleon_inner` state the distance equalities `dist Ga Gb = dist Gb Gc` and `dist Gb Gc = dist Gc Ga`, where `Ga`, `Gb`, and `Gc` are the centroids on sides `BC`, `CA`, and `AB`. `apex_equilateral` shows that `apex` completes an equilateral triangle on the side, and `centroid_eq_of_apex` shows that `centroid` is the average of the three vertices.

`rutherford_1825_question_1439` is the same statement as `napoleon_outer`, proved by the term `napoleon_outer`. The kernel accepts either declaration name.

`right_isosceles_napoleon_nontrivial` is the triangle with vertices `0`, `1`, and `I`: it is positively oriented, and both Napoleon sides are nonzero.

## Prior formalization

An independent Lean 4 + Mathlib formalization, not copied here, is [jpbald93/napoleon](https://github.com/jpbald93/napoleon).

## Provenance

Grünbaum calls W. Rutherford's question 1439 in *The Ladies' Diary* for 1825 the earliest known published formulation. Proofs were printed in the 1826 issue. Napoleon is not mentioned. See Branko Grünbaum, "Is Napoleon's Theorem Really Napoleon's Theorem?", *American Mathematical Monthly* 119 (2012), [PDF](https://faculty.washington.edu/moishe/branko/BG292%20Napoleon's%20theorem.pdf).

Wikipedia's article [Napoleon's theorem](https://en.wikipedia.org/wiki/Napoleon%27s_theorem) reports that the result also appears in the University of Dublin gold-medal examination papers of October 1820.

Napoleon died on 5 May 1821 ([Wikipedia: Napoleon](https://en.wikipedia.org/wiki/Napoleon)).

Grünbaum writes that the earliest known printed attribution to Napoleon is Aureliano Faifofer's textbook, 17th edition, 1911: "Teorema proposto per la dimostrazione da Napoleone a Lagrange." He also writes that what is documented is that in 1797 Napoleon discussed Mascheroni's compass-only constructions with mathematicians.

Attribution doubtful.

## Declarations

| Declaration | Location |
| --- | --- |
| `Napoleon.innerShift` | `Napoleon/Basic.lean:53` |
| `Napoleon.outerShift` | `Napoleon/Basic.lean:56` |
| `Napoleon.centroid` | `Napoleon/Basic.lean:59` |
| `Napoleon.apex` | `Napoleon/Basic.lean:64` |
| `Napoleon.positivelyOriented` | `Napoleon/Basic.lean:76` |
| `Napoleon.napoleon_of_offset` | `Napoleon/Basic.lean:218` |
| `Napoleon.napoleon_outer` | `Napoleon/Basic.lean:249` |
| `Napoleon.napoleon_inner` | `Napoleon/Basic.lean:261` |
| `Napoleon.rutherford_1825_question_1439` | `Napoleon/Basic.lean:272` |
| `Napoleon.centroid_eq_of_apex` | `Napoleon/Basic.lean:281` |
| `Napoleon.apex_equilateral` | `Napoleon/Basic.lean:323` |
| `Napoleon.centroid_offset_im` | `Napoleon/Basic.lean:349` |
| `Napoleon.left_im_cycle` | `Napoleon/Basic.lean:368` |
| `Napoleon.outer_centroids_lie_outward` | `Napoleon/Basic.lean:408` |
| `Napoleon.inner_centroids_lie_inward` | `Napoleon/Basic.lean:429` |
| `Napoleon.right_isosceles_napoleon_nontrivial` | `Napoleon/Basic.lean:472` |

## Build

Toolchain: Lean `v4.36.0` (`lean-toolchain`). Mathlib `v4.36.0`, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, pinned in `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get
lake build
bash scripts/check_axioms.sh
```

`scripts/check_axioms.sh` rebuilds and checks the `#print axioms` output. The recorded output is `AXIOMS.md`. GitHub Actions (`.github/workflows/ci.yml`) runs the same build and check.

The formalization was produced with an AI coding agent at the direction of the Napoleon Bonaparte likeness in Drew Arrowood's house. The Lean kernel checks every proof.
