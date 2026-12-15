# Erdős 827 · H2 handoff

**H2 is open.** On `work/erdos827-r2-h2` at `f59338736d2`, start with [Remaining](local_H2.lean#L2851). Prove it and apply `LocalH2.h2_iff_remaining.mpr` to recover [the reduction's H2](reductions/Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R2.H2.R2.lean). Keep this checkout. The local proof and ignored `.oma/` files are absent from a fresh clone. The untracked `proofs/` file is an older prototype. Leave PR #294651 untouched.

## Verified Lean state

[local_H2.lean](local_H2.lean) has 2,956 lines. Lean 4.33.1 reports zero errors, warnings or `sorry` occurrences. All 59 `#print axioms` checks list only `propext`, `Classical.choice` and `Quot.sound`. Recheck from the repository root.

```sh
cd .oma/formal-conjectures
lake env lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false ../../local_H2.lean
```

Find five of 37 points in general position whose ten triangles have distinct circumradii. Keep the rectangular-conic hypothesis in `Remaining`. Exactly two hubs have ≥13 incident triangles at radius r. A four-hit site belongs to two triangles through each hub, all four distinct. D sums 34 minus the ordered equal-radius partner count over each chord. A fully matched triangle has a partner on every edge.

`sharp_profile` gives D ≤ 2058 and ≥5046 fully matched triangles. D is even. With no rainbow five, apply `outside_split`. An outside five omits at least one chord endpoint.

| Case | Verified constraints |
|---|---|
| A, D ≥ 1334 | Each chord has ≥4156 outside fives with clean four-faces and ≥3 collision-free sites. `high_degree_sum` and `high_overlap` give hub degree sum ≥62, ≥27 common neighbors and ≥21 four-hit sites. |
| A2, second radius | At threshold **D−12**, either `thirdSite` holds or `second_lens` gives another pair with the same 62/27/21 bounds. `cross_overlap` gives ≥17 shared neighbors and ≥5 shared four-hit sites across the pairs. Saturation is not guaranteed. |
| A2, D ≥ 1992 | At **D**, either `thirdSite` holds or `triple_overlap` gives three distinct radii including r, each with degrees 36+36, sharing ≥31 neighbors and ≥25 four-hit sites. Hub pairs may differ. |
| B, D ≤ 1332 | ≥5772 fully matched triangles. `low_inside_tips` gives a chord B with ≥26 fully matched completions W and ≥727 confined outside fives. By `confined_obstruction`, every collision apex lies in W and requires a radius other than r. The five need not lie inside W. |

## What remains

- **H1 dependency.** H2 restricts only r. For D ≥ 2054, `top_elsewhere` forces a three-hub witness at a different radius. Sibling H1 would discharge this alternative. `bound_with_H1` gives D ≤ 2052 conditionally. H1 at D does not automatically handle D−12.
- **A.** Test simultaneous realization of the required fans with every third vertex in the same X. `four_centres` fixes two center sums at each site. Those identities alone do not supply the third vertices. `shared_path` requires two shared edges. Even ruling out triple saturation leaves the lower part of A and the three-hub alternatives.
- **B.** Show that the chord matches and the collisions covering all 727 fives cannot coexist in one configuration, or extract a rainbow five directly.

## Ruled-out local shortcuts

These examples refute local implications only. Run the linked Python scripts with Python 3, SymPy and mpmath. The constructions define the coordinates exactly. CSVs are rounded previews.

- [Anchored selection](.oma/Tip827Coverage.py). With endpoints (0,0), (1,0) and six tips (−6,−2), (−3,−6), (−3,−5), (0,1), (1,7), (3,−3), all 20 anchored fives fail and four outside fives succeed. An abstract GF(8) coloring blocks all 20/35/56 anchored fives for 6/7/8 tips despite clean four-faces.
- [Outside selection](.oma/Tip827Outside.py). Endpoints (28,31), (11,−32) and (t,60/t) for t = ±2, ±3, ±4 block all 36 local outside fives. All 20 anchored fives succeed. The 37-point extension has D = 22492.
- [Single triangle](.oma/Tip827ThreeColours.py). An isolated edge plus a 34-cycle yields 34 clean partners. [Triple fan](.oma/Tip827TripleFan.py) retains all 34 with degrees 35/13/13 at the same apex. Both have D = 22576.
- [One radius](.oma/Tip827Euclidean.py) · [coordinates](.oma/Tip827Euclidean.csv). Hubs (0,0), (0.001,0) give 62 unit-radius triangles and 27 four-hit sites, IDs 6–32. Radii 2 and 3 have no triangles.
- [Three radii](.oma/Tip827MultiFan.py) · [coordinates](.oma/Tip827MultiFan.csv) · [104 triangles](.oma/Tip827MultiFanTriangles.csv). Radii 100/101/103 share 12 genuine four-hit sites, IDs 6–17. Degrees are 16+16, 16+16 and 20+20. These fans are unsaturated.

[Tip827Supply.py](.oma/Tip827Supply.py) checks threshold arithmetic only. See [WORKLOG.md](WORKLOG.md) for derivations and earlier trials.
