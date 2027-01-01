# Two rounds of geometric color refinement determine every finite planar point set

**Said Katiyev** · Independent researcher · [ORCID](https://orcid.org/0009-0002-5352-0993)

[Read the preprint](paper/planar-wl.pdf) · [Verification guide](verification/resource-guide.pdf) · [Zenodo](https://doi.org/10.5281/zenodo.25872148) · [Cite this work](CITATION.cff)

How much geometry survives when each point reports only a sorted list of distances to the other points? Two different planar sets can give exactly the same collection of lists. A small addition resolves the ambiguity. Choose any point away from the centroid and mark the distance to that point in every list. The marked lists determine the entire set and the chosen point up to isometry, including reflection.

## Why one round can fail

![Two ten-point configurations on the triangular lattice. The highlighted pair has squared distance 3 in X and 21 in Y.](figures/ten-points.svg)

In each set, all ten distance rows are distinct. Equal labels identify matching rows across the two sets. Any isometry would therefore have to preserve every label. Yet the squared distance between points 1 and 3 changes from **3** to **21**. The solid edges show unit distances.

The example gives a counterexample to Conjecture 5.2 in [Widdowson and Kurlin, arXiv v4](https://arxiv.org/abs/2108.04798v4). Section 3.3 also derives a counterexample from an earlier [54-site construction by Domina and Ceriotti](https://doi.org/10.1063/5.0354408). Whether fewer than ten points suffice remains open in this paper.

## What two rounds recover

Start with a complete graph on distinct points in the Euclidean plane. All initial colors are equal. Each first-round color is the multiset of distances, including the zero self-distance. The second round pairs each distance with the first-round color of its endpoint and retains the previous color.

- **One noncentral point suffices.** Its second-round color determines the pointed configuration up to isometry.
- **Two rounds suffice for every finite planar set.** The ten-point obstruction extends to every larger size, so the bound is sharp for each size from ten onwards.
- **Reconstruction and stability.** Section 5 recovers the unresolved signs by linear algebra over the binary field. Section 6 proves a sharp forward stability bound and gives a three-point obstruction to a uniform Lipschitz inverse.

## Check the results

From the repository root, use Python 3.9 or later. The quick check runs offline with the standard library.

```sh
python3 -I -S -B verification/verify.py
```

On Windows, replace `python3` with `python` if needed. The final line starts with `PASS`. This checks the saved Comparator reports, their input hashes, both ten-point configurations, the larger family through size 100, the 54-site example, the reconstruction tests and the exact separation of the ten-point pair.

### Formal proofs

| Statement | Proof in Lean 4 | Saved report |
| --- | --- | --- |
| Ten-point counterexample | [`wk52_counterexample`](verification/one/project/Solution.lean#L134) | [One round](verification/one/report.json) |
| Reconstruction from one noncentral color | [`wl2_pointed`](verification/two/project/Solution.lean#L77) | [Two rounds](verification/two/report.json) |
| Reconstruction from all second-round colors | [`wl2_complete`](verification/two/project/Solution.lean#L117) | [Two rounds](verification/two/report.json) |

The key [geometric lemma](verification/two/project/Geom.lean#L65) singles out an endpoint with a unique farthest neighbor across the separating line. The [multiplicity argument](verification/two/project/Matching.lean#L126) uses it to rule out inconsistent choices of reflection.

Each `Challenge.lean` uses `sorry` to state the target for Comparator. The two `Solution.lean` modules prove the targets independently, without importing the challenges. Both stored runs report acceptance by all six kernels. The formal conclusions are about distance-preserving bijections. The extension to ambient isometries, the larger family, the reconstruction algorithm and the stability estimates have proofs in the paper. Section 7 gives the exact scope.

### Repeat both Lean builds

Use an unprivileged Linux or WSL2 account with Elan, Lean 4.37.1, Git, Python 3 and bubblewrap. The projects pin Mathlib. The full runs need network access and several gigabytes of free disk space.

```sh
bash verification/reproduce.sh
```

The script creates fresh build directories under your Linux home directory. Look for `one accepted` and `two accepted`. Use `bash verification/reproduce.sh --prepare-only` to check the inputs and prepare the directories without invoking Lean.

## Archive and citation

The [paper directory](paper/) contains the four Zenodo files and their [SHA-256 checksums](paper/SHA256SUMS). The [verification directory](verification/) contains exactly the unpacked [supplement](paper/ESM_1.zip). The article and guide each build from a single LaTeX source with Tectonic.

> Katiyev, S. (2027). *Two rounds of geometric color refinement determine every finite planar point set*. Version 1.0. Zenodo. [doi:10.5281/zenodo.25872148](https://doi.org/10.5281/zenodo.25872148)

The author directed the research and requested formal verification and a separate AI-assisted review. ChatGPT and Codex contributed to the literature search, examples, proofs, formalization, tests and writing. The final page of the paper describes these contributions.

The paper and guide use **CC BY 4.0**. The original code uses **MIT**. See [license scope and notices](LICENSE.md).
