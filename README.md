# Balance Laws for Growing Clone Trees at a Population Hitting Time

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24727101.svg)](https://doi.org/10.5281/zenodo.24727101)

**KJye Wang · Technical report, version 0.1**

[Paper](manuscript/manuscript.pdf) · [Proof and formalization register](verification/theorem_mapping.md) · [Source revision and editorial scope](verification/provenance.md) · [Related work](verification/literature.md)

## Abstract

We study weighted clone trees when a branching population first reaches a prescribed size. In a neutral pure-birth model with a fixed marking probability, the entropy balance tends to zero in every positive moment, even as its atom at zero disappears. With finitely many communicating types and positive death rates, the same balance instead converges to an explicit ratio of branching expectations. In the rare-mark regime a forest of marked families gives a total-variation limit. We derive the corresponding laws for conservative balance, effective outdegree and a distance-weighted measure of branching. The distance-weighted score has a nondegenerate limit under fixed neutral marking, and a different scale at rare marking. All limits specify the endpoint and the treatment of surviving ancestors.

## Reproduction

Build the report with `cd manuscript && tectonic main.tex`. The distributed PDF is in `manuscript/manuscript.pdf`. With Python 3.11 or newer, run the following from the repository root. The programs use the standard library. The results include exact finite-state comparisons, certified probability enclosures and numerical illustrations of a limiting mean.

```sh
python3 -B computation/E06/verify.py
python3 -B computation/E06-1/verify.py
python3 -B computation/E06-6/verify.py
python3 -B computation/E06-07/rare_star.py
python3 -B computation/E06-07/neutral_boundary.py --check
python3 -B computation/E06-07/verify_metrics.py
```

To build and audit the formal components, run `cd formalization && sh verify.sh`. The full population and distance-boundary limits have written proofs; individual formal statements and checks are identified in the register. [Verification results](verification/verification_report.md)

## Archive and rights

GitHub maintains the report and its reproducible materials. Stable editions are archived on Zenodo. Cite the version DOI for the edition used. Substantive revisions use Zenodo’s new-version feature and receive a version DOI in the same series. The paper and research documentation use CC BY 4.0 and original software uses MIT. Third-party material retains its original terms. [Full rights notice](LICENSE) · [Citation metadata](CITATION.cff)

Wang, KJye (2026). *Balance Laws for Growing Clone Trees at a Population Hitting Time* (Version 0.1). Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24727101) · [All versions](https://doi.org/10.5281/zenodo.24727100) · [Archived files](https://zenodo.org/records/24727101)
