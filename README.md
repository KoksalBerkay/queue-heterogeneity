# Concentrating capacity in queues with nonpreemptible background work

Köksal Berkay Denktaş · [ORCID 0009-0008-9261-1007](https://orcid.org/0009-0008-9261-1007) · 18 December 2026

[Zenodo preprint · DOI 10.5281/zenodo.25359622](https://doi.org/10.5281/zenodo.25359622)

This package answers [Kim, Ahn and Righter (2011), Conjecture 1](https://doi.org/10.1239/jap/1308662637).
With fixed total capacity in their all-busy queue, making the two server rates more equal cannot improve the optimal mean primary **sojourn time**. The comparison is strict before a precisely specified plateau. The proof extends to the majorization order for any finite number of servers.

- [Manuscript PDF](paper/Denktas%20-%20Concentrating%20capacity%20in%20queues%20with%20nonpreemptible%20background%20work.pdf) and [LaTeX source](paper/queue-heterogeneity.tex).
- `QueueHeterogeneity.lean` states the original conjecture and the sharp two-server results.
- `QueueHeterogeneity/Comparison.lean` builds the birth–death weights, proves the finite double-sum comparison, and takes it to the stationary limit.
- `QueueHeterogeneity/Policy.lean` checks ordered threshold optimization and its many-server generalization.
- `QueueHeterogeneity/Flow.lean` verifies threshold eligibility, uniqueness of the normalized balance solution, and the aggregate reward from the stationary service-class reset.
- `QueueHeterogeneity/{Two,Plateau,Result,Endpoints}.lean` verifies the two-server reduction, exact formulas, finite attainment, strictness, and endpoints.
- `Audit.lean` and `check.sh` reproduce the kernel build and 15 transitive axiom checks. `proof-audit.txt` records an actual run.
- `scripts/check_examples.py` independently cross-checks the exact arithmetic using only Python's standard library.

## Scope

The Lean main theorem is for the exact stationary threshold-cost functional defined in the paper. The paper derives that functional from the nonpreemptible-background queue. It invokes Little's law and the **preexisting** optimal-threshold theorem of Kim, Ahn and Righter to connect the functional to the social optimum. Those continuous-time model results are not represented as Lean axioms or claimed as part of this formalization. The idle-server model is distinct.

## Reproduce

The project pins Lean 4.36.0 and the matching Mathlib revision. From this directory using Elan, Git, and Python 3, run

    lake exe cache get
    ./check.sh

Build the manuscript by running `pdflatex paper/queue-heterogeneity.tex` twice from the repository root.

## License

[Creative Commons Attribution 4.0 International](LICENSE).
