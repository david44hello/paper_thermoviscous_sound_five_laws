<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Lean checks qualified versions of the five laws in the weak-field, spectral and effective-fluid models described below. The proofs use explicit hypotheses and no custom Lean axioms. The claim map links 163 analytical statements. Of these, 44 are proved within the specified mathematical ranges and 119 use named hypotheses. These counts include supporting results and examples.

The external inputs include trace and Green formulas, Poincaré and Rellich estimates, and spectral resolutions (Evans, Grisvard and Temam). The proofs also use one-dimensional substitution for absolutely continuous functions, channel and wall laws (Rott, Swift and the cited boundary-layer studies), Stieltjes representations (Avellaneda and Torquato, Lafarge et al.), small-hole and domain limits (Ozawa, Cioranescu and Murat, Daners), and a passive reflection sum rule (Nussenzveig, Rozanov, Bernland, Luger and Gustafsson). These external inputs are not proved in this repository. The [guide](WHAT_TO_READ.md) gives their roles and the precise model assumptions.

The strict gradient floors for the Darcy and conjugate cells are necessary conditions for positive generated power. The large-conduction tuning is a spectral length condition. The heat-capacity bound concerns generated power in units of the reference power density within the low-frequency window. At fixed positive frequency, large solid heat capacity leads to a harmonic fluid problem. The unrestricted gradient floors, an interpretation in terms of hydraulic radius for varying shapes and a static endpoint at fixed frequency are outside these results. Numerical experiments, benchmark data and sampled decimal optima are outside the formalization.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Checks the proof library and reports the axioms used by each mapped declaration | Passed |
| nanoda | Independently checks the proof of the selected theorem with its dependencies | Passed |
| Comparator | Checks that the proved Lean statement matches the separate statement for the prismatic equivalence and added strict example | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_thermoviscous_sound_five_laws/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# No Homogenized Rigid Porous Material Can Damp Sound per Wavelength Beyond a Limit Set by the Gas Alone

Dave Goel

[Paper](https://doi.org/10.5281/zenodo.25766931) · [Proof guide](WHAT_TO_READ.md) · [Claim map](CLAIM_MAP.tsv)

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_thermoviscous_sound_five_laws).

## What the proofs establish

| Law | Principal conclusion | Starting point |
| --- | --- | --- |
| 1 | Fractional energy balance, drive bound, onset and finite-temperature-ratio ceilings | Theorems 3.1, 3.2 and 3.4 use weak field equations, trace and integration formulas, a prescribed frozen-cell work balance and the stated global energy, drive and error hypotheses. The temperature substitution uses the one-dimensional absolutely continuous change of variables. |
| 2 | Maximum power, standing and traveling wave optima, spectral limits and the Darcy penalty | Theorems 4.1, 4.2, 4.4 and 4.6 use the Dirichlet resolution and weak Stokes and Poisson equations, a reduced channel model, smooth-wall asymptotics and the Darcy approximation where indicated. |
| 3 | A conduction envelope, its inverse, asymptotics, optimal phase and global extension | Theorem 5.1 uses the isothermal-wall relaxation, spectral concentration for attainability and the local channel conditions for the global bound. |
| 4 | The strict gas ceiling, sharp prismatic barrier, low-frequency transition, Rayleigh floor and normalized absorption bound | Theorem 6.1 and Corollary 6.2 use the Stieltjes representation, the dispersion law, spectral pairings and prescribed domain convergence, the rigid-backed slab model, the static thermal moment, permeability order and a general passive sum rule. |
| 5 | Series resistance, flux equality, flat-wall threshold and uniform heat-capacity penalty | Theorem 7.1 uses coupled weak Poisson and harmonic cell equations, a periodic Poincaré estimate, Darcy velocity and the parallel flat-wall model in their respective ranges. |

[The proof guide](WHAT_TO_READ.md) identifies the analytical inputs, qualifications and limits of each model. In particular, the three-dimensional results are implications from the stated field or spectral data. The files do not construct a Sobolev theory on every Lipschitz pore or prove convergence from microscopic flow to the homogenized model. The question of stability away from oscillatory onset is outside the proof.

## Reproduce the checks

Run these commands from this directory with Elan, Python 3 and a POSIX system with Bash and GNU coreutils. The Lean toolchain and Mathlib are pinned to 4.37.1. The first run needs access to the pinned dependencies.

```bash
./scripts/check.sh
lake --no-cache comparator
./scripts/kernel_replay.sh
```

The first command verifies source hashes, builds the library and compares Lean's output on [PrintAxioms.lean](PrintAxioms.lean) with the published axiom report linked from the guide. The second compares **one theorem**, the equivalence from Theorem 6.1(2) for represented ducts with an added strict violation above threshold under the stated spectral, dispersion and square-domain assumptions, against [RegistryChallenge.lean](RegistryChallenge.lean). The statement file intentionally has one unproved goal. The solution imports only the proof library, which has no open goals.

The third command replays the compiled library with both native checkers, then exports its safe declarations, including private helpers, and runs the export checkers supplied by the toolchain. Logs and the export are retained in `.lake/kernel_replay/`. To include a second NanoDa binary, pass `--second-nanoda /path/to/nanoda_bin`. The comparison and the full replay have different scopes. Neither check determines whether a mathematical model applies to a physical specimen.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
