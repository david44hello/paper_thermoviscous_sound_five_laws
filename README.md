# No Homogenized Rigid Porous Material Can Damp Sound per Wavelength Beyond a Limit Set by the Gas Alone

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/FLNPK.CZDMC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25766931  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25766930

## Abstract

A sound wave in a narrow pore loses energy to viscosity and to heat conduction. If the pore also carries a temperature gradient, the wave can gain energy, and thermoacoustic engines turn heat into sound in this way. We prove five laws that bound these losses and gains, many of them for pores of general three-dimensional shape, within linear time-harmonic models of a viscous, heat-conducting ideal gas in a rigid solid. The simplest law concerns homogenized rigid porous materials, whose pores are much smaller than the wavelength. No such material can damp sound per wavelength beyond a limit set by the gas alone (law 4 below). (1) Take a closed resonator with a linear background temperature $`T_0`$, constant viscosity and conductivity, and walls that are isothermal or conduct heat like the gas. An oscillation of constant amplitude and angular frequency $`\omega`$ is possible there only if $`(c_s/\omega)|\nabla\ln T_0|`$ exceeds $`2\sqrt{\mathrm{Pr}(\gamma-1)}`$ somewhere in the gas, where $`c_s`$ is the speed of sound, $`\mathrm{Pr}`$ the Prandtl number and $`\gamma`$ the ratio of specific heats. This condition is necessary, and we know of no unstable resonator of this class. In one-dimensional channel models the same argument gives ceilings for the efficiency of engines and refrigerators. (2) For straight pores without heat conduction along the pore, in the limit of steep gradients and then of narrow pores, the best efficiency of a standing-wave stack tends to a value strictly below the Carnot efficiency. The shape of the cross-section alone fixes this value: $`80.4\%`$ of Carnot for parallel plates and $`70.3\%`$ for circular tubes. In regenerators with three-dimensional pores, our lower bound for the relative loss at low frequency is larger than for straight pores by the factor $`\sqrt{k_0'/k_0}\ge 1`$, where $`k_0`$ is the viscous and $`k_0'`$ the thermal permeability. (3) With heat conduction along the pore, the local efficiency, as a fraction of Carnot, is bounded by a function of one dimensionless number. This number contains the pressure amplitude and the frequency, but not the temperature gradient. (4) In every homogenized rigid periodic porous medium, the wavenumber $k$ of sound satisfies $`|\operatorname{Im}k|/\operatorname{Re}k<\sqrt{\gamma}`$ at every frequency. For straight pores, this ratio stays below $1$ for all cross-sections and all frequencies if and only if $`\mathrm{Pr}\le\gamma/(\gamma-1)`$. For a porous layer on a rigid wall with reflection coefficient $R$, the integral of $`-\ln|R|/\omega^2`$ over all frequencies, divided by the low-frequency limit of the integrand, has a ceiling that does not depend on the porosity. (5) The static thermal resistance between gas and solid is at least the sum of the resistances of the gas and of the solid, each computed with the interface at constant temperature. If the solid holds the fraction $`\chi_s`$ of the total heat capacity, the acoustic power at low frequency is at most of order $`\chi_s^2`$, uniformly as $`\chi_s\to 0`$, as for solids that lose their heat capacity in the cold. Numerical solutions in $14$ periodic pore geometries accompany the laws, and $88$ published data points are consistent with them.

## Contents

- `paper/thermoviscous_sound_five_laws_v1.pdf`: the paper (v1, 41 pages).
- `paper/thermoviscous_sound_five_laws_v1.tex`: its LaTeX source.
- `paper/figures/fig1_law1_onset_carnot.pdf, paper/figures/fig2_law2_sw_tw_dichotomy.pdf, paper/figures/fig3_law3_theta_envelope.pdf, paper/figures/fig4_law4_porous_duality.pdf, paper/figures/fig5_convergence_cells.pdf, paper/figures/fig6_law5_conjugate_cryo.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 20:11:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982210** (`2026-12-29 20:41:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
