# Quantum optics figures and data

`assets-only` stores figures, data and downloadable files for [physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics). It has its own root commit and no build workflows. Keep its history separate from the library. Add new commits, never merge or rewrite this branch, and link to a specific commit so that earlier results remain reproducible.

## Finite observation of the carrier-envelope offset

The two-tooth example shows how the readout at 20 MHz depends on observation time and detector bandwidth. Passing DC can give a nonzero reading at 25 ns even when the 20 MHz coefficient vanishes. See [pull request #15](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/15) for the proofs and assumptions.

![The true 20 MHz beat recovers every 25 ns. Passing DC can mimic a cancelled beat.](frequency-comb/comb-window/readout.png)

[Chart](frequency-comb/comb-window/readout.png) · [Data](frequency-comb/comb-window/comparison.csv) · [Reproduction archive](frequency-comb/comb-window/comb-window.zip)

Extract the archive and follow `comb-window/README.md` to regenerate the chart and data.

These files use the library’s [Apache 2.0 licence](LICENSE).
