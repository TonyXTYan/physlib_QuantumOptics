# Quantum optics figures and data

`assets-only` stores figures, data and downloadable files for [physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics). It has its own root commit and no build workflows. Keep its history separate from the library. Add new commits, never merge or rewrite this branch, and link to a specific commit so that earlier results remain reproducible.

## Finite observation of the carrier-envelope offset

The two-tooth example shows how the readout at 20 MHz depends on observation time and detector bandwidth. Passing DC can give a nonzero reading at 25 ns even when the 20 MHz coefficient vanishes. See [pull request #15](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/15) for the proofs and assumptions.

![The true 20 MHz beat recovers every 25 ns. Passing DC can mimic a cancelled beat.](frequency-comb/comb-window/readout.png)

[Chart](frequency-comb/comb-window/readout.png) · [Data](frequency-comb/comb-window/comparison.csv) · [Reproduction archive](frequency-comb/comb-window/comb-window.zip)

Extract the archive and follow `comb-window/README.md` to regenerate the chart and data.

## Sampling a 20 MHz beat

A 20 MHz beat in quadrature with the reference can disappear at 40 million samples per second. At twice the rate, every positive even sample count recovers the beat exactly in the absence of noise. The [proofs](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/2655004f4215e9b7df86488a422d2d8c03da9efc/PhyslibQuantumOptics/FrequencyComb/SampledCEO.lean) also bound the readout with errors up to 0.1 per sample.

![Samples at 40 MS/s hit every zero of the 20 MHz beat. At 80 MS/s they also capture the peaks.](frequency-comb/sampled-comb/sampling.png)

[Chart](frequency-comb/sampled-comb/sampling.png) · [Data](frequency-comb/sampled-comb/comparison.csv) · [Reproduction archive](frequency-comb/sampled-comb/sampled-comb.zip)

Extract the archive and follow `sampled-comb/README.md` to regenerate the chart and data.

## Clock jitter in a quadrature readout

With 1 ns of timing error and additive errors up to 0.1 per sample, the 20 MHz example still has magnitude below 0.61 at 40 MS/s and above 1.88 at 80 MS/s. Any positive even sample count works. [The jitter estimate](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/e9a929e3cdf179f896380139fc946d5cc6cd6e3b/PhyslibQuantumOptics/FrequencyComb/TimingJitter.lean#L110) uses the nominal clock for mixing and the actual sampling times for the current.

[The sharp threshold criterion](https://github.com/TonyXTYan/physlib_QuantumOptics/blob/e9a929e3cdf179f896380139fc946d5cc6cd6e3b/PhyslibQuantumOptics/FrequencyComb/QuadratureTiming.lean#L203) characterises all strict separating thresholds. With the same additive error budget, numerical evaluation places the limit for threshold one near 1.806 ns. The last gap between the two magnitude ranges closes near 3.334 ns.

![A common delay rotates the complex readout when the mixer uses nominal times. The sharp threshold interval shrinks as the timing budget grows.](frequency-comb/clock-jitter/clock-jitter.png)

[Chart](frequency-comb/clock-jitter/clock-jitter.png) · [Data](frequency-comb/clock-jitter/comparison.csv) · [Reproduction archive](frequency-comb/clock-jitter/clock-jitter.zip)

Extract the archive and follow `clock-jitter/README.md` to check the error records, repeat the 401-point sweep and regenerate the files.

These files use the library’s [Apache 2.0 licence](LICENSE).
