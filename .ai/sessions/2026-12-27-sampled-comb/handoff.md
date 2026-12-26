# Sampled comb readout · 27 December 2026

## Where to resume

Branch `formalise/sampled-comb` carries [PR #16](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/16). Review [#12](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/12) for the signed detector spectrum and [#15](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/15) for finite observation and filtering before #16. The proof revision is [2655004](https://github.com/TonyXTYan/physlib_QuantumOptics/commit/2655004f4215e9b7df86488a422d2d8c03da9efc).

[Sampling.lean](../../../PhyslibQuantumOptics/FrequencyComb/Sampling.lean) proves the Dirichlet response, alias sum and bounded additive error estimate. [SampledCEO.lean](../../../PhyslibQuantumOptics/FrequencyComb/SampledCEO.lean) applies them to the filtered carrier-envelope offset. With exact timing from zero, the 20 MHz quadrature example vanishes at 40 MS/s and recovers the coefficient `2i` at 80 MS/s for every positive even sample count.

## What passed

For the same example, additive errors of magnitude at most 0.1 per sample give readout magnitudes in [0, 0.1] and [1.9, 2.1] respectively. The full build passed with 7,332 jobs. Regenerating the reference produced 35 pages and 621 declarations.

`checked 803 declarations; standard axioms only: true`

The [pinned assets](https://github.com/TonyXTYan/physlib_QuantumOptics/tree/48753004a2578c6275fe13077400fe734eccd297/frequency-comb/sampled-comb) include the chart, 6,401 sampling rates and a reproduction archive. The archived script regenerated the chart and CSV byte for byte.

## Next proof

[Issue #17](https://github.com/TonyXTYan/physlib_QuantumOptics/issues/17) proposes bounded clock jitter. First bound the change of one tone under a time shift. Sample the current at `mΔ + δₘ` while keeping the reference at `mΔ`. For `|δₘ| ≤ J`, target `ε + 2πJ ∑ν |ν| |cν|` using coherently summed, filtered signed coefficients. Recover `sampledRF_noise_le` at zero jitter.

With 1 ns jitter and additive error at most 0.1, aim for magnitudes below 0.61 at 40 MS/s and above 1.39 at 80 MS/s for every positive even count. Keep the starting phase fixed. Exact cancellation may fail under jitter.
