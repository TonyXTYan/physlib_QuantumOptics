# Sampled comb readout · 27 December 2026

## Where to resume

`formalise/clock-jitter` extends #16 with the [#17](https://github.com/TonyXTYan/physlib_QuantumOptics/issues/17) timing estimates. Review [the proof commit](https://github.com/TonyXTYan/physlib_QuantumOptics/commit/e9a929e3cdf179f896380139fc946d5cc6cd6e3b) after its parents. The numerical companion has a separate history on `assets-only`.

## Uniform sampling

Branch `formalise/sampled-comb` carries [PR #16](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/16). Review [#12](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/12) for the signed detector spectrum and [#15](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/15) for finite observation and filtering before #16. The proof revision is [2655004](https://github.com/TonyXTYan/physlib_QuantumOptics/commit/2655004f4215e9b7df86488a422d2d8c03da9efc).

[Sampling.lean](../../../PhyslibQuantumOptics/FrequencyComb/Sampling.lean) proves the Dirichlet response, alias sum and bounded additive error estimate. [SampledCEO.lean](../../../PhyslibQuantumOptics/FrequencyComb/SampledCEO.lean) applies them to the filtered carrier-envelope offset. With exact timing from zero, the 20 MHz quadrature example vanishes at 40 MS/s and recovers the coefficient `2i` at 80 MS/s for every positive even sample count.

## Uniform sampling checks

For the same example, additive errors of magnitude at most 0.1 per sample give readout magnitudes in [0, 0.1] and [1.9, 2.1] respectively. The full build passed with 7,332 jobs. Regenerating the reference produced 35 pages and 621 declarations.

`checked 803 declarations; standard axioms only: true`

The [pinned assets](https://github.com/TonyXTYan/physlib_QuantumOptics/tree/48753004a2578c6275fe13077400fe734eccd297/frequency-comb/sampled-comb) include the chart, 6,401 sampling rates and a reproduction archive. The archived script regenerated the chart and CSV byte for byte.

## Sampling-clock jitter

[TimingJitter](../../../PhyslibQuantumOptics/FrequencyComb/TimingJitter.lean#L110)
reads the current at mΔ + δₘ and mixes at mΔ starting from phase zero.
The complex error is at most ε + 2πJ ∑ν |ν| |cν|. Frequencies are in
cycles per unit time. The filtered coefficients already include coherent
cancellation. The error sequences may be correlated.

[JitteredCEO](../../../PhyslibQuantumOptics/FrequencyComb/JitteredCEO.lean#L71)
reduces the two-line budget to ε + 4πJ f_ceo ‖z‖. In the quadrature example,
a 1 ns common delay makes the 40 MS/s result nonzero. Arbitrary jitter cannot
restore a beat that cancelled in the filtered current.

[QuadratureTiming](../../../PhyslibQuantumOptics/FrequencyComb/QuadratureTiming.lean#L203)
gives the exact interval of strict thresholds. With θ = 2π (20 MHz) J,
the 40 MS/s upper limit is 4 sin θ + ε and the 80 MS/s lower limit is
2 cos θ − ε. Both limits are attained for 0 ≤ J ≤ 12.5 ns and
0 ≤ ε ≤ 2 cos θ with a positive even sample count. At J = 1 ns and ε = 0.1,
every threshold from 0.61 through 1.88 works. The faster rate needs a
timing bound only on the odd ticks.

## Jitter checks

All 7,340 build jobs passed. The reference generator wrote 38 pages
covering 648 declarations. A separate import of the whole library checked
zero timing error, a cancelled input, threshold one with unequal clock
errors and attainment of the faster rate's lower limit.

`checked 831 declarations; standard axioms only: true`

The [figure, CSV and archive](https://github.com/TonyXTYan/physlib_QuantumOptics/tree/7d2a010437ac6c6e27f4f9ee50e5f4051c6c7422/frequency-comb/clock-jitter)
were reproduced byte for byte from a clean extraction. They compare nominal
mixing with mixing at the actual sample times. At ε = 0.1 the numerical
crossings of the proved limits occur near 1.806 ns for threshold one
and 3.334 ns for the last strict separator.

## Further work

A reference using the actual sample times shifts one tone by the difference
frequency ν − f. Prove the corresponding bound and compare its reflected
line with the nominal-clock model. A second extension could replace
the fixed offset with a bounded drift across one record. Keep the phase
origin and the time stamp used by the mixer explicit in both models.
