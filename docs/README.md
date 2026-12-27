# PhyslibQuantumOptics: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
512 theorems and 136 definitions (with structures and instances) in
38 files.

**How to find something**

- By name or keyword: search `docs/declarations.tsv`, one line per declaration with the columns `name`,
  `kind`, `page`, `source` and `summary`. For example `grep -i boost docs/declarations.tsv`.
- By topic: use the list of files below. Each page follows its Lean file from top to bottom.
- By formula: search all pages, for example `grep -rn "Real.sqrt" docs/`.

**How to read an entry**

- The statement in the first code block is printed by Lean from the compiled library, with every variable
  and every hypothesis, also those that the source file declares once with `variable`. It is what is proved.
- `⋯` in a statement stands for a proof that Lean leaves out when it prints, never for a missing hypothesis.
- *Hypotheses* repeats the arguments that are propositions. A structure among the other arguments can carry
  more assumptions: they are the fields shown in its own entry.
- The text above the statement is the docstring from the source, a summary for readers. Where the two
  seem to differ, the statement counts.
- Definitions, structures and instances also show the text that defines them.
- A hypothesis is assumed, not proved. What the library as a whole assumes is in the
  [README](../README.md).

`lake env lean scripts/CheckAxioms.lean` checks that no declaration uses `sorry` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

These files are generated: do not edit them. After a change to a statement or a docstring run
`lake build` and then `lake env lean --run scripts/AgentDocs.lean`, and commit the result. CI fails if
they are out of date.

**Files**

`Analysis/`

- [Paley–Wiener analyticity in several variables](PhyslibQuantumOptics/Analysis/FourierAnalytic.md): `PhyslibQuantumOptics.Analysis.FourierAnalytic`, 31 theorems, 8 definitions
- [Free-space Helmholtz equation: analyticity and unique continuation](PhyslibQuantumOptics/Analysis/Helmholtz.md): `PhyslibQuantumOptics.Analysis.Helmholtz`, 8 theorems, 4 definitions
- [One-dimensional Paley–Wiener: analyticity of Fourier transforms of compact profiles](PhyslibQuantumOptics/Analysis/PaleyWiener.md): `PhyslibQuantumOptics.Analysis.PaleyWiener`, 4 theorems, 1 definition
- [Identity theorem on a punctured space](PhyslibQuantumOptics/Analysis/PuncturedIdentity.md): `PhyslibQuantumOptics.Analysis.PuncturedIdentity`, 5 theorems, 0 definitions

`FrequencyComb/`

- [Absolute optical frequency from a comb](PhyslibQuantumOptics/FrequencyComb/AbsoluteFrequency.md): `PhyslibQuantumOptics.FrequencyComb.AbsoluteFrequency`, 4 theorems, 0 definitions
- [Beat notes and the f-2f measurement of the carrier-envelope offset](PhyslibQuantumOptics/FrequencyComb/BeatNote.md): `PhyslibQuantumOptics.FrequencyComb.BeatNote`, 11 theorems, 1 definition
- [Origin of the carrier-envelope offset: group and phase velocity in the cavity](PhyslibQuantumOptics/FrequencyComb/CarrierEnvelope.md): `PhyslibQuantumOptics.FrequencyComb.CarrierEnvelope`, 4 theorems, 3 definitions
- [Optical frequency combs, the carrier-envelope phase and second-harmonic generation](PhyslibQuantumOptics/FrequencyComb/Comb.md): `PhyslibQuantumOptics.FrequencyComb.Comb`, 39 theorems, 6 definitions
- [When the finite f–2f beat survives](PhyslibQuantumOptics/FrequencyComb/Detection.md): `PhyslibQuantumOptics.FrequencyComb.Detection`, 9 theorems, 4 definitions
- [Finite pulse trains: line shape (Dirichlet kernel)](PhyslibQuantumOptics/FrequencyComb/FiniteTrain.md): `PhyslibQuantumOptics.FrequencyComb.FiniteTrain`, 17 theorems, 4 definitions
- [Reading a carrier-envelope offset with bounded clock jitter](PhyslibQuantumOptics/FrequencyComb/JitteredCEO.md): `PhyslibQuantumOptics.FrequencyComb.JitteredCEO`, 8 theorems, 0 definitions
- [Comb lines from a pulse train (Fourier series)](PhyslibQuantumOptics/FrequencyComb/Lines.md): `PhyslibQuantumOptics.FrequencyComb.Lines`, 8 theorems, 3 definitions
- [Recovering a comb beat with a limited detector bandwidth](PhyslibQuantumOptics/FrequencyComb/Passband.md): `PhyslibQuantumOptics.FrequencyComb.Passband`, 9 theorems, 1 definition
- [Line amplitudes of a pulse train (Poisson summation)](PhyslibQuantumOptics/FrequencyComb/Poisson.md): `PhyslibQuantumOptics.FrequencyComb.Poisson`, 21 theorems, 4 definitions
- [Sharp timing margins for a beat in quadrature](PhyslibQuantumOptics/FrequencyComb/QuadratureTiming.md): `PhyslibQuantumOptics.FrequencyComb.QuadratureTiming`, 7 theorems, 0 definitions
- [A sampled f–2f detector and the loss of a quadrature at the Nyquist rate](PhyslibQuantumOptics/FrequencyComb/SampledCEO.md): `PhyslibQuantumOptics.FrequencyComb.SampledCEO`, 10 theorems, 1 definition
- [Uniform sampling of signed RF lines](PhyslibQuantumOptics/FrequencyComb/Sampling.md): `PhyslibQuantumOptics.FrequencyComb.Sampling`, 7 theorems, 3 definitions
- [Sampling-clock jitter with a reference on the nominal grid](PhyslibQuantumOptics/FrequencyComb/TimingJitter.md): `PhyslibQuantumOptics.FrequencyComb.TimingJitter`, 11 theorems, 1 definition
- [A finite observation of the f–2f detector](PhyslibQuantumOptics/FrequencyComb/Window.md): `PhyslibQuantumOptics.FrequencyComb.Window`, 11 theorems, 6 definitions

`LinearOptics/`

- [Lossless two-port beam splitter](PhyslibQuantumOptics/LinearOptics/BeamSplitter.md): `PhyslibQuantumOptics.LinearOptics.BeamSplitter`, 13 theorems, 5 definitions
- [Detector efficiency and spectral filtering](PhyslibQuantumOptics/LinearOptics/DetectorEfficiency.md): `PhyslibQuantumOptics.LinearOptics.DetectorEfficiency`, 16 theorems, 1 definition
- [Dispersive beam splitters and Hong–Ou–Mandel](PhyslibQuantumOptics/LinearOptics/DispersiveBeamSplitter.md): `PhyslibQuantumOptics.LinearOptics.DispersiveBeamSplitter`, 10 theorems, 2 definitions
- [Hong–Ou–Mandel through a general linear two-port](PhyslibQuantumOptics/LinearOptics/GeneralTwoPort.md): `PhyslibQuantumOptics.LinearOptics.GeneralTwoPort`, 11 theorems, 3 definitions
- [Hong–Ou–Mandel interference](PhyslibQuantumOptics/LinearOptics/HongOuMandel.md): `PhyslibQuantumOptics.LinearOptics.HongOuMandel`, 18 theorems, 8 definitions
- [Zou–Wang–Mandel induced coherence: visibility = |𝒪|](PhyslibQuantumOptics/LinearOptics/InducedCoherence.md): `PhyslibQuantumOptics.LinearOptics.InducedCoherence`, 14 theorems, 6 definitions
- [Lossy beam splitters and Hong–Ou–Mandel](PhyslibQuantumOptics/LinearOptics/LossyBeamSplitter.md): `PhyslibQuantumOptics.LinearOptics.LossyBeamSplitter`, 13 theorems, 9 definitions
- [Mixed-state inputs to Hong–Ou–Mandel and Zou–Wang–Mandel](PhyslibQuantumOptics/LinearOptics/MixedInputs.md): `PhyslibQuantumOptics.LinearOptics.MixedInputs`, 15 theorems, 3 definitions

`ModeOverlap/`

- [Mode overlap and the Cauchy–Schwarz equality case](PhyslibQuantumOptics/ModeOverlap/Overlap.md): `PhyslibQuantumOptics.ModeOverlap.Overlap`, 11 theorems, 2 definitions

`QuantumInfo/`

- [Schmidt decomposition (matrix form)](PhyslibQuantumOptics/QuantumInfo/Schmidt.md): `PhyslibQuantumOptics.QuantumInfo.Schmidt`, 17 theorems, 4 definitions
- [Effective Schmidt number of a pure bipartite state](PhyslibQuantumOptics/QuantumInfo/SchmidtNumber.md): `PhyslibQuantumOptics.QuantumInfo.SchmidtNumber`, 17 theorems, 2 definitions

`Scattering/`

- [Exact aperture proportionality for analytic exterior fields](PhyslibQuantumOptics/Scattering/Aperture.md): `PhyslibQuantumOptics.Scattering.Aperture`, 10 theorems, 1 definition
- [Overlap after a common aperture at one frequency](PhyslibQuantumOptics/Scattering/Detector.md): `PhyslibQuantumOptics.Scattering.Detector`, 4 theorems, 1 definition
- [Two nonzero outputs in an abstract radiation model](PhyslibQuantumOptics/Scattering/DetectorExample.md): `PhyslibQuantumOptics.Scattering.DetectorExample`, 2 theorems, 4 definitions
- [Abstract fixed-frequency radiation problem](PhyslibQuantumOptics/Scattering/RadiationModel.md): `PhyslibQuantumOptics.Scattering.RadiationModel`, 5 theorems, 2 definitions

`Sources/`

- [Many independently squeezed pairs of modes](PhyslibQuantumOptics/Sources/MultimodeSqueezing.md): `PhyslibQuantumOptics.Sources.MultimodeSqueezing`, 13 theorems, 3 definitions
- [Bell correlations of a multi-pair source](PhyslibQuantumOptics/Sources/PairBell.md): `PhyslibQuantumOptics.Sources.PairBell`, 40 theorems, 14 definitions
- [Multi-pair emission: pair statistics of spontaneous parametric sources](PhyslibQuantumOptics/Sources/PairStatistics.md): `PhyslibQuantumOptics.Sources.PairStatistics`, 17 theorems, 2 definitions
- [The two-mode squeezed vacuum, from the squeezing Hamiltonian](PhyslibQuantumOptics/Sources/SqueezedVacuum.md): `PhyslibQuantumOptics.Sources.SqueezedVacuum`, 42 theorems, 14 definitions
