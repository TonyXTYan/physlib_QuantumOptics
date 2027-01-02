# PhyslibQuantumOptics: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
1171 theorems and 445 definitions (with structures and instances) in
127 files.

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
- [Analyticity of source-free Maxwell phasors](PhyslibQuantumOptics/Analysis/Phasor.md): `PhyslibQuantumOptics.Analysis.Phasor`, 7 theorems, 1 definition
- [A nonzero source-free Maxwell phasor](PhyslibQuantumOptics/Analysis/PhasorPlaneWave.md): `PhyslibQuantumOptics.Analysis.PhasorPlaneWave`, 2 theorems, 1 definition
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

- [Sharp calibration tolerances for optimal Bell analysers](PhyslibQuantumOptics/Sources/AnalyserTolerance.md): `PhyslibQuantumOptics.Sources.AnalyserTolerance`, 7 theorems, 0 definitions
- [The full Bell table from a pair of two-mode photons](PhyslibQuantumOptics/Sources/BellPhotons.md): `PhyslibQuantumOptics.Sources.BellPhotons`, 3 theorems, 4 definitions
- [Two unequal threshold counters with background](PhyslibQuantumOptics/Sources/BellReadout.md): `PhyslibQuantumOptics.Sources.BellReadout`, 13 theorems, 8 definitions
- [Bell trials with local time tags](PhyslibQuantumOptics/Sources/BellTiming.md): `PhyslibQuantumOptics.Sources.BellTiming`, 14 theorems, 18 definitions
- [Deterministic analysis of time and frequency bins](PhyslibQuantumOptics/Sources/BinBell.md): `PhyslibQuantumOptics.Sources.BinBell`, 10 theorems, 4 definitions
- [The sharp scalar inequality for Gaussian parity correlations](PhyslibQuantumOptics/Sources/CVBound.md): `PhyslibQuantumOptics.Sources.CVBound`, 2 theorems, 1 definition
- [A family of displaced parity settings approaching the CHSH supremum](PhyslibQuantumOptics/Sources/CVLimit.md): `PhyslibQuantumOptics.Sources.CVLimit`, 3 theorems, 3 definitions
- [From the pair creation Hamiltonian to the position wavefunction](PhyslibQuantumOptics/Sources/CVMehler.md): `PhyslibQuantumOptics.Sources.CVMehler`, 2 theorems, 0 definitions
- [Supremum of the real-displacement parity experiment](PhyslibQuantumOptics/Sources/CVOptimum.md): `PhyslibQuantumOptics.Sources.CVOptimum`, 4 theorems, 2 definitions
- [Continuous variables of a squeezed pair](PhyslibQuantumOptics/Sources/CVSource.md): `PhyslibQuantumOptics.Sources.CVSource`, 6 theorems, 6 definitions
- [A Clauser–Horne test that keeps every trial](PhyslibQuantumOptics/Sources/ClauserHorne.md): `PhyslibQuantumOptics.Sources.ClauserHorne`, 9 theorems, 5 definitions
- [Evolution resolved by the number of registered photons](PhyslibQuantumOptics/Sources/CountBranches.md): `PhyslibQuantumOptics.Sources.CountBranches`, 7 theorems, 1 definition
- [First finite-time correction to the Mandel parameter](PhyslibQuantumOptics/Sources/CountCorrection.md): `PhyslibQuantumOptics.Sources.CountCorrection`, 3 theorems, 1 definition
- [An ideal count distribution for a driven two-level atom](PhyslibQuantumOptics/Sources/CountLaw.md): `PhyslibQuantumOptics.Sources.CountLaw`, 7 theorems, 2 definitions
- [A marked photon and the mean count](PhyslibQuantumOptics/Sources/CountMoments.md): `PhyslibQuantumOptics.Sources.CountMoments`, 5 theorems, 1 definition
- [Parity from independent threshold gates](PhyslibQuantumOptics/Sources/CountParity.md): `PhyslibQuantumOptics.Sources.CountParity`, 12 theorems, 4 definitions
- [Any finite sequence of photon-count windows](PhyslibQuantumOptics/Sources/CountRecords.md): `PhyslibQuantumOptics.Sources.CountRecords`, 8 theorems, 2 definitions
- [The distribution seen by an inefficient photon counter](PhyslibQuantumOptics/Sources/CountResponse.md): `PhyslibQuantumOptics.Sources.CountResponse`, 8 theorems, 5 definitions
- [An exponential bound on omitted photon counts](PhyslibQuantumOptics/Sources/CountTail.md): `PhyslibQuantumOptics.Sources.CountTail`, 2 theorems, 0 definitions
- [Antibunching and fluctuations in a counting window](PhyslibQuantumOptics/Sources/CountWindows.md): `PhyslibQuantumOptics.Sources.CountWindows`, 8 theorems, 3 definitions
- [A non-paralysable photon counter across two gates](PhyslibQuantumOptics/Sources/DeadTime.md): `PhyslibQuantumOptics.Sources.DeadTime`, 21 theorems, 9 definitions
- [A counter with finite efficiency and independent background](PhyslibQuantumOptics/Sources/DetectedDynamics.md): `PhyslibQuantumOptics.Sources.DetectedDynamics`, 11 theorems, 6 definitions
- [Covariance after photon loss and background counts](PhyslibQuantumOptics/Sources/DetectorCovariance.md): `PhyslibQuantumOptics.Sources.DetectorCovariance`, 3 theorems, 2 definitions
- [A uniform bound on long gaps in a photon record](PhyslibQuantumOptics/Sources/DetectorEffect.md): `PhyslibQuantumOptics.Sources.DetectorEffect`, 6 theorems, 4 definitions
- [Counting photons from a driven atom](PhyslibQuantumOptics/Sources/DrivenFluorescence.md): `PhyslibQuantumOptics.Sources.DrivenFluorescence`, 15 theorems, 4 definitions
- [The Eberhard efficiency boundary with two unequal detectors](PhyslibQuantumOptics/Sources/Eberhard.md): `PhyslibQuantumOptics.Sources.Eberhard`, 21 theorems, 6 definitions
- [Photon antibunching from a single two-level atom](PhyslibQuantumOptics/Sources/Fluorescence.md): `PhyslibQuantumOptics.Sources.Fluorescence`, 7 theorems, 6 definitions
- [The fluorescence dip with loss, background and finite timing resolution](PhyslibQuantumOptics/Sources/FluorescenceReadout.md): `PhyslibQuantumOptics.Sources.FluorescenceReadout`, 9 theorems, 5 definitions
- [Franson interference with a passive splitter at each entrance](PhyslibQuantumOptics/Sources/Franson.md): `PhyslibQuantumOptics.Sources.Franson`, 10 theorems, 5 definitions
- [A local simulation of the three Franson peaks](PhyslibQuantumOptics/Sources/FransonSelection.md): `PhyslibQuantumOptics.Sources.FransonSelection`, 3 theorems, 7 definitions
- [Gaussian overlaps of a two-mode squeezed vacuum](PhyslibQuantumOptics/Sources/GaussianPair.md): `PhyslibQuantumOptics.Sources.GaussianPair`, 10 theorems, 0 definitions
- [Locality of all binary homodyne binnings on a squeezed pair](PhyslibQuantumOptics/Sources/HomodyneBell.md): `PhyslibQuantumOptics.Sources.HomodyneBell`, 9 theorems, 6 definitions
- [Independent quadrature controls and unequal efficiencies](PhyslibQuantumOptics/Sources/HomodyneControl.md): `PhyslibQuantumOptics.Sources.HomodyneControl`, 7 theorems, 2 definitions
- [A squeezed source with exactly solvable sign binning](PhyslibQuantumOptics/Sources/HomodyneExample.md): `PhyslibQuantumOptics.Sources.HomodyneExample`, 5 theorems, 4 definitions
- [Joint quadrature law in two-mode squeezing](PhyslibQuantumOptics/Sources/HomodynePair.md): `PhyslibQuantumOptics.Sources.HomodynePair`, 4 theorems, 10 definitions
- [Exact sign probabilities for a correlated pair](PhyslibQuantumOptics/Sources/HomodyneRanks.md): `PhyslibQuantumOptics.Sources.HomodyneRanks`, 6 theorems, 1 definition
- [Homodyne characteristic function from the squeezed wavefunction](PhyslibQuantumOptics/Sources/HomodyneWeyl.md): `PhyslibQuantumOptics.Sources.HomodyneWeyl`, 3 theorems, 2 definitions
- [A pair of ideal fluorescence records](PhyslibQuantumOptics/Sources/IdealWindows.md): `PhyslibQuantumOptics.Sources.IdealWindows`, 9 theorems, 4 definitions
- [Fluorescence on the atom and counting on the photon](PhyslibQuantumOptics/Sources/InterfaceAnalyser.md): `PhyslibQuantumOptics.Sources.InterfaceAnalyser`, 15 theorems, 4 definitions
- [Arbitrary spin axes and photon polarisations](PhyslibQuantumOptics/Sources/InterfaceAxes.md): `PhyslibQuantumOptics.Sources.InterfaceAxes`, 9 theorems, 3 definitions
- [A calibrated atom–photon CHSH design](PhyslibQuantumOptics/Sources/InterfaceBell.md): `PhyslibQuantumOptics.Sources.InterfaceBell`, 10 theorems, 8 definitions
- [An atom entangled with a single emitted photon](PhyslibQuantumOptics/Sources/InterfaceState.md): `PhyslibQuantumOptics.Sources.InterfaceState`, 5 theorems, 5 definitions
- [Covariance from two marked photons](PhyslibQuantumOptics/Sources/JointCovariance.md): `PhyslibQuantumOptics.Sources.JointCovariance`, 4 theorems, 1 definition
- [Joint counts with an unobserved gap](PhyslibQuantumOptics/Sources/JointWindows.md): `PhyslibQuantumOptics.Sources.JointWindows`, 11 theorems, 5 definitions
- [Jones analysers for two orthogonal photon modes](PhyslibQuantumOptics/Sources/JonesPlate.md): `PhyslibQuantumOptics.Sources.JonesPlate`, 7 theorems, 8 definitions
- [Matched count rates with different probabilities of silence](PhyslibQuantumOptics/Sources/MatchedRecords.md): `PhyslibQuantumOptics.Sources.MatchedRecords`, 5 theorems, 1 definition
- [How a gap erases the memory of fluorescence counts](PhyslibQuantumOptics/Sources/MemoryBounds.md): `PhyslibQuantumOptics.Sources.MemoryBounds`, 3 theorems, 0 definitions
- [Many independently squeezed pairs of modes](PhyslibQuantumOptics/Sources/MultimodeSqueezing.md): `PhyslibQuantumOptics.Sources.MultimodeSqueezing`, 13 theorems, 3 definitions
- [First photon and renewal of the fluorescence rate](PhyslibQuantumOptics/Sources/NoJump.md): `PhyslibQuantumOptics.Sources.NoJump`, 13 theorems, 5 definitions
- [Monitoring a Bell test with unequal optical detectors](PhyslibQuantumOptics/Sources/OpticalEvidence.md): `PhyslibQuantumOptics.Sources.OpticalEvidence`, 9 theorems, 0 definitions
- [Optical click laws as binary Bell tables](PhyslibQuantumOptics/Sources/OpticalTable.md): `PhyslibQuantumOptics.Sources.OpticalTable`, 10 theorems, 2 definitions
- [Bell correlations of a multi-pair source](PhyslibQuantumOptics/Sources/PairBell.md): `PhyslibQuantumOptics.Sources.PairBell`, 40 theorems, 14 definitions
- [Multi-pair emission: pair statistics of spontaneous parametric sources](PhyslibQuantumOptics/Sources/PairStatistics.md): `PhyslibQuantumOptics.Sources.PairStatistics`, 17 theorems, 2 definitions
- [CHSH for displaced parity on two squeezed modes](PhyslibQuantumOptics/Sources/ParityBell.md): `PhyslibQuantumOptics.Sources.ParityBell`, 12 theorems, 1 definition
- [A finite displaced-parity experiment](PhyslibQuantumOptics/Sources/ParityExample.md): `PhyslibQuantumOptics.Sources.ParityExample`, 7 theorems, 5 definitions
- [A win margin with unequal parity record retention](PhyslibQuantumOptics/Sources/ParityMargin.md): `PhyslibQuantumOptics.Sources.ParityMargin`, 3 theorems, 0 definitions
- [Reflection measures the parity of the displaced number](PhyslibQuantumOptics/Sources/ParityNumber.md): `PhyslibQuantumOptics.Sources.ParityNumber`, 4 theorems, 2 definitions
- [Displaced-parity tables at arbitrary phase-space centres](PhyslibQuantumOptics/Sources/ParityPhase.md): `PhyslibQuantumOptics.Sources.ParityPhase`, 12 theorems, 1 definition
- [Joint displaced-parity projections on the position wavefunction](PhyslibQuantumOptics/Sources/ParityProjector.md): `PhyslibQuantumOptics.Sources.ParityProjector`, 5 theorems, 3 definitions
- [Independent dropout of parity records](PhyslibQuantumOptics/Sources/ParityReadout.md): `PhyslibQuantumOptics.Sources.ParityReadout`, 10 theorems, 2 definitions
- [How little squeezing suffices for ideal displaced parity?](PhyslibQuantumOptics/Sources/ParitySqueeze.md): `PhyslibQuantumOptics.Sources.ParitySqueeze`, 5 theorems, 3 definitions
- [Path Bell pairs in two Mach–Zehnder interferometers](PhyslibQuantumOptics/Sources/PathBell.md): `PhyslibQuantumOptics.Sources.PathBell`, 9 theorems, 2 definitions
- [Born probabilities for displaced parity in phase space](PhyslibQuantumOptics/Sources/PhaseBorn.md): `PhyslibQuantumOptics.Sources.PhaseBorn`, 6 theorems, 4 definitions
- [The Gaussian bound for arbitrary phase-space centres](PhyslibQuantumOptics/Sources/PhaseGeometry.md): `PhyslibQuantumOptics.Sources.PhaseGeometry`, 1 theorem, 0 definitions
- [Parity kernels for arbitrary phase-space displacements](PhyslibQuantumOptics/Sources/PhaseKernel.md): `PhyslibQuantumOptics.Sources.PhaseKernel`, 1 theorem, 2 definitions
- [Optimal CHSH score for displaced parity](PhyslibQuantumOptics/Sources/PhaseOptimum.md): `PhyslibQuantumOptics.Sources.PhaseOptimum`, 5 theorems, 1 definition
- [Reflections about arbitrary phase-space centres](PhyslibQuantumOptics/Sources/PhaseOverlap.md): `PhyslibQuantumOptics.Sources.PhaseOverlap`, 6 theorems, 2 definitions
- [From four misaligned analysers to monitored Bell evidence](PhyslibQuantumOptics/Sources/PhotonBudget.md): `PhyslibQuantumOptics.Sources.PhotonBudget`, 10 theorems, 2 definitions
- [Visibility, finite extinction and threshold counters](PhyslibQuantumOptics/Sources/PhotonNoise.md): `PhyslibQuantumOptics.Sources.PhotonNoise`, 13 theorems, 8 definitions
- [Counting any number of photons from one emitter](PhyslibQuantumOptics/Sources/PhotonSequence.md): `PhyslibQuantumOptics.Sources.PhotonSequence`, 5 theorems, 2 definitions
- [Exact local threshold with visibility, finite extinction and loss](PhyslibQuantumOptics/Sources/PhotonThreshold.md): `PhyslibQuantumOptics.Sources.PhotonThreshold`, 3 theorems, 0 definitions
- [Polarisation Bell pairs and the four joint output probabilities](PhyslibQuantumOptics/Sources/PolarisationBell.md): `PhyslibQuantumOptics.Sources.PolarisationBell`, 14 theorems, 14 definitions
- [Distinguishing shelving by two empty windows](PhyslibQuantumOptics/Sources/QuietWindows.md): `PhyslibQuantumOptics.Sources.QuietWindows`, 6 theorems, 2 definitions
- [Access criterion with finite bosonic phase references](PhyslibQuantumOptics/Sources/ReferenceAccess.md): `PhyslibQuantumOptics.Sources.ReferenceAccess`, 8 theorems, 2 definitions
- [CHSH with a finite shared phase reference](PhyslibQuantumOptics/Sources/ReferenceAxes.md): `PhyslibQuantumOptics.Sources.ReferenceAxes`, 15 theorems, 1 definition
- [Born probabilities with two finite phase references](PhyslibQuantumOptics/Sources/ReferenceBell.md): `PhyslibQuantumOptics.Sources.ReferenceBell`, 7 theorems, 5 definitions
- [Independent phase slips in the references](PhyslibQuantumOptics/Sources/ReferenceNoise.md): `PhyslibQuantumOptics.Sources.ReferenceNoise`, 5 theorems, 4 definitions
- [Local compensation of a relative reference phase](PhyslibQuantumOptics/Sources/ReferenceOffset.md): `PhyslibQuantumOptics.Sources.ReferenceOffset`, 2 theorems, 1 definition
- [Relative phase as a resource for a single shared particle](PhyslibQuantumOptics/Sources/ReferenceResource.md): `PhyslibQuantumOptics.Sources.ReferenceResource`, 4 theorems, 1 definition
- [A finite phase reference for a single delocalised particle](PhyslibQuantumOptics/Sources/ReferenceTest.md): `PhyslibQuantumOptics.Sources.ReferenceTest`, 5 theorems, 7 definitions
- [Sharing a phase without sharing an entangled reference](PhyslibQuantumOptics/Sources/ReferenceTwirl.md): `PhyslibQuantumOptics.Sources.ReferenceTwirl`, 10 theorems, 3 definitions
- [Remote CHSH with an optical herald and two atomic readouts](PhyslibQuantumOptics/Sources/RemoteBell.md): `PhyslibQuantumOptics.Sources.RemoteBell`, 15 theorems, 8 definitions
- [Conditioning on a central herald before the settings](PhyslibQuantumOptics/Sources/RemoteHerald.md): `PhyslibQuantumOptics.Sources.RemoteHerald`, 10 theorems, 9 definitions
- [Remote-spin signal and packet mismatch](PhyslibQuantumOptics/Sources/RemoteSignal.md): `PhyslibQuantumOptics.Sources.RemoteSignal`, 7 theorems, 1 definition
- [Two matter–photon links at a central splitter](PhyslibQuantumOptics/Sources/RemoteSplitter.md): `PhyslibQuantumOptics.Sources.RemoteSplitter`, 4 theorems, 4 definitions
- [Photon counts from successive waiting times](PhyslibQuantumOptics/Sources/Renewal.md): `PhyslibQuantumOptics.Sources.Renewal`, 7 theorems, 3 definitions
- [Factorial moments from a renewal equation](PhyslibQuantumOptics/Sources/RenewalMoments.md): `PhyslibQuantumOptics.Sources.RenewalMoments`, 2 theorems, 0 definitions
- [The return of a two-level atom to its steady population](PhyslibQuantumOptics/Sources/Resonance.md): `PhyslibQuantumOptics.Sources.Resonance`, 10 theorems, 5 definitions
- [Bounds on the rise and decay of the fluorescence correlation](PhyslibQuantumOptics/Sources/ResonanceBounds.md): `PhyslibQuantumOptics.Sources.ResonanceBounds`, 6 theorems, 0 definitions
- [The two-mode squeezed vacuum, from the squeezing Hamiltonian](PhyslibQuantumOptics/Sources/SqueezedVacuum.md): `PhyslibQuantumOptics.Sources.SqueezedVacuum`, 42 theorems, 14 definitions
- [Covariance from one-window variances](PhyslibQuantumOptics/Sources/WindowMemory.md): `PhyslibQuantumOptics.Sources.WindowMemory`, 3 theorems, 2 definitions
