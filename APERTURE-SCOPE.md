# What a common aperture can and cannot erase

For each alternative, let Fₐ(n) be the complex, transverse far field in the
same homogeneous exterior, on the same output sphere at a fixed frequency.
Use fixed Cartesian components so both transverse polarizations are represented.
A common angular mask acting as multiplication retains directions in an open patch
on which the appropriate weights are nonzero. If the transmitted fields are
proportional with the **same constant** c for all components, cancel that mask in
the patch and apply analytic continuation to each Cartesian component.
The conclusion is F₁ = cF₂ in **all exterior directions**, not that the current
distributions, near fields inside materials, or devices are identical. The fields
being compared are those incident on the *final common angular mask*, with any
upstream optics already included. This argument does not say that replacing that
mask with an arbitrary scattering or mode-conversion device must preserve overlap.

## Material systems

A sufficient representation is a finite sum of compact-source Fourier integrals
with analytic angular prefactors. For example, the bounded anisotropic scatterer
in [the Maxwell transmission calculation, Eq. (24)](https://www.math.uni-bremen.de/zetem/cms/media.php/276/AnisoMaxwell.pdf#page=10)
has a far field proportional to n × the Fourier transform of a contrast term
supported inside a ball. A bounded contrast times a square-integrable curl on
that finite-volume ball is integrable. The angular cross product preserves
analyticity component by component. Analogous transverse projections have
polynomial angular coefficients. No continuation through a material interface
is required for this exterior conclusion. The Lean Fourier-mix lemma checks
the analytic step **given** that representation and analytic coefficients; it
does not formalise Maxwell trace conditions, derive the representation for any
particular geometry, or establish it for infinite substrates or waveguides.

## Connecting to normalised overlap

[Detector.lean](PhyslibQuantumOptics/Scattering/Detector.lean) compares two
square-integrable outputs at one frequency. A scalar mask is multiplication
by the same complex weight in every component. More generally, the common
linear analyser may mix components. It must be injective on the subspace
occupied by both fields almost everywhere on a nonempty open patch. For
transverse light this subspace can be the plane `k⊥`.

For two outputs with positive power, unit overlap modulus gives a single
complex ratio almost everywhere by equality in Cauchy–Schwarz. Cancelling
the analyser on the patch recovers that ratio for the incident fields.
Continuity then gives pointwise equality because every nonempty open part
of the patch has positive measure. For a detector integrating directly on
the unit sphere, `eqOn_of_proportional_sphere_detector` lifts that equality
to the open cone of rays before continuing the analytic extensions. Here
the open-set condition applies to the **sphere measure on the sphere**.
The ambient version, `eqOn_of_proportional_detector`, instead requires a
measure positive on every nonempty open set of the ambient space.

A rank-one polariser on a two-dimensional occupied plane, mode-selective
collection and diffracting apertures that couple different directions are
outside this argument. A sequence of masks may have increasing overlap and
falling throughput. The theorem gives no uniform gap below one. Different
interior sources can have proportional or even zero radiated far fields.

## What is proved, and what is still a hypothesis

Ruling out proportional far fields behind an aperture takes two independent
steps, and both are proved here from stated hypotheses. First, proportionality
on the retained directions lifts to the **full exterior far field**
(`Scattering/Aperture.lean`, from analyticity of the exterior patterns). Second,
two sources with disjoint bounded supports and connected exterior cannot have
nonzero proportional far fields
(`RadiationModel.eqOn_zero_of_proportional_disjoint`, from the hypotheses of
`RadiationModel`). The two steps are combined in
`RadiationModel.norm_overlap_sphere_detector_lt_one_of_disjoint` and
`RadiationModel.norm_overlap_detector_lt_one_of_disjoint`. Both require
a faithful linear representation of the far fields by the exterior patterns.
The two-channel [example](PhyslibQuantumOptics/Scattering/DetectorExample.lean)
satisfies all the abstract radiation axioms, with nonzero outputs through a
common mask in the ambient version. Its locally constant fields serve as a
consistency check. They do not model Maxwell propagation.

For multiple frequencies or unresolved variables, the same ratio must apply
across the accepted slices. The single-frequency results give no broadband
claim. In a slice-by-slice argument, signal must have positive weight on the
same slices where the open-patch and polarisation hypotheses hold.

`RadiationModel.rellich_ucp` assumes unique continuation through the medium.
For material interfaces a promising route is zero extension, rather than
asserting every interface is non-characteristic. At a regular patch
with no free sheet sources, if both fields vanish on one side, the transmission
conditions force the tangential traces of E and H to vanish on the other.
Extend E and H from the latter side by zero across the patch, using that
side's *constant* material coefficients on the whole local ball. The weak
curl interface terms then vanish, so the extension solves the homogeneous
Maxwell system throughout the ball. In an ordinary homogeneous isotropic
medium with nonzero scalar ε, μ and nonzero frequency, the divergence
constraints and curl–curl identity reduce the components to Helmholtz; analytic
continuation then forces them to vanish. This argument needs a weak regularity
and trace theorem and appropriate regular interfaces. For anisotropic media,
the corresponding constant-coefficient unique-continuation assertion needs
its own proof for the constitutive class. None of this is formalised yet.
