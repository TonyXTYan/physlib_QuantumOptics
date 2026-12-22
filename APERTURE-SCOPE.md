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

## Connecting to normalized visibility

For positive-throughput outputs, equality in Cauchy–Schwarz gives a single
complex constant and almost-everywhere proportionality. With a mask nonzero
almost everywhere on an open patch (or an analyser injective on the transverse
subspace `k⊥` almost everywhere on the patch), cancel almost everywhere, then
use continuity of analytic functions and `IsOpenPosMeasure` to upgrade to
pointwise proportionality (`eqOn_punctured_of_ae_eqOn_open`,
`exterior_components_proportional_of_common_mask_ae`,
`exterior_transverse_proportional_of_analyser_ae`). Connecting a concrete
physical detector Hilbert space to those `L²` slices remains outside this
module. For multiple frequencies or unresolved ancillary variables the
hypotheses and the common proportionality must be checked on the accepted
fibres; a one-frequency theorem is not automatically a broadband result.

A rank-one polarizer, mode-selective collection, or a diffracting aperture
not modeled by multiplication is not covered by that argument. Exact equality
is distinct from limiting high overlap at low throughput: this theorem gives
no quantitative gap below one and does not bound the supremum. Different
interior sources can have proportional or even zero radiated far fields.

## What is proved, and what is still a hypothesis

Ruling out proportional far fields behind an aperture takes two independent
steps, and both are proved here from stated hypotheses. First, proportionality
on the retained directions lifts to the **full exterior far field**
(`Scattering/Aperture.lean`, from analyticity of the exterior patterns). Second,
two sources with disjoint bounded supports and connected exterior cannot have
nonzero proportional far fields
(`RadiationModel.eqOn_zero_of_proportional_disjoint`, from the hypotheses of
`RadiationModel`). The two are not yet combined into one theorem about a
concrete detector. When applying them slice by slice, the accepted nonzero
signal must have positive weight on the same slices where the open-patch and
polarization hypotheses hold; a positive-measure set of qualified slices with
zero accepted signal alone yields no contradiction.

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
