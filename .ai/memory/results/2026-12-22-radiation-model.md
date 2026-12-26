# What the radiation model assumes

Date: 22 Dec 2026. Status: settled as the present scope. Merged in [pull request 4](https://github.com/TonyXTYan/physlib_QuantumOptics/pull/4).

- `RadiationModel` takes as given: local field equations, a radiation condition and a far field that ignore bounded regions, energy balance with passivity, and Rellich's lemma with unique continuation through the medium.
- `RadiationModel.trivialModel` shows that these hypotheses can hold together. Its far field is zero, so it is no example of a radiating source.
- The aperture results assume that the exterior fields are analytic. A bounded-source representation gives this, and it is not derived from Maxwell's equations. The scope is in `APERTURE-SCOPE.md`.
