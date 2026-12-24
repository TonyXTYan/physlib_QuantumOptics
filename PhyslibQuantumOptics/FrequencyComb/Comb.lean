/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Optical frequency combs, the carrier-envelope phase and second-harmonic generation

## Conventions (assumptions, all explicit)

* **Analytic signal.** A field at a fixed plane, in one polarisation and one transverse mode, is
  the complex analytic signal `E : ℝ → ℂ` (the real field is `re E`). A positive-frequency
  component at frequency `f` (in Hz, not rad/s) is `tone f t = exp(2π i f t)`, Mathlib's Fourier
  sign convention.
* **Pulse train.** A train of pulses with period `T` whose pulses differ only by a constant phase
  step `Δφ` (the carrier-envelope phase slip) is a `QuasiPeriodic E T Δφ` field:
  `E (t + T) = exp(i Δφ) E t` for every `t`. With `f_rep = 1 / T`, the offset is
  `f_ceo = Δφ f_rep / (2π)`, defined modulo `f_rep` because `Δφ` is defined modulo `2π`.
  Flipping the sign convention of the carrier phase flips the sign of `f_ceo`.
* **Comb field.** A field made of finitely many comb lines `fₙ = n f_rep + f_ceo` is
  `combField f_rep f_ceo s a t = ∑ n ∈ s, aₙ exp(2π i fₙ t)`.

## Results

* `tone_add_freq`, `tone_add_time`, `conj_tone`, `norm_tone` : algebra of single tones.
* `combField_quasiPeriodic` : a comb field is a pulse train, `E (t + 1/f_rep) = exp(i Δφ) E t`
  with `Δφ = cepSlip f_rep f_ceo = 2π f_ceo / f_rep`.
* `QuasiPeriodic.mul_tone_periodic` : conversely, for any pulse train,
  `t ↦ exp(-2π i f_ceo t) E t` is `T`-periodic. (Expanding that periodic function in a Fourier
  series gives lines at `f_ceo + j f_rep`; that last step is **not** formalised here.)
* `QuasiPeriodic.mul`, `.conjugate`, `.conj_mul`, `.normSq` : phase steps add under products, change
  sign under conjugation, and cancel in `|E|²` (which is therefore `T`-periodic: no offset).
* `PhaseCovariant S q` : a map on fields that commutes with time translation and has *phase charge*
  `q`, `S[e^{iθ} h] = e^{iqθ} S[h]`. `PhaseCovariant.quasiPeriodic` : such a map turns phase step
  `Δφ` into `q Δφ`, so offset `f_ceo` into `q f_ceo`. Instances: `id` and time delays (`q = 1`,
  linear time-invariant optics), the instantaneous square `E ↦ E²` (`q = 2`, second-harmonic and
  sum-frequency generation of the analytic field), `E ↦ |E|²` (`q = 0`, difference-frequency
  generation / optical rectification); charges multiply under composition.
* `two_mul_combLine_sub` : the f-2f identity `2 fₙ - f₂ₙ = f_ceo`.
* `combLine_add_combLine` : `fₙ + fₘ = (n + m) f_rep + 2 f_ceo`, and `combField_sq` : the square
  of a comb field is a comb field with the same `f_rep` and offset `2 f_ceo`.
* `combLine_sub_combLine` : difference frequencies `fₙ - fₘ = (n - m) f_rep` carry no offset.
* `re_sq` : the square of the real field is `(re (E²) + |E|²) / 2`, the second-harmonic and
  difference-frequency parts of an instantaneous `χ⁽²⁾` response.
* `combLine_add_mul` / `range_combLine_add_mul` : `f_ceo` and `f_ceo + k f_rep` give the same set
  of lines (relabelled), so only `f_ceo mod f_rep` is physical.
* `combField_sub_time` : a delay `τ` multiplies each amplitude by `exp(-2π i fₙ τ)`; line
  frequencies are unchanged.

All results are fully proved (no `sorry`, no extra axioms).
-/

open Complex ComplexConjugate Real

namespace PhyslibQuantumOptics

/-! ### Single tones -/

lemma normSq_exp_ofReal_mul_I' (x : ℝ) : Complex.normSq (Complex.exp (x * I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Unit-amplitude positive-frequency component at frequency `f` (Hz): `exp(2π i f t)`. -/
noncomputable def tone (f t : ℝ) : ℂ := Complex.exp ((2 * π * f * t : ℝ) * I)

lemma tone_add_freq (f g t : ℝ) : tone (f + g) t = tone f t * tone g t := by
  simp only [tone, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma tone_add_time (f t s : ℝ) : tone f (t + s) = tone f t * tone f s := by
  simp only [tone, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma tone_zero_freq (t : ℝ) : tone 0 t = 1 := by simp [tone]

lemma conj_tone (f t : ℝ) : conj (tone f t) = tone (-f) t := by
  simp only [tone, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

@[simp] lemma norm_tone (f t : ℝ) : ‖tone f t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] lemma normSq_tone (f t : ℝ) : Complex.normSq (tone f t) = 1 := by
  rw [Complex.normSq_eq_norm_sq, norm_tone, one_pow]

/-- `conj (tone f t) * tone f t = 1`. -/
lemma conj_tone_mul_tone (f t : ℝ) : conj (tone f t) * tone f t = 1 := by
  rw [conj_tone, ← tone_add_freq, neg_add_cancel, tone_zero_freq]

/-- Advancing a tone by `T` multiplies it by the phase `exp(2π i f T)`. -/
lemma tone_add_time' (f t T : ℝ) :
    tone f (t + T) = Complex.exp ((2 * π * f * T : ℝ) * I) * tone f t := by
  rw [tone_add_time, mul_comm]
  rfl

/-! ### Pulse trains (quasi-periodic fields) -/

/-- A pulse train with period `T` and pulse-to-pulse phase step `Δφ`:
`E (t + T) = exp(i Δφ) E t` for all `t`. -/
def QuasiPeriodic (E : ℝ → ℂ) (T Δφ : ℝ) : Prop :=
  ∀ t, E (t + T) = Complex.exp (Δφ * I) * E t

namespace QuasiPeriodic

variable {E F : ℝ → ℂ} {T Δφ Δψ : ℝ}

lemma funext_shift (h : QuasiPeriodic E T Δφ) :
    (fun t => E (t + T)) = fun t => Complex.exp (Δφ * I) * E t :=
  funext h

lemma add (hE : QuasiPeriodic E T Δφ) (hF : QuasiPeriodic F T Δφ) :
    QuasiPeriodic (E + F) T Δφ := fun t => by
  simp only [Pi.add_apply, hE t, hF t, mul_add]

lemma const_mul (c : ℂ) (hE : QuasiPeriodic E T Δφ) :
    QuasiPeriodic (fun t => c * E t) T Δφ := fun t => by
  simp only [hE t]
  ring

lemma sum {ι : Type*} (s : Finset ι) {G : ι → ℝ → ℂ} (h : ∀ i ∈ s, QuasiPeriodic (G i) T Δφ) :
    QuasiPeriodic (fun t => ∑ i ∈ s, G i t) T Δφ := fun t => by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi t

/-- Phase steps add under (pointwise) products. -/
lemma mul (hE : QuasiPeriodic E T Δφ) (hF : QuasiPeriodic F T Δψ) :
    QuasiPeriodic (fun t => E t * F t) T (Δφ + Δψ) := fun t => by
  dsimp only
  rw [hE t, hF t]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- Conjugation reverses the phase step. -/
lemma conjugate (hE : QuasiPeriodic E T Δφ) : QuasiPeriodic (fun t => conj (E t)) T (-Δφ) := fun t => by
  dsimp only
  rw [hE t, map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring_nf

/-- Cross term of two pulse trains: `conj E · F` has phase step `Δψ - Δφ`. -/
lemma conj_mul (hE : QuasiPeriodic E T Δφ) (hF : QuasiPeriodic F T Δψ) :
    QuasiPeriodic (fun t => conj (E t) * F t) T (Δψ - Δφ) := by
  have := hE.conjugate.mul hF
  rwa [neg_add_eq_sub] at this

/-- `|E|²` has phase step `0`: it is `T`-periodic, with lines at multiples of `1/T` only. -/
lemma normSq (hE : QuasiPeriodic E T Δφ) :
    Function.Periodic (fun t => Complex.normSq (E t)) T := fun t => by
  simp only [hE t, map_mul, normSq_exp_ofReal_mul_I', one_mul]

/-- A pulse train with phase step `0` is periodic. -/
lemma periodic_of_zero (hE : QuasiPeriodic E T 0) : Function.Periodic E T := fun t => by
  simpa using hE t

/-- Removing the offset: with `f_ceo = Δφ / (2π T)`, `t ↦ exp(-2π i f_ceo t) E t` is
`T`-periodic. Its Fourier series (not formalised here) has lines at `j / T`, so `E` has lines at
`f_ceo + j / T`. -/
lemma mul_tone_periodic (hE : QuasiPeriodic E T Δφ) (hT : T ≠ 0) :
    Function.Periodic (fun t => tone (-(Δφ / (2 * π * T))) t * E t) T := fun t => by
  simp only
  rw [tone_add_time', hE t]
  have h2 : (2 * π * -(Δφ / (2 * π * T)) * T : ℝ) = -Δφ := by
    field_simp
  rw [h2]
  calc Complex.exp ((-Δφ : ℝ) * I) * tone (-(Δφ / (2 * π * T))) t *
        (Complex.exp (Δφ * I) * E t)
      = (Complex.exp ((-Δφ : ℝ) * I) * Complex.exp (Δφ * I)) *
          (tone (-(Δφ / (2 * π * T))) t * E t) := by ring
    _ = tone (-(Δφ / (2 * π * T))) t * E t := by
        rw [← Complex.exp_add]
        push_cast
        simp

/-- A single tone is a pulse train with phase step `2π f T` for any period `T`. -/
lemma of_tone (f T : ℝ) : QuasiPeriodic (tone f) T (2 * π * f * T) := fun t =>
  tone_add_time' f t T

end QuasiPeriodic

/-! ### Maps with phase charge `q` -/

/-- A map on fields that commutes with time translation and has phase charge `q`:
`S[e^{iθ} h] = e^{iqθ} S[h]`. Linear time-invariant optics (filters, dispersion, delay) has
`q = 1`, second-harmonic and sum-frequency generation `q = 2`, difference-frequency generation
`q = 0`. -/
structure PhaseCovariant (S : (ℝ → ℂ) → ℝ → ℂ) (q : ℤ) : Prop where
  shift : ∀ (h : ℝ → ℂ) (τ t : ℝ), S (fun t => h (t + τ)) t = S h (t + τ)
  phase : ∀ (h : ℝ → ℂ) (θ t : ℝ),
    S (fun t => Complex.exp (θ * I) * h t) t = Complex.exp ((q * θ : ℝ) * I) * S h t

namespace PhaseCovariant

variable {S R : (ℝ → ℂ) → ℝ → ℂ} {p q : ℤ}

/-- A map of phase charge `q` turns a pulse train with phase step `Δφ` into one with phase step
`q Δφ` (same period): offset `f_ceo` becomes `q f_ceo`. -/
theorem quasiPeriodic (hS : PhaseCovariant S q) {E : ℝ → ℂ} {T Δφ : ℝ}
    (hE : QuasiPeriodic E T Δφ) : QuasiPeriodic (S E) T (q * Δφ) := fun t => by
  rw [← hS.shift, hE.funext_shift, hS.phase]

lemma phase_funext (hS : PhaseCovariant S q) (h : ℝ → ℂ) (θ : ℝ) :
    S (fun t => Complex.exp (θ * I) * h t) = fun t => Complex.exp ((q * θ : ℝ) * I) * S h t :=
  funext (hS.phase h θ)

/-- The identity has phase charge `1`. -/
lemma id : PhaseCovariant (fun h => h) 1 where
  shift _ _ _ := rfl
  phase _ _ _ := by simp

/-- A time delay `τ` has phase charge `1`. -/
lemma delay (τ : ℝ) : PhaseCovariant (fun h t => h (t - τ)) 1 where
  shift h σ t := by simp only; ring_nf
  phase _ _ _ := by simp

/-- Instantaneous second-harmonic generation of the analytic field, `E ↦ E²`, has charge `2`. -/
lemma sq : PhaseCovariant (fun h t => h t ^ 2) 2 where
  shift _ _ _ := rfl
  phase h θ t := by
    simp only [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf

/-- `E ↦ |E|²` (difference-frequency generation, optical rectification) has charge `0`. -/
lemma normSq : PhaseCovariant (fun h t => (Complex.normSq (h t) : ℂ)) 0 where
  shift _ _ _ := rfl
  phase h θ t := by simp [normSq_exp_ofReal_mul_I']

/-- Charges multiply under composition. -/
lemma comp (hS : PhaseCovariant S p) (hR : PhaseCovariant R q) :
    PhaseCovariant (fun h => R (S h)) (q * p) where
  shift h τ t := by
    rw [← hR.shift]
    congr 1
    exact funext fun t => hS.shift h τ t
  phase h θ t := by
    rw [hS.phase_funext, hR.phase]
    congr 3
    push_cast
    ring

end PhaseCovariant

/-! ### Comb lines -/

/-- The `n`-th line of a comb with repetition rate `frep` and offset `fceo`:
`fₙ = n frep + fceo`. -/
def combLine (frep fceo : ℝ) (n : ℤ) : ℝ := n * frep + fceo

/-- The f-2f identity: `2 fₙ - f₂ₙ = f_ceo`. -/
theorem two_mul_combLine_sub (frep fceo : ℝ) (n : ℤ) :
    2 * combLine frep fceo n - combLine frep fceo (2 * n) = fceo := by
  simp only [combLine]
  push_cast
  ring

/-- Sum frequencies of two comb lines sit on a comb with the same `frep` and offset `2 fceo`. -/
theorem combLine_add_combLine (frep fceo : ℝ) (n m : ℤ) :
    combLine frep fceo n + combLine frep fceo m = combLine frep (2 * fceo) (n + m) := by
  simp only [combLine]
  push_cast
  ring

/-- Difference frequencies of two comb lines carry no offset. -/
theorem combLine_sub_combLine (frep fceo : ℝ) (n m : ℤ) :
    combLine frep fceo n - combLine frep fceo m = combLine frep 0 (n - m) := by
  simp only [combLine]
  push_cast
  ring

/-- Changing `fceo` by a multiple of `frep` relabels the lines. -/
theorem combLine_add_mul (frep fceo : ℝ) (k n : ℤ) :
    combLine frep (fceo + k * frep) n = combLine frep fceo (n + k) := by
  simp only [combLine]
  push_cast
  ring

/-- Only `fceo mod frep` is physical: `fceo` and `fceo + k frep` give the same set of lines. -/
theorem range_combLine_add_mul (frep fceo : ℝ) (k : ℤ) :
    Set.range (combLine frep (fceo + k * frep)) = Set.range (combLine frep fceo) := by
  ext f
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n + k, (combLine_add_mul frep fceo k n).symm⟩
  · rintro ⟨n, rfl⟩
    refine ⟨n - k, ?_⟩
    rw [combLine_add_mul, sub_add_cancel]

/-! ### Comb fields -/

/-- A field made of finitely many comb lines: `∑ n ∈ s, aₙ exp(2π i fₙ t)`. -/
noncomputable def combField (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ s, a n * tone (combLine frep fceo n) t

/-- The carrier-envelope phase slip per pulse, `Δφ = 2π fceo / frep`. -/
noncomputable def cepSlip (frep fceo : ℝ) : ℝ := 2 * π * fceo / frep

/-- One period `1/frep` advances the comb line `fₙ` by the phase `2π n + Δφ`, i.e. by `Δφ`. -/
lemma tone_combLine_inv (frep fceo : ℝ) (hf : frep ≠ 0) (n : ℤ) :
    tone (combLine frep fceo n) (1 / frep) = Complex.exp (cepSlip frep fceo * I) := by
  have hr : 2 * π * combLine frep fceo n * (1 / frep) = n * (2 * π) + cepSlip frep fceo := by
    simp only [combLine, cepSlip]
    field_simp
  rw [tone, hr]
  push_cast
  rw [add_mul, Complex.exp_add, mul_assoc, Complex.exp_int_mul_two_pi_mul_I, one_mul]

/-- A comb field is a pulse train with period `1/frep` and phase step `2π fceo / frep`. -/
theorem combField_quasiPeriodic (frep fceo : ℝ) (hf : frep ≠ 0) (s : Finset ℤ) (a : ℤ → ℂ) :
    QuasiPeriodic (combField frep fceo s a) (1 / frep) (cepSlip frep fceo) := fun t => by
  simp only [combField, Finset.mul_sum, tone_add_time, tone_combLine_inv frep fceo hf]
  exact Finset.sum_congr rfl fun n _ => by ring

/-- The comb field with no offset is periodic with period `1/frep`. -/
lemma combField_periodic (frep : ℝ) (hf : frep ≠ 0) (s : Finset ℤ) (a : ℤ → ℂ) :
    Function.Periodic (combField frep 0 s a) (1 / frep) := by
  have := combField_quasiPeriodic frep 0 hf s a
  simp only [cepSlip, mul_zero, zero_div] at this
  exact QuasiPeriodic.periodic_of_zero this

/-- Second-harmonic generation of a comb (instantaneous, analytic field): the square of a comb
field is a sum of lines of the comb with the same `frep` and offset `2 fceo`. Odd `n + m` come
from sum-frequency pairs `n ≠ m`. -/
theorem combField_sq (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    combField frep fceo s a t ^ 2 =
      ∑ n ∈ s, ∑ m ∈ s, a n * a m * tone (combLine frep (2 * fceo) (n + m)) t := by
  rw [sq, combField, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [← combLine_add_combLine, tone_add_freq]
  ring

/-- `|E|²` of a comb field is a sum of lines at `(n - m) frep`, with no offset. -/
theorem normSq_combField (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t : ℝ) :
    (Complex.normSq (combField frep fceo s a t) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, a n * conj (a m) * tone (combLine frep 0 (n - m)) t := by
  rw [Complex.normSq_eq_conj_mul_self, combField, map_sum, mul_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, conj_tone, ← combLine_sub_combLine, sub_eq_add_neg, tone_add_freq]
  ring

/-- Square of the real field: `(re E)² = (re (E²) + |E|²) / 2`. An instantaneous `χ⁽²⁾`
response of the real field is the second-harmonic part `re (E²)` plus the difference-frequency
part `|E|²`. -/
lemma re_sq (z : ℂ) : z.re ^ 2 = ((z ^ 2).re + Complex.normSq z) / 2 := by
  rw [sq, sq, Complex.mul_re, Complex.normSq_apply]
  ring

/-- A delay `τ` multiplies each line amplitude by `exp(-2π i fₙ τ)` and leaves the line
frequencies unchanged. -/
theorem combField_sub_time (frep fceo : ℝ) (s : Finset ℤ) (a : ℤ → ℂ) (t τ : ℝ) :
    combField frep fceo s a (t - τ) =
      combField frep fceo s (fun n => a n * tone (combLine frep fceo n) (-τ)) t := by
  simp only [combField, sub_eq_add_neg, tone_add_time]
  exact Finset.sum_congr rfl fun n _ => by ring

end PhyslibQuantumOptics
