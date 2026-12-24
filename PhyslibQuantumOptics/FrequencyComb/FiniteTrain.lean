/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibQuantumOptics.FrequencyComb.Poisson

/-!
# Finite pulse trains: line shape (Dirichlet kernel)

A real laser emits a finite number of pulses within any measurement. With pulses at `m T`,
`m ∈ s`, the spectrum is the single-pulse spectrum times an array factor,

  `𝓕 E_s ν = A_s(T (ν - f_ceo)) · ĝ ν`,   `A_s x = ∑_{m ∈ s} exp(-2π i m x)`.

For `N` consecutive pulses `A` is the Dirichlet kernel `D_N`. It equals `N` on the comb lines
(`T(ν - f_ceo) ∈ ℤ`, i.e. `ν = fₙ`), has its first zeros at `ν = fₙ ± f_rep/N` (line width
`~ f_rep / N`), and `D_N / N` tends to `1` on the lines and to `0` between them. So the spectrum
per pulse, `𝓕 E_N / N`, converges to `ĝ` on the comb lines and to `0` elsewhere.

## Model (assumptions, all explicit)

* The single pulse `g` is integrable (finite area); nothing else is assumed for the finite
  train.
* For the link to the infinite train: the pulse terms are summable at the time `t` considered.

## Results

* `fourier_trainOn`: spectrum of a finite train = array factor × pulse spectrum.
* `dirichlet_mul`: closed form `D_N(x) (e^{-2πix} - 1) = e^{-2πiNx} - 1`.
* `dirichlet_int`: `D_N = N` on the lines. `norm_dirichlet_le`: `|D_N| ≤ N`.
* `dirichlet_eq_zero`: `D_N x = 0` when `N x ∈ ℤ`, `x ∉ ℤ` (zeros at `f_rep / N` from a line).
* `norm_dirichlet_le_of_ne`: off the lines `|D_N|` is bounded independently of `N`.
* `tendsto_dirichlet_div_of_int`, `tendsto_dirichlet_div_of_not_int`: `D_N / N → 1` on lines,
  `→ 0` off lines; `tendsto_fourier_nPulseTrain_div_*` give the same for the spectrum per pulse.
* `tendsto_symmetricTrain`: symmetric finite trains (`|m| ≤ N`) converge to the infinite
  `pulseTrain` when the pulse terms are summable.

All results are fully proved (no `sorry`, no extra axioms).
-/

namespace PhyslibQuantumOptics

open Complex Real MeasureTheory Filter Topology
open scoped FourierTransform

noncomputable section

/-- A finite pulse train: pulses at `m T` with carrier phase `2π f_ceo m T`, for `m ∈ s`. -/
def trainOn (g : ℝ → ℂ) (T fceo : ℝ) (s : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ m ∈ s, tone fceo (m * T) * g (t - m * T)

/-- The array factor of the pulse positions `s`: `A_s x = ∑_{m ∈ s} exp(-2π i m x)`. -/
def arrayFactor (s : Finset ℤ) (x : ℝ) : ℂ := ∑ m ∈ s, tone (-x) m

/-- Translating a pulse by `a` multiplies its spectrum by `exp(-2π i ν a)`. -/
lemma fourier_translate (g : ℝ → ℂ) (a ν : ℝ) :
    𝓕 (fun v => g (v - a)) ν = tone (-ν) a * 𝓕 g ν := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h := integral_sub_right_eq_self (μ := volume)
    (fun s : ℝ => Complex.exp (↑(-2 * π * s * ν) * I) • g s) a
  rw [← h, ← integral_const_mul]
  congr 1
  funext v
  simp only [smul_eq_mul, tone, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Spectrum of a finite pulse train**: array factor times the single-pulse spectrum. -/
theorem fourier_trainOn {g : ℝ → ℂ} (hg : Integrable g) (T fceo : ℝ) (s : Finset ℤ) (ν : ℝ) :
    𝓕 (trainOn g T fceo s) ν = arrayFactor s (T * (ν - fceo)) * 𝓕 g ν := by
  have hint : ∀ m : ℤ, Integrable (fun v : ℝ =>
      Complex.exp (↑(-2 * π * v * ν) * I) • (tone fceo (m * T) * g (v - m * T))) := by
    intro m
    have hc : Continuous fun v : ℝ => Complex.exp (↑(-2 * π * v * ν) * I) := by fun_prop
    have hm : AEStronglyMeasurable (fun v : ℝ => Complex.exp (↑(-2 * π * v * ν) * I)) volume :=
      hc.aestronglyMeasurable
    have h1 : Integrable (fun v : ℝ => tone fceo (m * T) * g (v - m * T)) :=
      (hg.comp_sub_right ((m : ℝ) * T)).const_mul _
    have hb : ∀ᵐ v ∂(volume : Measure ℝ), ‖Complex.exp (↑(-2 * π * v * ν) * I)‖ ≤ 1 :=
      ae_of_all _ fun v => (Complex.norm_exp_ofReal_mul_I _).le
    exact h1.bdd_mul hm hb
  have hterm : ∀ m : ℤ,
      ∫ v : ℝ, Complex.exp (↑(-2 * π * v * ν) * I) • (tone fceo (m * T) * g (v - m * T))
        = tone fceo (m * T) * (tone (-ν) (m * T) * 𝓕 g ν) := by
    intro m
    rw [← fourier_translate, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [smul_eq_mul]
    ring
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [trainOn, Finset.smul_sum]
  rw [integral_finsetSum s (fun m _ => hint m), arrayFactor, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hterm m, ← mul_assoc]
  congr 1
  simp only [tone, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ### The Dirichlet kernel -/

/-- The Dirichlet kernel `D_N x = ∑_{m < N} exp(-2π i m x)`. -/
def dirichlet (N : ℕ) (x : ℝ) : ℂ := ∑ m ∈ Finset.range N, tone (-x) m

/-- `N` consecutive pulses `m = 0, …, N-1`. -/
def nPulses (N : ℕ) : Finset ℤ := (Finset.range N).map ⟨((↑) : ℕ → ℤ), Nat.cast_injective⟩

lemma arrayFactor_nPulses (N : ℕ) (x : ℝ) : arrayFactor (nPulses N) x = dirichlet N x := by
  simp [arrayFactor, dirichlet, nPulses]

/-- Spectrum of `N` consecutive pulses: `D_N(T(ν - f_ceo)) · ĝ ν`. -/
theorem fourier_nPulseTrain {g : ℝ → ℂ} (hg : Integrable g) (T fceo : ℝ) (N : ℕ) (ν : ℝ) :
    𝓕 (trainOn g T fceo (nPulses N)) ν = dirichlet N (T * (ν - fceo)) * 𝓕 g ν := by
  rw [fourier_trainOn hg, arrayFactor_nPulses]

lemma tone_natCast (f : ℝ) (m : ℕ) : tone f m = tone f 1 ^ m := by
  unfold tone
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma tone_one_eq_one_iff {f : ℝ} : tone f 1 = 1 ↔ ∃ k : ℤ, f = k := by
  unfold tone
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((2 * π * f * 1 : ℝ) : ℂ) = ((n * (2 * π) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ I_ne_zero
      rw [hn]
      push_cast
      ring
    have h2 : (2 * π * f * 1 : ℝ) = n * (2 * π) := by exact_mod_cast h1
    have h3 : (2 * π) * f = (2 * π) * n := by linarith
    exact mul_left_cancel₀ (by positivity) h3
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- Closed form: `D_N(x) (e^{-2πix} - 1) = e^{-2πiNx} - 1`. -/
theorem dirichlet_mul (N : ℕ) (x : ℝ) :
    dirichlet N x * (tone (-x) 1 - 1) = tone (-x) N - 1 := by
  simp only [dirichlet, tone_natCast]
  exact geom_sum_mul _ _

/-- On a comb line the kernel is `N`: all pulses add in phase. -/
theorem dirichlet_int (N : ℕ) (k : ℤ) : dirichlet N k = N := by
  have h : tone (-(k : ℝ)) 1 = 1 := tone_one_eq_one_iff.2 ⟨-k, by push_cast; ring⟩
  simp [dirichlet, tone_natCast, h]

theorem norm_dirichlet_le (N : ℕ) (x : ℝ) : ‖dirichlet N x‖ ≤ N :=
  (norm_sum_le _ _).trans (by simp)

lemma tone_ne_one_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k) : tone (-x) 1 ≠ 1 := fun h => by
  obtain ⟨k, hk⟩ := tone_one_eq_one_iff.1 h
  exact hx ⟨-k, by push_cast; linarith⟩

/-- Zeros of the line shape: `D_N x = 0` when `N x ∈ ℤ` but `x ∉ ℤ`. With `x = T(ν - f_ceo)`
the first zeros next to line `n` are at `ν = fₙ ± f_rep / N`. -/
theorem dirichlet_eq_zero {N : ℕ} {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k) (hN : ∃ k : ℤ, N * x = k) :
    dirichlet N x = 0 := by
  have hN1 : tone (-x) N = 1 := by
    obtain ⟨k, hk⟩ := hN
    rw [show tone (-x) N = tone (-(N * x)) 1 by unfold tone; congr 1; push_cast; ring]
    exact tone_one_eq_one_iff.2 ⟨-k, by rw [hk]; push_cast; ring⟩
  have h := dirichlet_mul N x
  rw [hN1, sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 (tone_ne_one_of_not_int hx))

/-- Off the lines the kernel stays bounded as `N` grows. -/
theorem norm_dirichlet_le_of_ne {x : ℝ} (hq : tone (-x) 1 ≠ 1) (N : ℕ) :
    ‖dirichlet N x‖ ≤ 2 / ‖tone (-x) 1 - 1‖ := by
  have hne : tone (-x) 1 - 1 ≠ 0 := sub_ne_zero.2 hq
  rw [le_div_iff₀ (norm_pos_iff.2 hne), ← norm_mul, dirichlet_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_tone, norm_one]
  norm_num

theorem tendsto_dirichlet_div_of_int (k : ℤ) :
    Tendsto (fun N : ℕ => dirichlet N k / N) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [dirichlet_int, div_self (by exact_mod_cast (by omega : N ≠ 0))]

theorem tendsto_dirichlet_div_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, x = k) :
    Tendsto (fun N : ℕ => dirichlet N x / N) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun N => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (2 / ‖tone (-x) 1 - 1‖))
  rw [norm_div, Complex.norm_natCast]
  gcongr
  exact norm_dirichlet_le_of_ne (tone_ne_one_of_not_int hx) N

/-- On a comb line (`T(ν - f_ceo) = k`), the spectrum per pulse tends to `ĝ ν`. -/
theorem tendsto_fourier_nPulseTrain_div_of_line {g : ℝ → ℂ} (hg : Integrable g)
    {T fceo ν : ℝ} {k : ℤ} (hk : T * (ν - fceo) = k) :
    Tendsto (fun N : ℕ => 𝓕 (trainOn g T fceo (nPulses N)) ν / N) atTop (𝓝 (𝓕 g ν)) := by
  have h := (tendsto_dirichlet_div_of_int k).mul_const (𝓕 g ν)
  rw [one_mul] at h
  refine h.congr fun N => ?_
  rw [fourier_nPulseTrain hg, hk]
  ring

/-- Between the comb lines, the spectrum per pulse tends to `0`. -/
theorem tendsto_fourier_nPulseTrain_div_of_not_line {g : ℝ → ℂ} (hg : Integrable g)
    {T fceo ν : ℝ} (hx : ¬ ∃ k : ℤ, T * (ν - fceo) = k) :
    Tendsto (fun N : ℕ => 𝓕 (trainOn g T fceo (nPulses N)) ν / N) atTop (𝓝 0) := by
  have h := (tendsto_dirichlet_div_of_not_int hx).mul_const (𝓕 g ν)
  rw [zero_mul] at h
  refine h.congr fun N => ?_
  rw [fourier_nPulseTrain hg]
  ring

/-- Symmetric finite trains `|m| ≤ N` converge to the infinite train when the pulse terms are
summable. -/
theorem tendsto_symmetricTrain {g : ℝ → ℂ} {T fceo t : ℝ}
    (hs : Summable fun m : ℤ => tone fceo (m * T) * g (t - m * T)) :
    Tendsto (fun N : ℕ => trainOn g T fceo (Finset.Icc (-(N : ℤ)) N) t) atTop
      (𝓝 (pulseTrain g T fceo t)) := by
  have hmono : Monotone fun N : ℕ => Finset.Icc (-(N : ℤ)) N := fun a b hab =>
    Finset.Icc_subset_Icc (by simpa using hab) (by simpa using hab)
  have hcov : ∀ m : ℤ, ∃ N : ℕ, m ∈ Finset.Icc (-(N : ℤ)) N := fun m =>
    ⟨m.natAbs, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  exact hs.hasSum.comp (tendsto_atTop_finset_of_monotone hmono hcov)

end

end PhyslibQuantumOptics
