# Reflection measures the parity of the displaced number

Module `PhyslibQuantumOptics.Sources.ParityNumber`, source [`PhyslibQuantumOptics/Sources/ParityNumber.lean`](../../../PhyslibQuantumOptics/Sources/ParityNumber.lean).

In oscillator units the n-th translated level is Hₙ(x−a) times its
normalised Gaussian envelope. Reflection about a acts on that level
with eigenvalue (−1)ⁿ. The two-station projector therefore selects
precisely the indicated pair of number parities on product levels.

### `PhyslibQuantumOptics.CV.Parity.numberBit`

Outcome bit of a definite occupation number. Zero photons are even.

```lean
def PhyslibQuantumOptics.CV.Parity.numberBit (n : ℕ) : Bool
```

Definition:

```lean
def numberBit (n : ℕ) : Bool := if Even n then false else true
```

### `PhyslibQuantumOptics.CV.Parity.number_sign`

```lean
theorem PhyslibQuantumOptics.CV.Parity.number_sign (n : ℕ) :
  PhyslibQuantumOptics.CV.Parity.sign (PhyslibQuantumOptics.CV.Parity.numberBit n) = (-1) ^ n
```

### `PhyslibQuantumOptics.CV.Parity.level`

Hermite wave of oscillator length one centred at a.

```lean
def PhyslibQuantumOptics.CV.Parity.level (a : ℝ) (n : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
def level (a : ℝ) (n : ℕ) (x : ℝ) : ℝ := hermiteWave 1 n (x-a)
```

### `PhyslibQuantumOptics.CV.Parity.level_inner`

Translation preserves the orthonormality of the oscillator functions.

```lean
theorem PhyslibQuantumOptics.CV.Parity.level_inner (a : ℝ) (n k : ℕ) :
  ∫ (x : ℝ),
      PhyslibQuantumOptics.CV.Parity.level a n x * PhyslibQuantumOptics.CV.Parity.level a k x =
    if n = k then 1 else 0
```

### `PhyslibQuantumOptics.CV.Parity.level_reflect`

The reflection about a is diagonal on the translated number levels.

```lean
theorem PhyslibQuantumOptics.CV.Parity.level_reflect (a : ℝ) (n : ℕ) (x : ℝ) :
  PhyslibQuantumOptics.CV.Parity.level a n (2 * a - x) =
    PhyslibQuantumOptics.CV.Parity.sign (PhyslibQuantumOptics.CV.Parity.numberBit n) *
      PhyslibQuantumOptics.CV.Parity.level a n x
```

### `PhyslibQuantumOptics.CV.Parity.project_levels`

Each pair of displaced number levels passes exactly the projector
with the matching two parity bits.

```lean
theorem PhyslibQuantumOptics.CV.Parity.project_levels (a b : ℝ) (n k : ℕ) (i j : Bool) (x y : ℝ) :
  PhyslibQuantumOptics.CV.Parity.project
      (fun z t =>
        PhyslibQuantumOptics.CV.Parity.level a n z * PhyslibQuantumOptics.CV.Parity.level b k t)
      a b i j x y =
    if
        (i, j) =
          (PhyslibQuantumOptics.CV.Parity.numberBit n,
            PhyslibQuantumOptics.CV.Parity.numberBit k) then
      PhyslibQuantumOptics.CV.Parity.level a n x * PhyslibQuantumOptics.CV.Parity.level b k y
    else 0
```
