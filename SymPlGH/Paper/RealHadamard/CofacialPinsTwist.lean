module

public import SymPlGH.Paper.RealHadamard.CofacialPinsSectors
public import SymPlGH.Paper.RealHadamard.Defs

/-!
# Elimination with cofacial pins for the twist of order sixteen

The evaluation formulas for the twinned double of the twist `twist16`: its index
`r = (i, x)` is read as two points of `𝔽₂²`, the frequency `i` and the label `x`,
and its entries are the signs of the exponent `i·y + x·j + Q(x) Q(y)`
(Section 49).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.Paper.Example SymPlGH.Core
open SymPlGH.Complexity.Structured

/-- A pair of bits as a point of `𝔽₂²`. -/
def bitsToF2 (x : Bits) : ZMod 2 × ZMod 2 := (boolToF2 x.1, boolToF2 x.2)

/-- A point of `𝔽₂²` as a pair of bits. -/
def f2ToBits (x : ZMod 2 × ZMod 2) : Bits := (decide (x.1 = 1), decide (x.2 = 1))

theorem f2ToBits_bitsToF2 : ∀ x : Bits, f2ToBits (bitsToF2 x) = x := by decide

theorem bitsToF2_f2ToBits : ∀ x : ZMod 2 × ZMod 2, bitsToF2 (f2ToBits x) = x := by decide

/-- The index of the twist as its frequency and its label in `𝔽₂²`. -/
def twistDecode : Fin 16 ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) where
  toFun r := (bitsToF2 (twistFreq r), bitsToF2 (twistLabel r))
  invFun a := twistIndex (f2ToBits a.1) (f2ToBits a.2)
  left_inv r := by
    simp only [f2ToBits_bitsToF2]
    exact twistIndex_surjective r
  right_inv a := by
    simp only [twistFreq_twistIndex, twistLabel_twistIndex, bitsToF2_f2ToBits]

/-- The entries of the twist are the signs of the exponent `i·y + x·j + Q(x) Q(y)`. -/
theorem twist16_eq_bitSign (a b : Fin 16) :
    twist16 a b = bitSign ℤ (twistExponent (twistDecode a) (twistDecode b)) := by
  fin_cases a <;> fin_cases b <;> rfl

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- **Elimination with cofacial pins for the twist: the evaluation formula.** Let
the pins `P` of a plane multigraph lie on one face, and prescribe their colours `κ`
for the twinned double `M(H)` of the twist of order sixteen. If `s₀` is a labelling
in the solution space and `b` a basis of the direction space, then the pinned
partition function is the number of agreeing shore choices, times the twin factor,
times `4` per free vertex, times `(-1)^φ(s₀)` and the value of the pair-completion
elimination of the polar table of the phase `φ` and its unary phases on `b`. -/
theorem pinnedPartitionFunction_twist16_cofacial {G : MultiGraph V E} {P : Finset V}
    (hplane : (apexGraph G P).IsPlane) (κ : V → Colour 16) {K : Type} [CommRing K] (ι : K)
    (hι : ι ^ 2 = -1) {s₀ : V → ZMod 2 × ZMod 2}
    (hs₀ : s₀ ∈ solutionSet G P (pinLabelBits twistDecode κ)) {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2) (directionSpace G P)) :
    ((pinnedPartitionFunction G (twinnedDouble twist16) P κ : ℤ) : K) =
      shoreCount G P (fun v => (κ v).1) * twinFactor G P (fun v => (κ v).2.2) * 4 ^ Pᶜ.card *
        (bitSign K (pinPhase G P (pinIndexBits twistDecode κ) s₀) *
          gaussianPairValue ι (booleanFullPhaseGaussianPair
            (booleanMatrixOfFn (polarMatrix (pinPhase G P (pinIndexBits twistDecode κ)) s₀
                fun i => (b i : V → ZMod 2 × ZMod 2)),
              List.ofFn (phaseRow (pinPhase G P (pinIndexBits twistDecode κ)) s₀
                fun i => (b i : V → ZMod 2 × ZMod 2))))) :=
  pinnedPartitionFunction_twist_cofacial twist16_eq_bitSign hplane κ ι hι hs₀ b

/-- With an empty solution space the pinned partition function of the twist
vanishes. -/
theorem pinnedPartitionFunction_twist16_eq_zero (G : MultiGraph V E) (P : Finset V)
    (κ : V → Colour 16) (hempty : solutionSet G P (pinLabelBits twistDecode κ) = ∅) :
    pinnedPartitionFunction G (twinnedDouble twist16) P κ = 0 :=
  pinnedPartitionFunction_twist_eq_zero twist16_eq_bitSign G P κ hempty

open Classical in
/-- **Elimination with pins on several faces for the twist: the evaluation
formula.** -/
theorem pinnedPartitionFunction_twist16_faces {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : MultiGraph V E} {P : Finset V} (f : V → ι) (hplane : (faceApexGraph G P f).IsPlane)
    (κ : V → Colour 16) {K : Type} [CommRing K] (ι₀ : K) (hι : ι₀ ^ 2 = -1)
    (sc : (GroupKey ι → ZMod 2 × ZMod 2) → V → ZMod 2 × ZMod 2)
    (hsc : ∀ c, (∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ) c) →
      sc c ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ) c) {n : ℕ}
    (b : Module.Basis (Fin n) (ZMod 2)
      (sectorDirectionSpace G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ))) :
    ((pinnedPartitionFunction G (twinnedDouble twist16) P κ : ℤ) : K) =
      shoreCount G P (fun v => (κ v).1) * twinFactor G P (fun v => (κ v).2.2) * 4 ^ Pᶜ.card *
        ∑ c : GroupKey ι → ZMod 2 × ZMod 2,
          if ∃ ℓ, ℓ ∈ sectorSet G P f (fun v => (κ v).1) (pinLabelBits twistDecode κ) c then
            bitSign K (pinPhase G P (pinIndexBits twistDecode κ) (sc c)) *
              gaussianPairValue ι₀ (booleanFullPhaseGaussianPair
                (booleanMatrixOfFn (polarMatrix (pinPhase G P (pinIndexBits twistDecode κ)) (sc c)
                    fun i => (b i : V → ZMod 2 × ZMod 2)),
                  List.ofFn (phaseRow (pinPhase G P (pinIndexBits twistDecode κ)) (sc c)
                    fun i => (b i : V → ZMod 2 × ZMod 2))))
          else 0 :=
  pinnedPartitionFunction_twist_faces twist16_eq_bitSign f hplane κ ι₀ hι sc hsc b

end SymPlGH.Paper.RealHadamard
