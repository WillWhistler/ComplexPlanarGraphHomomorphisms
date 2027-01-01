module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEqualityCapsFromTwo
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredPrefixPath
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity

/-!
# Even matchgate source normalization using named `EQᶜ₂`

The even branch of Cai–Fu Lemma 2.36 can use the named left binary
parity gate directly. A unit right equality is the only additional
shore-return resource. The chosen nonzero support coefficient and
every scalar charged by the adjacent flip path are retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement
open SymPlGH.Core.CaiFu
open scoped symmDiff

variable {K : Type} [Field K] {palette : Palette K 2}

private theorem wordOfSupport_xor (n : ℕ)
    (s : Finset (Fin n)) (point : Fin n → Fin 2) :
    binaryWordOfSupport (s ∆ binaryOneSupport point) =
      binaryXor (binaryWordOfSupport s) point := by
  apply (binarySupportEquiv n).injective
  change binaryOneSupport (binaryWordOfSupport (s ∆ binaryOneSupport point)) =
    binaryOneSupport (binaryXor (binaryWordOfSupport s) point)
  rw [binaryOneSupport_wordOfSupport, binaryOneSupport_xor,
    binaryOneSupport_wordOfSupport]

/-- A nonzero scalar and a Boolean input translation preserve and
reflect the ordered matchgate identities. -/
theorem caiFuXorShift_matchgate_iff {n : ℕ}
    (source shifted : (Fin n → Fin 2) → K)
    (point : Fin n → Fin 2) (scalar : K) (hscalar : scalar ≠ 0)
    (hvalue : ∀ bits, shifted bits = scalar * source (binaryXor bits point)) :
    CaiFuMatchgateIdentities (fun support => shifted (binaryWordOfSupport support)) ↔
      CaiFuMatchgateIdentities (fun support => source (binaryWordOfSupport support)) := by
  let mask := binaryOneSupport point
  have hcoeff (s : Finset (Fin n)) :
      shifted (binaryWordOfSupport s) = scalar * source (binaryWordOfSupport (s ∆ mask)) := by
    rw [hvalue, wordOfSupport_xor]
  constructor
  · intro shiftedIdentity
    have h := (shiftedIdentity.scale scalar⁻¹).translate mask
    convert h using 1
    funext s
    rw [hcoeff]
    have ht : (s ∆ mask) ∆ mask = s := by
      rw [symmDiff_assoc, symmDiff_self]
      simp
    rw [ht]
    simp [hscalar]
  · intro sourceIdentity
    have h := (sourceIdentity.translate mask).scale scalar
    convert h using 1
    funext s
    exact hcoeff s

/-- The same equivalence on two actual ordered boundaries. -/
theorem caiFuActualXorShift_matchgate_iff {n : ℕ}
    (source shifted : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (point : Fin n → Fin 2) (scalar : K) (hscalar : scalar ≠ 0)
    (hvalue : ∀ bits, shifted.sourceValue bits = scalar * source.sourceValue (binaryXor bits point)) :
    CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients shifted) ↔
      CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source) :=
  caiFuXorShift_matchgate_iff source.sourceValue shifted.sourceValue point scalar hscalar hvalue

/-- An even zero-vacuum actual source with arity at least three has
an actual even, nonzero-vacuum XOR translate. The construction uses
named left `EQᶜ₁`, `EQᶜ₂`, `EQᶜ₃`, and one supplied unit right EQ₂;
no left EQ₄ is required. -/
theorem caiFuActualEvenMatchgate_normalize_of_namedEQcTwo
    [CharZero K]
    (pin : CaiFuZeroPinResource palette)
    (binary : CaiFuEvenParityGateResource palette 1)
    (ternary : CaiFuEvenParityGateResource palette 2)
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (hright : ∀ u v : Fin 2, rightEq.sourceValue ![u,v] =
      if u = v then 1 else 0)
    (n : ℕ) (hn : 0 < n)
    (source : PaletteFormalBoundary palette
      (fun _ : Fin (n + 2) => false))
    (nonzero : ∃ bits, source.sourceValue bits ≠ 0)
    (vacuumZero : source.sourceValue (fun _ => 0) = 0)
    (even : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients source))
    (outside : ¬ CaiFuMatchgateIdentities
      (caiFuActualMatchgateCoefficients source)) :
    ∃ (point : Fin (n + 2) → Fin 2) (scalar : K)
      (normalized : PaletteFormalBoundary palette
        (fun _ : Fin (n + 2) => false)),
      source.sourceValue point ≠ 0 ∧ scalar ≠ 0 ∧
      (∀ bits, normalized.sourceValue bits =
        scalar * source.sourceValue (binaryXor bits point)) ∧
      normalized.sourceValue (fun _ => 0) ≠ 0 ∧
      CaiFuCoefficientEvenParity
        (caiFuActualMatchgateCoefficients normalized) ∧
      ¬ CaiFuMatchgateIdentities
        (caiFuActualMatchgateCoefficients normalized) := by
  have evenBits (bits : Fin (n + 2) → Fin 2)
      (present : source.sourceValue bits ≠ 0) :
      booleanHammingWeight bits % 2 = 0 := by
    by_contra odd
    have hodd : booleanHammingWeight bits % 2 = 1 := by omega
    exact present (even.actual_even_bits source bits hodd)
  obtain ⟨point, scalar, normalized, hpoint, _, hscalar,
    hvalue, hvacuum⟩ :=
      caiFuActual_zeroVacuum_evenPointNormalize palette pin binary ternary
        (binary.actualEqualityCaps rightEq hright)
        n hn source nonzero vacuumZero evenBits
  have pointEven := evenBits point hpoint
  have normalizedEven (s : Finset (Fin (n + 2)))
      (odd : Odd s.card) :
      caiFuActualMatchgateCoefficients normalized s = 0 := by
    change normalized.sourceValue (binaryWordOfSupport s) = 0
    rw [hvalue]
    have hweight : booleanHammingWeight (binaryWordOfSupport s) % 2 = 1 := by
      rw [caiFuHammingWeight_eq_binaryOneCount,
        binaryOneCount_wordOfSupport]
      exact Nat.odd_iff.mp odd
    have htotal := binaryOneCount_xor_mod_two
      (binaryWordOfSupport s) point
    simp only [← caiFuHammingWeight_eq_binaryOneCount] at htotal
    have hodd : booleanHammingWeight
        (binaryXor (binaryWordOfSupport s) point) % 2 = 1 := by
      omega
    have hzero := even.actual_even_bits source
      (binaryXor (binaryWordOfSupport s) point) hodd
    rw [hzero, mul_zero]
  refine ⟨point, scalar, normalized, hpoint, hscalar, hvalue,
    hvacuum, normalizedEven, ?_⟩
  intro hmatch
  exact outside ((caiFuActualXorShift_matchgate_iff
    source normalized point scalar hscalar hvalue).mp hmatch)

end SymPlGH.Bridge
