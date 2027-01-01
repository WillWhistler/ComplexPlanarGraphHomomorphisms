module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualSelectedBitFlip

/-!
# Odd matchgate source normalization through one actual bit flip

An odd minimum-support coefficient gives a scaled left binary
disequality. Applying it to one occupied source port, then returning
the output through the supplied unit right equality, changes the
source to even parity. The even normalizer completes the zero-vacuum
case. No left EQ₄ enters this construction.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.GHStatement
open SymPlGH.Core.CaiFu

variable {K : Type} [Field K] [CharZero K] {palette : Palette K 2}

private theorem singleMask_weight (n : ℕ) (slot : Fin (n + 2)) :
    booleanHammingWeight (caiFuSinglePortMask n slot) = 1 := by
  have hmask : caiFuSinglePortMask n slot = binaryWordOfSupport {slot} := by
    funext i
    simp [caiFuSinglePortMask, binaryWordOfSupport]
  rw [hmask, caiFuHammingWeight_eq_binaryOneCount,
    binaryOneCount_wordOfSupport]
  simp

private theorem binaryXor_cancel_right (n : ℕ)
    (x y : Fin n → Fin 2) :
    binaryXor (binaryXor x y) y = x :=
  SymPlGH.GHStatement.binaryXor_right_self ..

private theorem emptyWord (n : ℕ) :
    binaryWordOfSupport (∅ : Finset (Fin n)) = (fun _ => 0) := by
  funext i
  simp [binaryWordOfSupport]

/-- The odd branch of Cai–Fu Lemma 2.36, specialized to the
nonmatchgate source needed by Theorem 5.2. The returned boundary is
actual, ordered, all-right, even, and has a nonzero vacuum. Its
gadget uses named left `EQᶜ₁`/`EQᶜ₂`/`EQᶜ₃` and one supplied unit
right equality boundary, with no left EQ₄. -/
theorem caiFuActualOddMatchgate_normalize_of_namedEQcTwo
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
    (odd : ∀ bits, source.sourceValue bits ≠ 0 →
      booleanHammingWeight bits % 2 = 1)
    (outside : ¬ CaiFuMatchgateIdentities
      (caiFuActualMatchgateCoefficients source)) :
    ∃ normalized : PaletteFormalBoundary palette
        (fun _ : Fin (n + 2) => false),
      CaiFuCoefficientEvenParity
        (caiFuActualMatchgateCoefficients normalized) ∧
      caiFuActualMatchgateCoefficients normalized ∅ ≠ 0 ∧
      ¬ CaiFuMatchgateIdentities
        (caiFuActualMatchgateCoefficients normalized) := by
  have vacuumZero : source.sourceValue (fun _ => 0) = 0 := by
    by_contra hne
    have hodd := odd (fun _ => 0) hne
    simp [booleanHammingWeight] at hodd
  obtain ⟨point, diseq, hpoint, hdiseq⟩ :=
    caiFuActual_zeroVacuum_oddSupport_disequality palette pin binary ternary
      (n + 2) source nonzero vacuumZero odd
  have hpositive : 0 < booleanHammingWeight point := by
    have hodd := odd point hpoint
    omega
  have hcard : (binaryOneSupport point).card = booleanHammingWeight point := by
    rw [binaryOneSupport_card, ← caiFuHammingWeight_eq_binaryOneCount]
  obtain ⟨slot, hslot⟩ : (binaryOneSupport point).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; exact hpositive)
  have hslotOne : point slot = 1 := by
    simpa [binaryOneSupport] using hslot
  let mask := caiFuSinglePortMask n slot
  let first := caiFuActualSelectedBitFlip n slot source diseq rightEq
  have hscalar : source.sourceValue point ≠ 0 := hpoint
  have hfirstValue (bits : Fin (n + 2) → Fin 2) :
      first.sourceValue bits =
        source.sourceValue point * source.sourceValue (binaryXor bits mask) :=
    caiFuActualSelectedBitFlip_value n slot source diseq rightEq
      (source.sourceValue point) hdiseq hright bits
  have hmaskWeight : booleanHammingWeight mask = 1 :=
    singleMask_weight n slot
  have hfirstEvenBits (bits : Fin (n + 2) → Fin 2)
      (present : first.sourceValue bits ≠ 0) :
      booleanHammingWeight bits % 2 = 0 := by
    have hsource : source.sourceValue (binaryXor bits mask) ≠ 0 := by
      intro hzero
      exact present (by rw [hfirstValue, hzero, mul_zero])
    have hodd := odd _ hsource
    have hsum := binaryOneCount_xor_mod_two bits mask
    simp only [← caiFuHammingWeight_eq_binaryOneCount] at hsum
    omega
  have hfirstEven : CaiFuCoefficientEvenParity
      (caiFuActualMatchgateCoefficients first) := by
    intro support hsodd
    change first.sourceValue (binaryWordOfSupport support) = 0
    by_contra hne
    have hweight := hfirstEvenBits _ hne
    rw [caiFuHammingWeight_eq_binaryOneCount,
      binaryOneCount_wordOfSupport] at hweight
    exact Nat.not_even_iff_odd.mpr hsodd (Nat.even_iff.mpr hweight)
  have hfirstOutside : ¬ CaiFuMatchgateIdentities
      (caiFuActualMatchgateCoefficients first) := by
    intro hmatch
    exact outside ((caiFuActualXorShift_matchgate_iff
      source first mask (source.sourceValue point)
      hscalar hfirstValue).mp hmatch)
  by_cases hvacuum : first.sourceValue (fun _ => 0) = 0
  · have hfirstSupport : ∃ bits, first.sourceValue bits ≠ 0 := by
      refine ⟨binaryXor point mask, ?_⟩
      rw [hfirstValue, binaryXor_cancel_right]
      exact mul_ne_zero hpoint hpoint
    obtain ⟨_, _, normalized, _, _, _, hnormalizedVacuum,
      hnormalizedEven, hnormalizedOutside⟩ :=
      caiFuActualEvenMatchgate_normalize_of_namedEQcTwo
        pin binary ternary rightEq hright n hn first hfirstSupport
        hvacuum hfirstEven hfirstOutside
    refine ⟨normalized, hnormalizedEven, ?_, hnormalizedOutside⟩
    change normalized.sourceValue (binaryWordOfSupport ∅) ≠ 0
    rw [emptyWord]
    exact hnormalizedVacuum
  · exact ⟨first, hfirstEven,
      by change first.sourceValue (binaryWordOfSupport ∅) ≠ 0
         rw [emptyWord]
         exact hvacuum,
      hfirstOutside⟩

end SymPlGH.Bridge
