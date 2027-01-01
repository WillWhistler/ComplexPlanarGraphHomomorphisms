module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualArityReduction
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTerminalSymmetricNonproduct
public import SymPlGH.Problem.Binary.BinaryMatchgateIdentityParity

/-!
# Fixed parity implies matchgate identities below arity four

A nonzero coefficient supplies a translation to nonzero vacuum.
Fixed parity becomes even parity, so the verified small Pfaffian
chart applies. Translating the ordered identities back recovers the
original table, including zero-vacuum and odd signatures.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement
open scoped symmDiff

private theorem card_symmDiff_mod_two {n : ℕ} (a b : Finset (Fin n)) :
    (a ∆ b).card % 2 = (a.card + b.card) % 2 := by
  let x := binaryWordOfSupport a
  let y := binaryWordOfSupport b
  have support : binaryOneSupport (binaryXor x y) = a ∆ b := by
    rw [binaryOneSupport_xor]
    simp [x, y]
  have weight := binaryOneCount_xor_mod_two x y
  rw [← binaryOneSupport_card (binaryXor x y), support] at weight
  simpa only [x, y, binaryOneCount_wordOfSupport] using weight

/-- With fixed support parity, every table of arity at most three
satisfies the ordered matchgate identities. -/
theorem caiFuMatchgateIdentities_of_smallFixedParity
    {K : Type} [Field K] [CharZero K] {n : ℕ}
    (table : Finset (Fin n) → K) (small : n ≤ 3) (parity : Fin 2)
    (supported : ∀ s, s.card % 2 ≠ parity.val → table s = 0) :
    CaiFuMatchgateIdentities table := by
  classical
  by_cases hit : ∃ s, table s ≠ 0
  · obtain ⟨mask, live⟩ := hit
    have weight : mask.card % 2 = parity.val := by
      by_contra wrong
      exact live (supported _ wrong)
    let g (s : Finset (Fin n)) := table (s ∆ mask)
    have even : CaiFuCoefficientEvenParity g := by
      intro s odd
      change table (s ∆ mask) = 0
      apply supported
      rw [card_symmDiff_mod_two, Nat.add_mod, Nat.odd_iff.mp odd, weight]
      have bound := parity.isLt
      omega
    have empty : (∅ : Finset (Fin n)) ∆ mask = mask := by
      ext i
      simp [Finset.mem_symmDiff]
    have vacuum : g ∅ ≠ 0 := by simpa only [g, empty] using live
    have translated := (even.matchgate_of_arity_le_three small vacuum).translate mask
    have restore : (fun support => g (support ∆ mask)) = table := by
      funext s
      simp [g]
    rwa [restore] at translated
  · have zero (s : Finset (Fin n)) : table s = 0 := by
      by_contra live
      exact hit ⟨s, live⟩
    intro a b
    simp [zero]

/-- An actual parity nonmatchgate has at least four ports. -/
theorem caiFuActualParityNonmatchgate_arity_ge_four
    (P : SymPlGH.Statement.Presentation 2) {n : ℕ}
    (source : PaletteFormalBoundary P.palette (fun _ : Fin n => false))
    (parity : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) ∨
      (∀ word, source.sourceValue word ≠ 0 → booleanHammingWeight word % 2 = 1))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) : 4 ≤ n := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  by_contra arity
  have small : n ≤ 3 := by omega
  apply outside
  rcases parity with even | odd
  · apply caiFuMatchgateIdentities_of_smallFixedParity _ small 0
    intro support different
    apply even support
    apply Nat.odd_iff.mpr
    change support.card % 2 ≠ 0 at different
    omega
  · apply caiFuMatchgateIdentities_of_smallFixedParity _ small 1
    intro support different
    by_contra nonzero
    have weight := odd (binaryWordOfSupport support) nonzero
    rw [caiFuHammingWeight_eq_binaryOneCount, binaryOneCount_wordOfSupport] at weight
    exact different weight

end SymPlGH.Bridge
