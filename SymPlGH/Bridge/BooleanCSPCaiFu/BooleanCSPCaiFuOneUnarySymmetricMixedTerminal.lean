module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuOneUnaryHighArityBinary
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSymmetricMixedTerminal

/-!
# The one-unary Cai–Fu symmetric mixed terminal

The physical one-unary high-arity result produces an actual
non-product binary. Lemma 3.3 turns it into an actual symmetric
non-product ternary. The checked physical mixed-source printer then
eliminates that one ternary while retaining every original right
symbol and its ordered planar incidence scope. Thus no separately
named unary powers enter the encoded mixed query.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Reduction.Exact

/-- Any actual non-product binary over the bounded-copy palette
supplies the exact symmetric mixed CSP terminal over that palette. -/
theorem caiFuBoundedCopy_binaryQuery_to_symmetricMixedTerminal
    (P : Presentation 2)
    (hbinary : CaiFuActualNonproductBinaryQuery
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4))) :
    CaiFuSymmetricMixedTerminal
      (P.withPalette (caiFuBoundedCopyPalette P.palette.right 4)) := by
  let Q := P.withPalette
    (caiFuBoundedCopyPalette P.palette.right 4)
  obtain ⟨matrix, hmem, hsym, hnotMatrix, _⟩ :=
    caiFuActualNonproductBinaryQuery_to_symmetricTernary
      Q (caiFuBoundedCopyTernaryResource
        P.palette.right 4 (by decide)) hbinary
  have hrange : (caiFuBinaryTernarySignature matrix).table ∈
      Set.range (PaletteFormalBoundary.sourceValue
        (first := Q.palette)
        (colour := fun _ : Fin 3 => false)) := by
    rw [PaletteFormalBoundary.range_sourceValue]
    exact hmem
  obtain ⟨gadget, hgadget⟩ := hrange
  let g := (caiFuBinaryTernarySignature matrix).table
  have htable : ∀ bits, gadget.sourceValue bits =
      (1 : Q.K) * g bits := by
    intro bits
    simpa only [one_mul] using congrFun hgadget bits
  let printer := caiFuMixedPhysicalPlanarPrinter Q g gadget
    1 (by norm_num) htable
  let wide := gadget.widenCaiFuCopyBound (Nat.le_refl 4)
  have hvalue : ∀ bits, wide.toOpenCSPWitness.value bits =
      (1 : Q.K) * g bits := by
    intro bits
    rw [wide.toOpenCSPWitness_value_eq_sourceValue]
    change gadget.sourceValue bits = _
    exact htable bits
  refine ⟨g, hsym, ?_, ?_⟩
  · intro hproduct
    exact hnotMatrix
      ((caiFuBinaryTernary_oneTable_productType_iff
        Q matrix).mp hproduct)
  · exact ⟨caiFuMixedPlanarStructuredFiniteQuery
      Q g wide.toOpenCSPWitness 1 (by norm_num)
      hvalue printer⟩

end SymPlGH.Bridge
