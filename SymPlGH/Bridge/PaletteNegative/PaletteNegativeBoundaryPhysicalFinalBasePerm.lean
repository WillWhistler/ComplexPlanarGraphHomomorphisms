module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalRightPerm
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalBaseRank

/-!
# The physical-to-writer row permutation fixes ordinary rows

The final right shore has an unchanged ordinary prefix. Its fixed
permutation only changes local gadget row order in the generated suffix.
This module states the prefix property at the actual typed final-row
equivalence, so source adapters can rewrite numeric row lookups.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The final right permutation fixes every base right row. -/
theorem actualCanonicalFinalRightPerm_base
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (index : CanonicalBaseRightIndex Q
      [caiFuActualTernarySignature table] source) :
    let family := caiFuActualTernaryPhysicalFamily
      Q table actual scalar hscalar htable
    actualCanonicalFinalRightPerm Q table actual scalar hscalar
      htable source
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inl index)) =
      canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inl index) := by
  dsimp only
  let family := caiFuActualTernaryPhysicalFamily
    Q table actual scalar hscalar htable
  let ordinaryCount := Fintype.card (CanonicalBaseRightIndex Q
    [caiFuActualTernarySignature table] source)
  let occurrenceCount := foreignVertexCount Q.palette
    (canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source).code
  let baseSlot : Fin ordinaryCount :=
    (Fintype.orderIsoFinOfCardEq
      (CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source) rfl).symm index
  have hrank :
      (canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inl index)).val = baseSlot.val := by
    rw [canonicalFinalRightRowEquiv_base_rank]
    change Nat.card {prior : CanonicalBaseRightIndex Q
      [caiFuActualTernarySignature table] source // prior < index} = _
    rw [Nat.card_eq_fintype_card,
      finiteLinearOrder_earlier_card]
  let hlength := actualCanonicalFinalRight_length Q table actual
    scalar hscalar htable source
  have htyped :
      (Fin.castOrderIso hlength)
        (canonicalFinalRightRowEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inl index)) = Fin.castAdd _ baseSlot := by
    apply Fin.ext
    simpa only [Fin.castOrderIso_apply, Fin.val_cast,
      Fin.val_castAdd] using hrank
  have hback :
      (Fin.castOrderIso hlength.symm)
        (Fin.castAdd _ baseSlot) =
      canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inl index) := by
    apply Fin.ext
    simpa only [Fin.castOrderIso_apply, Fin.val_cast,
      Fin.val_castAdd] using hrank.symm
  change (Fin.castOrderIso hlength.symm)
    (actual.physicalToWriterRightRows ordinaryCount occurrenceCount
      ((Fin.castOrderIso hlength)
        (canonicalFinalRightRowEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inl index)))) = _
  rw [htyped, PaletteFormalBoundary.physicalToWriterRightRows_ordinary,
    hback]

end SymPlGH.Bridge
