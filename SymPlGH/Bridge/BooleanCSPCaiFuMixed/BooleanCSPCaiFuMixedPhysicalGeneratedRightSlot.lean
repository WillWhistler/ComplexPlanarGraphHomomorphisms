module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSharedBoundPhysicalSource

/-!
# The generated right-row slot in the public mixed source

The physical elimination trace uses the common bounded-copy palette.
Its source bytes and exceptional occurrence count agree with the
checked mixed CSP writer. We instantiate the generic physical-to-writer
permutation at that source, including a fixed local permutation from
physical gadget order to the witness constraint order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- The actual all-negative gadget can be reused at the shared source
bound, with its exact ternary table. -/
theorem caiFuMixedSharedActual_sourceValue
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let actualWide := actual.widenCaiFuCopyBound hle
    ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports := by
  dsimp only
  intro ports
  rw [PaletteFormalBoundary.widenCaiFuCopyBound_sourceValue]
  exact htable ports

/-- After the fixed physical-to-writer row permutation, every generated
right row occupies the exact occurrence-major slot of the public mixed
numeric writer. The original source may repeat exceptional constraints;
the occurrence ordinal, rather than the constraint value, names the row. -/
theorem caiFuMixedPhysical_generatedRightSlot
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (gadgetBound : ℕ)
    (actual : PaletteFormalBoundary
      (caiFuBoundedCopyPalette P.palette.right gadgetBound)
      (fun _ : Fin 3 => false))
    (scalar : P.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports) :
    let extended := (caiFuMixedExtendedSourceCastProgram P table).run input
    let bound := caiFuForwardCopySharedBound
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let Q := caiFuBoundedCopyPresentation P bound
    let source := caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound
    let hle := caiFuForwardCopySharedBound_gadget_le
      (P.extend [] [caiFuActualTernarySignature table])
      extended gadgetBound
    let actualWide : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false) :=
        actual.widenCaiFuCopyBound hle
    let htableWide : ∀ ports : Fin 3 → Fin 2,
      actualWide.sourceValue ports = scalar * table ports :=
        caiFuMixedSharedActual_sourceValue P table input
          gadgetBound actual scalar htable
    let family := caiFuActualTernaryPhysicalFamily
      Q table actualWide scalar hscalar htableWide
    let host := canonicalExtendedHost Q []
      [caiFuActualTernarySignature table] source
    let roster := actualOriginConstraintProdEquiv Q table actualWide
      scalar hscalar htableWide host
    let selected := caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    ∀ origin : CanonicalTrueInsertedOrigin Q
      [caiFuActualTernarySignature table] source family,
      (actualCanonicalFinalRightPerm Q table actualWide scalar hscalar
        htableWide source
        (canonicalFinalRightRowEquiv Q
          [caiFuActualTernarySignature table] source family
          (.inr origin))).val =
        caiFuMixedOrdinaryRightCount P input.val.1 +
          (actualWide.openCSPRightSlot selected
            (Fin.cast (caiFuMixedForwardCopyShared_selectedCount
              P table input gadgetBound) origin.1.ordinal)
            (roster origin).2).val := by
  dsimp only
  intro origin
  have hcount := caiFuMixedForwardCopyShared_selectedCount
    P table input gadgetBound
  have hordinary := caiFuMixedForwardCopyShared_ordinaryCount
    P table input gadgetBound
  have hslot := actualCanonicalFinalRightPerm_inserted_openCSPSlot
    (caiFuBoundedCopyPresentation P
      (caiFuForwardCopySharedBound
        (P.extend [] [caiFuActualTernarySignature table])
        ((caiFuMixedExtendedSourceCastProgram P table).run input)
        gadgetBound))
    table
    (actual.widenCaiFuCopyBound
      (caiFuForwardCopySharedBound_gadget_le
        (P.extend [] [caiFuActualTernarySignature table])
        ((caiFuMixedExtendedSourceCastProgram P table).run input)
        gadgetBound))
    scalar hscalar
    (caiFuMixedSharedActual_sourceValue P table input
      gadgetBound actual scalar htable)
    (caiFuMixedForwardCopySharedPlaneInput P table input
      gadgetBound)
    (caiFuMixedRawSelectedCode P table
      ((caiFuMixedPlanarSourceCheckedProgram P table).run input))
    hcount origin
  rw [hordinary] at hslot
  exact hslot

end SymPlGH.Bridge
