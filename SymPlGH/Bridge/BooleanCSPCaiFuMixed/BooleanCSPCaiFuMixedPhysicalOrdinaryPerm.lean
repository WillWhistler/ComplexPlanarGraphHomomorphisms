module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalGeneratedRightSlot
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedOrdinaryRowReadout
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalFinalBasePerm

/-!
# Ordinary mixed rows through the final physical row permutation

The generated-row permutation fixes the ordinary prefix. Combined
with the exact source occurrence filter rank, the checked mixed
numeric writer prints the original ordered ordinary constraint at
the permuted final physical row address.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- For a constraint `occ` with an ordinary right label, there is a base right index at `occ` whose
    final row is fixed by the right permutation and whose constraint in the checked code is the
    constraint `occ` of the input. -/
theorem caiFuMixedPhysical_ordinaryRightAt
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
      actual.sourceValue ports = scalar * table ports)
    (occ : Fin input.val.1.constraints.length)
    (hordinary : (input.val.1.constraintAt occ).label <
      P.palette.right.length) :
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
    ∃ index : CanonicalBaseRightIndex Q
        [caiFuActualTernarySignature table] source,
      index.1.val = occ.val ∧
      let row := canonicalFinalRightRowEquiv Q
        [caiFuActualTernarySignature table] source family
        (.inl index)
      let perm := actualCanonicalFinalRightPerm Q table actualWide
        scalar hscalar htableWide source
      perm row = row ∧
        (caiFuMixedRawCheckedCode P table
          ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
          actualWide.toOpenCSPWitness).val.constraints[(perm row).val]? =
          some (input.val.1.constraintAt occ) := by
  dsimp only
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
  have hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label := by
    simpa only [source,
      caiFuMixedForwardCopySharedPlaneInput_val] using
        caiFuMixedForwardCopy_rightLabels P table input
  obtain ⟨index, hindex, hread⟩ :=
    caiFuMixedOrdinary_physicalNumericRow P Q table
      (caiFuActualTernarySignature table) input source
      hlabels (by rfl)
      (caiFuMixed_constraint_label_lt_succ P table input)
      family actualWide.toOpenCSPWitness occ hordinary
  refine ⟨index, hindex, ?_⟩
  have hfixed := actualCanonicalFinalRightPerm_base Q table
    actualWide scalar hscalar htableWide source index
  refine ⟨hfixed, ?_⟩
  rw [hfixed]
  exact hread

end SymPlGH.Bridge
