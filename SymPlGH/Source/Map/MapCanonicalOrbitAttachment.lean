module

public import SymPlGH.Source.Map.MapCanonicalOrbitRows
public import SymPlGH.Diagram.Encoding

/-!
# Canonical vertex attachments from orbit minima

The closed shape's vertex index is the position of its rotation-orbit
minimum in the canonical seed list. Thus the raw attachment entry is
twice that physically searchable position.
-/

@[expose] public section

namespace SymPlGH.Source

open SymPlGH.Diagram
open SymPlGH.Algorithm.Pfaffian

/-- The index of an element is preserved by mapping with an injective function. -/
theorem idxOf_map_injective
    {α β : Type} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f)
    (row : List α) (target : α) :
    (row.map f).idxOf (f target) = row.idxOf target := by
  induction row with
  | nil => simp
  | cons head tail ih =>
      by_cases h : head = target
      · subst target
        simp
      · have hne : f head ≠ f target := fun heq => h (hf heq)
        simp [h, hne, ih]

/-- In the canonical ordered presentation of a map, the attachment code of a dart is twice the
    position of its rotation orbit's identifier in the list of canonical orbit seeds. -/
theorem MapCode.canonical_ordered_attachment_code
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    RawShapeCode.attachmentCode
        ((code.canonicalOrderedRowsCertificate hwell).toPresentation.toShapeCode.attach dart) =
      2 * (canonicalOrbitSeeds (code.rotationPermutation hwell)).idxOf
        (permutationOrbitId (code.rotationPermutation hwell) dart) := by
  let certificate := code.canonicalOrderedRowsCertificate hwell
  let presentation := certificate.toPresentation
  let slot := presentation.flagEquiv.symm dart
  let vertex := slot.1
  have hflag : presentation.flagEquiv slot = dart :=
    presentation.flagEquiv.apply_symm_apply dart
  have hroot :
      permutationOrbitId (code.rotationPermutation hwell) dart =
        (canonicalOrbitSeeds (code.rotationPermutation hwell)).get
          (vertex.cast (List.length_map
            (as := canonicalOrbitSeeds (code.rotationPermutation hwell))
            (MapCode.orbitPortList
              (code.rotationPermutation hwell).symm))) := by
    rw [← hflag]
    exact canonicalOrbitRows_get_root
      (code.rotationPermutation hwell) vertex _
        (List.get_mem _ _)
  have hindex := List.get_idxOf (canonicalOrbitSeeds_nodup
    (code.rotationPermutation hwell))
      (vertex.cast (List.length_map
        (as := canonicalOrbitSeeds (code.rotationPermutation hwell))
        (MapCode.orbitPortList
          (code.rotationPermutation hwell).symm)))
  change 2 * vertex.val = _
  rw [hroot, hindex]
  simp [Fin.cast]

end SymPlGH.Source
