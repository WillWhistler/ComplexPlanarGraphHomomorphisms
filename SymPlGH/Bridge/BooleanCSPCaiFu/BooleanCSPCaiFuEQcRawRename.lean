module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuUniformEQcRawSource
public import SymPlGH.Bridge.RawCodeRightMajorNormalization

/-!
# Edge-name invariance of unrestricted parity Holant

The raw Cai–Fu source assigns parity semantics by each left row's
ordered ports. An edge permutation only changes their names. This
lemma lets the costed right-major incidence adapter use the same
unrestricted source value.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

variable {F : Type} [Field F]

/-- A physical edge permutation preserves unrestricted parity-source
validity, including both complete-incidence and plane certificates. -/
noncomputable def CaiFuEQcRawSource.renameEdges
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    CaiFuEQcRawSource right := by
  let code := input.val
  have hcomplete := rawCodeComplete_renameEdges code
    input.property.leftOnce input.property.rightOnce rename
  refine ⟨code.renameEdges rename, ?_⟩
  refine {
    rightValid := ?_
    leftOnce := hcomplete.1
    rightOnce := hcomplete.2
    plane := isPlane_renameEdges code rename input.property.plane }
  intro row hrow
  change row ∈ code.right.map (Row.mapEdges rename) at hrow
  obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
  exact (Row.valid_mapEdges _ _ _).2
    (input.property.rightValid old hold)

/-- Degree labelling commutes with any edge-name permutation because
the ordered ports and their count are unchanged. -/
theorem caiFuLeftArityRelabel_renameEdges
    (code : RawCode)
    (rename : Equiv.Perm (Fin code.edgeCount)) :
    caiFuLeftArityRelabel (code.renameEdges rename) =
      (caiFuLeftArityRelabel code).renameEdges rename := by
  cases code with
  | mk edgeCount left right =>
      simp [caiFuLeftArityRelabel, RawCode.mapRowLabels,
        RawCode.renameEdges, Row.mapEdges, Row.mapLabel,
        List.map_map, Function.comp_def]
      constructor <;> intro row _ port _ <;> rfl

/-- Edge-name permutations preserve the exact unrestricted parity
Holant value for every complete planar raw source. -/
theorem caiFuEQcRawValue_renameEdges
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right)
    (rename : Equiv.Perm (Fin input.val.edgeCount)) :
    caiFuEQcRawValue right (input.renameEdges right rename) =
      caiFuEQcRawValue right input := by
  calc
    caiFuEQcRawValue right (input.renameEdges right rename) =
        holant (caiFuBoundedEQcPalette right input.val.edgeCount)
          (caiFuLeftArityRelabel
            (input.val.renameEdges rename)) :=
      caiFuEQcRawValue_eq_boundedHolant right
        (input.renameEdges right rename)
    _ = holant
        (caiFuBoundedEQcPalette right input.val.edgeCount)
        ((caiFuLeftArityRelabel input.val).renameEdges rename) := by
      rw [caiFuLeftArityRelabel_renameEdges]
    _ = holant
        (caiFuBoundedEQcPalette right input.val.edgeCount)
        (caiFuLeftArityRelabel input.val) := by
      exact holant_renameEdges
        (caiFuBoundedEQcPalette right input.val.edgeCount)
        (caiFuLeftArityRelabel input.val) rename
    _ = caiFuEQcRawValue right input :=
      (caiFuEQcRawValue_eq_boundedHolant right input).symm

end SymPlGH.Bridge
