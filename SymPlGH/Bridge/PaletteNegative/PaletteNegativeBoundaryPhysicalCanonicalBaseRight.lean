module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalBaseRightRows
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedForeignCount

/-!
# Original ordinary right rows as physical base vertices

The canonical physical host puts all left rows first and then the
right rows at their original source indices. An original right row
whose label belongs to the base palette is therefore a persistent
`PhysicalBaseVertex`. This file exposes its exact source index,
label, and arity for the final mixed-row permutation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

variable {d : ℕ} (P : Presentation d)
  (newRight : List (Statement.Signature P.K d))

/-- An ordinary source right row is a base-palette physical vertex
at its literal original right-row index. -/
noncomputable def canonicalBaseRightVertex
    (input : PlaneInput (P.extend [] newRight))
    (index : Fin input.val.right.length)
    (hbase : (input.val.right.get index).label < P.palette.right.length) :
    PhysicalBaseVertex P [] newRight
      (canonicalExtendedHost P [] newRight input) := by
  refine ⟨Fin.natAdd input.val.left.length index, ?_⟩
  change ¬ IsForeignLabel P.palette
    (closedVertexLabel input.val (Fin.natAdd input.val.left.length index))
  rw [closedVertexLabel_right]
  change ¬ P.palette.right.length ≤
    (input.val.right.get index).label
  omega

/-- The physical vertex retains the source's actual right label. -/
theorem canonicalBaseRightVertex_label
    (input : PlaneInput (P.extend [] newRight))
    (index : Fin input.val.right.length)
    (hbase : (input.val.right.get index).label < P.palette.right.length) :
    (canonicalExtendedHost P [] newRight input).code.signatureCode
      (canonicalBaseRightVertex P newRight input index hbase).1 =
        (true, (input.val.right.get index).label) := by
  change closedVertexLabel input.val
      (Fin.natAdd input.val.left.length index) = _
  exact closedVertexLabel_right input.val index

/-- Its physical arity is precisely the number of source right-row
ports, including nullary rows. -/
theorem canonicalBaseRightVertex_arity
    (input : PlaneInput (P.extend [] newRight))
    (index : Fin input.val.right.length)
    (hbase : (input.val.right.get index).label < P.palette.right.length) :
    (canonicalExtendedHost P [] newRight input).code.shape.arity
      (canonicalBaseRightVertex P newRight input index hbase).1 =
        (input.val.right.get index).ports.length := by
  change closedVertexArity input.val
    (Fin.natAdd input.val.left.length index) = _
  simp [closedVertexArity]

/-- The final recovered ordinary right row keeps its original label.
This readout uses the actual cumulative elimination, not a surrogate
row list. -/
theorem canonicalBaseRightVertex_final_label
    (family : FixedPaletteSubstitution P [] newRight)
    (input : PlaneInput (P.extend [] newRight))
    (index : Fin input.val.right.length)
    (hbase : (input.val.right.get index).label < P.palette.right.length) :
    let host := canonicalExtendedHost P [] newRight input
    let old := canonicalBaseRightVertex P newRight input index hbase
    let hside : (host.code.signatureCode old.1).1 = true :=
      congrArg Prod.fst
        (canonicalBaseRightVertex_label P newRight input index hbase)
    ((((eliminateForeignLabels P [] newRight family host).final
      ).recoveredInput P).val.right.get
        (old.finalRecoveredRightIndex P [] newRight family host hside)).label =
      (input.val.right.get index).label := by
  dsimp only
  rw [PhysicalBaseVertex.finalRecoveredRightRow_label]
  exact congrArg Prod.snd
    (canonicalBaseRightVertex_label P newRight input index hbase)

/-- The same row keeps its exact ordered port count, including zero. -/
theorem canonicalBaseRightVertex_final_ports_length
    (family : FixedPaletteSubstitution P [] newRight)
    (input : PlaneInput (P.extend [] newRight))
    (index : Fin input.val.right.length)
    (hbase : (input.val.right.get index).label < P.palette.right.length) :
    let host := canonicalExtendedHost P [] newRight input
    let old := canonicalBaseRightVertex P newRight input index hbase
    let hside : (host.code.signatureCode old.1).1 = true :=
      congrArg Prod.fst
        (canonicalBaseRightVertex_label P newRight input index hbase)
    ((((eliminateForeignLabels P [] newRight family host).final
      ).recoveredInput P).val.right.get
        (old.finalRecoveredRightIndex P [] newRight family host hside)).ports.length =
      (input.val.right.get index).ports.length := by
  dsimp only
  rw [PhysicalBaseVertex.finalRecoveredRightRow_ports_length]
  exact canonicalBaseRightVertex_arity P newRight input index hbase

/-- A base-language occurrence of the public mixed CSP has the same
literal right-row index and label in any matching physical source.
This is the source-facing input to `canonicalBaseRightVertex`. -/
theorem caiFuMixedOrdinary_sourceRightIndex
    (P Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsig : Statement.Signature Q.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (source : PlaneInput (Q.extend [] [hsig]))
    (hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label)
    (occ : Fin input.val.1.constraints.length) :
    ∃ index : Fin source.val.right.length,
      index.val = occ.val ∧
      (source.val.right.get index).label =
        (input.val.1.constraintAt occ).label := by
  have hlength : source.val.right.length =
      input.val.1.constraints.length := by
    have h := congrArg List.length hlabels
    simpa only [List.length_map] using h
  let index : Fin source.val.right.length := Fin.cast hlength.symm occ
  refine ⟨index, rfl, ?_⟩
  have h := congrArg (fun labels : List ℕ => labels[occ.val]?) hlabels
  have hleft : occ.val < source.val.right.length := by
    simpa only [hlength] using occ.isLt
  simpa [index, List.getElem?_eq_getElem hleft,
    RawInstance.constraintAt, Encoding.Table.entry,
    Encoding.Table.boundedEntry] using h

end SymPlGH.Bridge
