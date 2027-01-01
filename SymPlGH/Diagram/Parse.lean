module

public import SymPlGH.Diagram.Encoding
public import SymPlGH.Encoding.Table

/-!
# Validated parsing of raw half-edge tables

Parsing has two explicit stages. `RawShapeCode.TablesWellSized` supplies the
proofs needed to turn natural-number lists into the dependent finite tables
of `ShapeCode`. The already-decidable `ShapeCode.WellFormed` predicate then
checks involution, fixed-point-freeness, attachment completeness, and ordered
port uniqueness.

No existential search or classical choice constructs the parsed diagram.
-/

@[expose] public section

namespace SymPlGH.Diagram.RawShapeCode

open SymPlGH.Diagram

/-- Decode one attachment table entry after the first validation stage. -/
def decodedAttachment (code : RawShapeCode)
    (hsize : code.TablesWellSized) (flag : Fin code.flag_count) :
    Fin code.vertexCount ⊕ Fin code.boundaryCount :=
  let entry := Encoding.Table.entry code.attach hsize.attachLength flag
  if heven : entry % 2 = 0 then
    Sum.inl
      ⟨entry / 2, by
        have hbounds :=
          hsize.attachBounds entry
            (Encoding.Table.entry_mem code.attach hsize.attachLength flag)
        rcases hbounds with hvertex | hboundary
        · exact hvertex.2
        · omega⟩
  else
    Sum.inr
      ⟨entry / 2, by
        have hbounds :=
          hsize.attachBounds entry
            (Encoding.Table.entry_mem code.attach hsize.attachLength flag)
        rcases hbounds with hvertex | hboundary
        · exact (heven hvertex.1).elim
        · exact hboundary.2⟩

/-- Decoding an attachment emitted by `ofShapeCode` recovers the original
typed attachment. -/
@[simp]
theorem decodedAttachment_ofShapeCode (code : ShapeCode)
    (hsize : (ofShapeCode code).TablesWellSized)
    (flag : Fin code.flag_count) :
    decodedAttachment (ofShapeCode code) hsize flag =
      code.attach flag := by
  unfold decodedAttachment
  cases hattachment : code.attach flag with
  | inl vertex =>
      simp [ofShapeCode, attachmentCode, hattachment,
        Encoding.Table.entry]
  | inr boundary =>
      simp [ofShapeCode, attachmentCode, hattachment,
        Encoding.Table.entry]
      apply Fin.ext
      change (2 * boundary.val + 1) / 2 = boundary.val
      omega

/-- The arity and port row selected at a vertex satisfy the row contract
checked by `TablesWellSized`. -/
theorem selectedPortRow_spec (code : RawShapeCode)
    (hsize : code.TablesWellSized) (vertex : Fin code.vertexCount) :
    let arity :=
      Encoding.Table.entry code.arity hsize.vertexTables.1 vertex
    let row :=
      Encoding.Table.entry code.portFlag hsize.vertexTables.2 vertex
    row.length = arity ∧
      ∀ flag ∈ row, flag < code.flag_count := by
  have hzipLength :
      (code.arity.zip code.portFlag).length = code.vertexCount := by
    simp [hsize.vertexTables.1, hsize.vertexTables.2]
  have hindex :
      vertex.val < (code.arity.zip code.portFlag).length := by
    omega
  have hselected :=
    hsize.portRows
      ((code.arity.zip code.portFlag)[vertex.val]'hindex)
      (List.getElem_mem hindex)
  simpa [Encoding.Table.entry, List.getElem_zip] using hselected

/-- The candidate dependent shape obtained from length- and bound-checked
raw tables. This operation does not assume the deeper shape invariants. -/
def toShapeCode (code : RawShapeCode)
    (hsize : code.TablesWellSized) : ShapeCode where
  flag_count := code.flag_count
  vertexCount := code.vertexCount
  boundaryCount := code.boundaryCount
  attach := decodedAttachment code hsize
  pairing :=
    Encoding.Table.boundedEntry code.pairing hsize.pairingTable.1
      hsize.pairingTable.2
  arity :=
    Encoding.Table.entry code.arity hsize.vertexTables.1
  portFlag := fun vertex =>
    let row :=
      Encoding.Table.entry code.portFlag hsize.vertexTables.2 vertex
    let hrow := selectedPortRow_spec code hsize vertex
    fun port =>
      Encoding.Table.boundedEntry row hrow.1 hrow.2 port
  boundaryFlag :=
    Encoding.Table.boundedEntry code.boundaryFlag hsize.boundaryTable.1
      hsize.boundaryTable.2
  circles := code.circles

/-- The first-stage dependent conversion is a left inverse to raw
serialisation of typed shapes. -/
theorem toShapeCode_ofShapeCode (code : ShapeCode)
    (hsize : (ofShapeCode code).TablesWellSized) :
    (ofShapeCode code).toShapeCode hsize = code := by
  cases code with
  | mk flag_count vertexCount boundaryCount attach pairing arity
      portFlag boundaryFlag circles =>
    unfold toShapeCode
    congr 1
    · funext index
      exact decodedAttachment_ofShapeCode _ hsize index
    · funext index
      simpa [ofShapeCode] using
        (Encoding.Table.boundedEntry_ofFn_finVal_comp pairing _ _ index)
    · funext index
      simpa [ofShapeCode] using
        (Encoding.Table.entry_ofFn arity _ index)
    · simp only [ofShapeCode, Encoding.Table.entry_ofFn]
      apply Function.hfunext rfl
      intro vertex otherVertex hvertex
      have hvertices : vertex = otherVertex := eq_of_heq hvertex
      subst otherVertex
      apply
        (Fin.heq_fun_iff (by simp [Encoding.Table.entry])).2
      intro port
      apply Fin.ext
      simp [Encoding.Table.boundedEntry, Encoding.Table.entry]
    · funext index
      simpa [ofShapeCode] using
        (Encoding.Table.boundedEntry_ofFn_finVal_comp boundaryFlag _ _ index)

/-- A numeric shape bundled with all structural invariants required for
semantic denotation. -/
abbrev CheckedShapeCode :=
  {code : ShapeCode // code.WellFormed}

/-- Parse raw tables into a well-formed dependent shape.

Malformed lengths or bounds fail in the first branch; malformed pairing,
attachment, or completeness data fail in the second branch. -/
def parse (code : RawShapeCode) : Option CheckedShapeCode :=
  if hsize : code.TablesWellSized then
    let candidate := code.toShapeCode hsize
    if hwellFormed : candidate.WellFormed then
      some ⟨candidate, hwellFormed⟩
    else
      none
  else
    none

end SymPlGH.Diagram.RawShapeCode
