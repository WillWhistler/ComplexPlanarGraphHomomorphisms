module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBoundedEQcIncidenceTransport
public import SymPlGH.Statement.RawCodeArityPalette

/-!
# One raw-code source for the unrestricted even-parity family

The left signature is determined by the degree of each physical row:
its value is one exactly on even-parity assignments to that row's
ordered ports. Right rows use a fixed finite list of signatures.
The source type and its bit encoding do not depend on a maximum
arity. For each input, a bounded literal palette gives the same
value after relabeling its left rows by their physical arity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Complexity
open scoped Classical BigOperators

variable {F : Type} [Field F]

/-- The unrestricted `EQᶜ` weight of one left row, computed from its
physical port list rather than a palette label. -/
def caiFuEvenParityRowValue {edgeCount : ℕ}
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount) : F :=
  if booleanHammingWeight
      (fun port : Fin row.ports.length =>
        assignment (row.ports.get port)) % 2 = 0
    then 1 else 0

/-- A fixed raw-code language: the right labels use the supplied
finite palette; the left labels are ignored and each left row gets
even-parity semantics from its ordered port list. -/
structure CaiFuEQcRawCodeValid
    (right : List (Statement.Signature F 2))
    (code : RawCode) : Prop where
  rightValid : ∀ row ∈ code.right, row.Valid right
  leftOnce : ∀ edge : Fin code.edgeCount,
    (sidePorts code.left).count edge = 1
  rightOnce : ∀ edge : Fin code.edgeCount,
    (sidePorts code.right).count edge = 1
  plane : code.IsPlane

/-- One fixed source type for all `EQᶜ` arities. -/
abbrev CaiFuEQcRawSource
    (right : List (Statement.Signature F 2)) :=
  {code : RawCode // CaiFuEQcRawCodeValid right code}

/-- Its only bytes are the original complete raw incidence code. -/
noncomputable def caiFuEQcRawSourceBitEncoding
    (right : List (Statement.Signature F 2)) :
    BitEncoding (CaiFuEQcRawSource right) :=
  BitEncoding.restrict rawCodeBitEncoding
    (CaiFuEQcRawCodeValid right)

/-- The unrestricted value is a finite edge-assignment sum with
per-row even parity on the left and fixed right tables. -/
def caiFuEQcRawValue
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) : F :=
  ∑ assignment : Fin input.val.edgeCount → Fin 2,
    (input.val.left.map (caiFuEvenParityRowValue assignment)).prod *
      (input.val.right.map
        (rowValue right assignment)).prod

/-- Only left labels change; both shores keep exactly the same
ordered physical port lists. -/
def caiFuLeftArityRelabel (code : RawCode) : RawCode :=
  code.mapRowLabels (fun row => row.ports.length)
    (fun row => row.label)

/-- Relabelling the left rows by arity keeps the number of edges. -/
@[simp] theorem caiFuLeftArityRelabel_edgeCount
    (code : RawCode) :
    (caiFuLeftArityRelabel code).edgeCount = code.edgeCount := rfl

/-- Relabelling the left rows by their arity keeps a plane code plane. -/
@[simp] theorem caiFuLeftArityRelabel_isPlane
    (code : RawCode) (hplane : code.IsPlane) :
    (caiFuLeftArityRelabel code).IsPlane :=
  code.isPlane_mapRowLabels _ _ hplane

private theorem caiFuRowMapLabel_self {edgeCount : ℕ}
    (row : Row edgeCount) :
    row.mapLabel (fun _ => row.label) = row := by
  cases row
  rfl

/-- Evaluating one degree-labelled left row against the bounded
literal palette is exactly the uniform even-parity row rule. -/
theorem caiFuParityRowValue_ofGet {edgeCount : ℕ}
    (side : List (Statement.Signature F 2))
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (hlabel : row.ports.length < side.length)
    (sig : Statement.Signature F 2)
    (hget : side.get ⟨row.ports.length, hlabel⟩ = sig)
    (harity : sig.arity = row.ports.length)
    (htable : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits =
        if booleanHammingWeight bits % 2 = 0 then 1 else 0) :
    rowValue side assignment
        (row.mapLabel (fun _ => row.ports.length)) =
      caiFuEvenParityRowValue assignment row := by
  cases hget
  simp only [List.get_eq_getElem] at harity htable
  simp [rowValue, Row.mapLabel, hlabel, harity,
    htable, caiFuEvenParityRowValue]
  have hweight := caiFuHammingWeight_cast harity
    (fun port : Fin row.ports.length =>
      assignment (row.ports.get port))
  exact congrArg
    (fun weight : ℕ => if weight % 2 = 0 then (1 : F) else 0)
    (by simpa [Function.comp_def] using hweight)

/-- A left row relabelled by its arity takes the value of the equality of that arity. -/
theorem caiFuLeftArityRelabel_rowValue
    (right : List (Statement.Signature F 2))
    (code : RawCode) (assignment : Fin code.edgeCount → Fin 2)
    (row : Row code.edgeCount)
    (hdegree : row.ports.length ≤ code.edgeCount) :
    rowValue (caiFuBoundedEQcPalette right code.edgeCount).left
        assignment
        (row.mapLabel (fun _ => row.ports.length)) =
      caiFuEvenParityRowValue assignment row := by
  have hlabel : row.ports.length <
      (caiFuBoundedEQcPalette right code.edgeCount).left.length := by
    simp [caiFuBoundedEQcPalette]
    omega
  have hget :
      (caiFuBoundedEQcPalette right code.edgeCount).left.get
        ⟨row.ports.length, hlabel⟩ =
        caiFuEvenParitySignature row.ports.length := by
    exact caiFuBoundedEQc_get right code.edgeCount
      row.ports.length (by omega)
  exact caiFuParityRowValue_ofGet
    (caiFuBoundedEQcPalette right code.edgeCount).left
    assignment row hlabel (caiFuEvenParitySignature row.ports.length)
    hget rfl (by intro bits; rfl)

/-- A single fixed raw-code value agrees, input by input, with the
ordinary finite-palette Holant value for the truncation through the
input's edge count. No arity bound is part of the raw source type. -/
theorem caiFuEQcRawValue_eq_boundedHolant
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource right) :
    caiFuEQcRawValue right input =
      holant (caiFuBoundedEQcPalette right input.val.edgeCount)
        (caiFuLeftArityRelabel input.val) := by
  let code := input.val
  have hdegree := code.row_degree_le_edgeCount
    input.property.leftOnce input.property.rightOnce
  unfold caiFuEQcRawValue holant
  apply Finset.sum_congr rfl
  intro assignment _
  have hleft :
      (code.left.map (fun row =>
        rowValue (caiFuBoundedEQcPalette right code.edgeCount).left
          assignment (row.mapLabel (fun _ => row.ports.length)))).prod =
        (code.left.map (caiFuEvenParityRowValue assignment)).prod := by
    congr 1
    apply List.map_congr_left
    intro row hrow
    exact caiFuLeftArityRelabel_rowValue right code assignment row
      (hdegree.1 row hrow)
  have hright :
      (code.right.map (fun row =>
        rowValue (caiFuBoundedEQcPalette right code.edgeCount).right
          assignment (row.mapLabel (fun _ => row.label)))).prod =
        (code.right.map (rowValue right assignment)).prod := by
    simp [caiFuBoundedEQcPalette, caiFuRowMapLabel_self]
  simp only [caiFuLeftArityRelabel, RawCode.mapRowLabels,
    List.map_map, Function.comp_def]
  rw [hleft, hright]

end SymPlGH.Bridge
