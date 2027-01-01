module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuHadamardCopyParity
public import SymPlGH.Problem.HolographicNetwork

/-!
# Closed-network bridge from unrestricted parity rows to copy rows

Each unrestricted `EQᶜ` raw input has one input-paid bounded copy
palette with the same right labels before Hadamard transformation.
The network theorem and the all-arity local copy identity expose the
exact factor of two per left row. This is a semantic bridge; the
fixed-target physical compiler remains separate.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open scoped Classical BigOperators Matrix

variable {F : Type} [Field F]

/-- The direct copy counterpart of the bounded literal `EQᶜ`
palette. Its right list is a fixed finite language. -/
def caiFuBoundedCopyPalette
    (right : List (Statement.Signature F 2))
    (maxArity : ℕ) : Palette F 2 where
  left := (List.range (maxArity + 2)).map
    (caiFuCopySignature (F := F))
  right := right

private theorem caiFuBoundedCopy_get
    (right : List (Statement.Signature F 2))
    (maxArity arity : ℕ) (h : arity < maxArity + 2) :
    (caiFuBoundedCopyPalette right maxArity).left.get
        ⟨arity, by simp [caiFuBoundedCopyPalette]; exact h⟩ =
      caiFuCopySignature arity := by
  simp [caiFuBoundedCopyPalette, List.get_eq_getElem,
    List.getElem_map, List.getElem_range]

private theorem caiFuRowMapLabel_self {edgeCount : ℕ}
    (row : Row edgeCount) :
    row.mapLabel (fun _ => row.label) = row := by
  cases row
  rfl

/-- Right-label validity survives the Hadamard transform because the
right signature transform preserves every arity and numeric label. -/
private theorem caiFuRightValid_of_hadamard {edgeCount : ℕ}
    (right : List (Statement.Signature F 2))
    (row : Row edgeCount)
    (hvalid : row.Valid
      (right.map (SymPlGH.Problem.Holographic.rightSignature
        (caiFuHadamardMatrix (F := F))))) :
    row.Valid right := by
  obtain ⟨hlabel, harity⟩ := hvalid
  have hbase : row.label < right.length := by
    simpa using hlabel
  refine ⟨hbase, ?_⟩
  simpa [List.get_eq_getElem] using harity

/-- The same uniform left-arity relabeler is valid for the bounded
copy palette before the Hadamard basis change. -/
theorem caiFuLeftArityRelabel_copyWellFormed
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource
      (right.map (SymPlGH.Problem.Holographic.rightSignature
        (caiFuHadamardMatrix (F := F))))) :
    (caiFuLeftArityRelabel input.val).WellFormed
      (caiFuBoundedCopyPalette right input.val.edgeCount) := by
  let code := input.val
  have hdegree := code.row_degree_le_edgeCount
    input.property.leftOnce input.property.rightOnce
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    have hbound := hdegree.1 old hold
    have hlabel : old.ports.length < code.edgeCount + 2 := by omega
    refine ⟨?_, ?_⟩
    · simpa [caiFuLeftArityRelabel, caiFuBoundedCopyPalette,
        RawCode.mapRowLabels, Row.mapLabel] using hlabel
    · change old.ports.length =
        ((caiFuBoundedCopyPalette right code.edgeCount).left.get
          ⟨old.ports.length, by
            simp [caiFuBoundedCopyPalette]; omega⟩).arity
      rw [caiFuBoundedCopy_get right code.edgeCount
        old.ports.length hlabel]
      rfl
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    have hright := caiFuRightValid_of_hadamard right old
      (input.property.rightValid old hold)
    simpa [caiFuLeftArityRelabel, caiFuBoundedCopyPalette,
      RawCode.mapRowLabels, Row.mapLabel] using hright
  · intro edge
    change (sidePorts (code.mapRowLabels
      (fun row => row.ports.length)
      (fun row => row.label)).left).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_left]
    exact input.property.leftOnce edge
  · intro edge
    change (sidePorts (code.mapRowLabels
      (fun row => row.ports.length)
      (fun row => row.label)).right).count edge = 1
    rw [RawCode.sidePorts_mapRowLabels_right]
    exact input.property.rightOnce edge

private theorem caiFuScaledParityRowValue_ofGet {edgeCount : ℕ}
    (side : List (Statement.Signature F 2))
    (assignment : Fin edgeCount → Fin 2)
    (row : Row edgeCount)
    (hlabel : row.ports.length < side.length)
    (sig : Statement.Signature F 2)
    (hget : side.get ⟨row.ports.length, hlabel⟩ = sig)
    (harity : sig.arity = row.ports.length)
    (htable : ∀ bits : Fin sig.arity → Fin 2,
      sig.table bits =
        2 * (if booleanHammingWeight bits % 2 = 0 then 1 else 0)) :
    rowValue side assignment
        (row.mapLabel (fun _ => row.ports.length)) =
      2 * caiFuEvenParityRowValue assignment row := by
  cases hget
  simp only [List.get_eq_getElem] at harity htable
  simp [rowValue, Row.mapLabel, hlabel, harity,
    htable, caiFuEvenParityRowValue]
  have hweight := caiFuHammingWeight_cast harity
    (fun port : Fin row.ports.length =>
      assignment (row.ports.get port))
  exact congrArg
    (fun weight : ℕ =>
      if weight % 2 = 0 then (2 : F) else 0)
    (by simpa [Function.comp_def] using hweight)

/-- A Hadamard-transformed direct copy row is twice its uniform
even-parity row weight, at every physical arity. -/
theorem caiFuLeftArityRelabel_transformedCopyRowValue
    (right : List (Statement.Signature F 2))
    (code : RawCode) (assignment : Fin code.edgeCount → Fin 2)
    (row : Row code.edgeCount)
    (hdegree : row.ports.length ≤ code.edgeCount) :
    rowValue
        ((SymPlGH.Problem.Holographic.palette
          (caiFuHadamardMatrix (F := F))
          (caiFuBoundedCopyPalette right code.edgeCount)).left)
        assignment
        (row.mapLabel (fun _ => row.ports.length)) =
      2 * caiFuEvenParityRowValue assignment row := by
  let side :=
    (SymPlGH.Problem.Holographic.palette
      (caiFuHadamardMatrix (F := F))
      (caiFuBoundedCopyPalette right code.edgeCount)).left
  have hlabel : row.ports.length < side.length := by
    simp [side, SymPlGH.Problem.Holographic.palette,
      caiFuBoundedCopyPalette]
    omega
  have hget : side.get ⟨row.ports.length, hlabel⟩ =
      SymPlGH.Problem.Holographic.leftSignature
        (caiFuHadamardMatrix (F := F))
        (caiFuCopySignature row.ports.length) := by
    simp [side, SymPlGH.Problem.Holographic.palette,
      caiFuBoundedCopyPalette, List.get_eq_getElem,
      List.getElem_map, List.getElem_range]
  exact caiFuScaledParityRowValue_ofGet side assignment row hlabel
    (SymPlGH.Problem.Holographic.leftSignature
      (caiFuHadamardMatrix (F := F))
      (caiFuCopySignature row.ports.length))
    hget rfl (by
      intro bits
      exact caiFuHadamard_copy_eq_two_evenParity
        row.ports.length bits)

/-- The whole transformed copy network is the unrestricted parity
network times exactly one factor of two for each left vertex. -/
theorem caiFuHadamard_boundedCopy_holant
    (right : List (Statement.Signature F 2))
    (input : CaiFuEQcRawSource
      (right.map (SymPlGH.Problem.Holographic.rightSignature
        (caiFuHadamardMatrix (F := F))))) :
    holant
        (SymPlGH.Problem.Holographic.palette
          (caiFuHadamardMatrix (F := F))
          (caiFuBoundedCopyPalette right input.val.edgeCount))
        (caiFuLeftArityRelabel input.val) =
      (2 : F) ^ input.val.left.length *
        caiFuEQcRawValue
          (right.map
            (SymPlGH.Problem.Holographic.rightSignature
              (caiFuHadamardMatrix (F := F)))) input := by
  let code := input.val
  have hdegree := code.row_degree_le_edgeCount
    input.property.leftOnce input.property.rightOnce
  unfold holant caiFuEQcRawValue
  simp only [caiFuLeftArityRelabel, RawCode.mapRowLabels,
    List.map_map, Function.comp_def]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro assignment _
  have hleft :
      (code.left.map (fun row =>
        rowValue
          ((SymPlGH.Problem.Holographic.palette
            (caiFuHadamardMatrix (F := F))
            (caiFuBoundedCopyPalette right code.edgeCount)).left)
          assignment (row.mapLabel
            (fun _ => row.ports.length)))).prod =
        (2 : F) ^ code.left.length *
          (code.left.map
            (caiFuEvenParityRowValue assignment)).prod := by
    calc
      _ = (code.left.map (fun row =>
          (2 : F) * caiFuEvenParityRowValue assignment row)).prod := by
        congr 1
        apply List.map_congr_left
        intro row hrow
        exact caiFuLeftArityRelabel_transformedCopyRowValue
          right code assignment row (hdegree.1 row hrow)
      _ = _ := by
        rw [List.prod_map_mul]
        simp
  have hright :
      (code.right.map (fun row =>
        rowValue
          ((SymPlGH.Problem.Holographic.palette
            (caiFuHadamardMatrix (F := F))
            (caiFuBoundedCopyPalette right code.edgeCount)).right)
          assignment
          (row.mapLabel (fun _ => row.label)))).prod =
        (code.right.map
          (rowValue
            (right.map
              (SymPlGH.Problem.Holographic.rightSignature
                (caiFuHadamardMatrix (F := F))))
            assignment)).prod := by
    simp [SymPlGH.Problem.Holographic.palette,
      caiFuBoundedCopyPalette, caiFuRowMapLabel_self]
  rw [hleft, hright]
  ring

/-- The exact closed-network holographic identity turns the uniform
raw `EQᶜ` source into its ordinary bounded copy-network counterpart.
The factor `2^number-of-left-rows` includes isolated nullary rows and
is determined directly from the encoded source code. -/
theorem caiFuEQcRawValue_copyHolant
    (P : Presentation 2)
    (input : CaiFuEQcRawSource
      (P.palette.right.map
        (SymPlGH.Problem.Holographic.rightSignature
          (caiFuHadamardMatrix (F := P.K))))) :
    (2 : P.K) ^ input.val.left.length *
        caiFuEQcRawValue
          (P.palette.right.map
            (SymPlGH.Problem.Holographic.rightSignature
              (caiFuHadamardMatrix (F := P.K)))) input =
      holant
        (caiFuBoundedCopyPalette
          P.palette.right input.val.edgeCount)
        (caiFuLeftArityRelabel input.val) := by
  have hwell := caiFuLeftArityRelabel_copyWellFormed
    P.palette.right input
  have hnetwork :=
    SymPlGH.Problem.Holographic.holant_palette
      (caiFuHadamardMatrix (F := P.K))
      (caiFuHadamardMatrix_isUnit P)
      (caiFuBoundedCopyPalette
        P.palette.right input.val.edgeCount)
      (caiFuLeftArityRelabel input.val) hwell
  rw [caiFuHadamard_boundedCopy_holant
    P.palette.right input] at hnetwork
  exact hnetwork

end SymPlGH.Bridge
