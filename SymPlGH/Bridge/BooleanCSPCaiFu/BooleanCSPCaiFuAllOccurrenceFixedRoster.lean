module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAllOccurrenceFixedTableQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedBinaryFinalValue
public import SymPlGH.Bridge.Challenge.ChallengeDisjointMachine
public import SymPlGH.Complexity.Structured.OfPolytime
public import SymPlGH.Reduction.StructuredFiniteQueryPrecompose
public import SymPlGH.Reduction.StructuredFiniteQueryChangeSemantics

/-!
# Fixed roster for simultaneous selected-table normalization

The transformed table is installed at one fixed right-language
index. Every input occurrence retaining that label reads the same
signature; all row counts, labels, arities and ordered ports remain
literal. This is the source roster for Cai–Fu's normalization.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact
open scoped BigOperators

/-- Replace one named right signature by its fixed selected-sector
transform, without changing the roster length or any signature arity. -/
def caiFuSelectedEdgesRightRoster
    {F : Type} (right : List (Statement.Signature F 2))
    (target : Fin right.length) (selectedEdges : List ℕ) :
    List (Statement.Signature F 2) :=
  right.set target.val
    (caiFuSelectedEdgesSignature (right.get target) selectedEdges)

/-- The right roster for a list of selected edges has the same length as the right signature list. -/
@[simp] theorem caiFuSelectedEdgesRightRoster_length
    {F : Type} (right : List (Statement.Signature F 2))
    (target : Fin right.length) (selectedEdges : List ℕ) :
    (caiFuSelectedEdgesRightRoster right target selectedEdges).length =
      right.length := by
  simp [caiFuSelectedEdgesRightRoster]

/-- Exact fixed signature at every named roster index. -/
theorem caiFuSelectedEdgesRightRoster_get
    {F : Type} (right : List (Statement.Signature F 2))
    (target i : Fin right.length) (selectedEdges : List ℕ) :
    (caiFuSelectedEdgesRightRoster right target selectedEdges).get
      ⟨i.val, by simpa using i.isLt⟩ =
      if i = target then
        caiFuSelectedEdgesSignature (right.get i) selectedEdges
      else right.get i := by
  by_cases hi : i = target
  · subst i
    simp [caiFuSelectedEdgesRightRoster, List.get_eq_getElem]
  · have hiv : i.val ≠ target.val := by
      intro h
      exact hi (Fin.ext h)
    simp only [ite_eq_right hi, caiFuSelectedEdgesRightRoster,
      List.get_eq_getElem]
    change (right.set target.val
      (caiFuSelectedEdgesSignature (right.get target)
        selectedEdges))[i.val] = right[i.val]
    exact List.getElem_set_of_ne (Ne.symm hiv) _ (by simpa using i.isLt)

/-- The roster replacement preserves the arity of every indexed
signature, including the selected one. -/
theorem caiFuSelectedEdgesRightRoster_arity
    {F : Type} (right : List (Statement.Signature F 2))
    (target i : Fin right.length) (selectedEdges : List ℕ) :
    ((caiFuSelectedEdgesRightRoster right target selectedEdges).get
      ⟨i.val, by simpa using i.isLt⟩).arity =
      (right.get i).arity := by
  rw [caiFuSelectedEdgesRightRoster_get]
  by_cases hi : i = target <;>
    simp [hi, caiFuSelectedEdgesSignature]

/-- Right-row validity is unchanged when the selected roster table
is replaced: the roster length and every indexed arity agree. -/
theorem caiFuSelectedEdgesRightRoster_rowValid_iff
    {F : Type} (right : List (Statement.Signature F 2))
    (target : Fin right.length) (selectedEdges : List ℕ)
    {e : ℕ} (row : Row e) :
    row.Valid (caiFuSelectedEdgesRightRoster right target
      selectedEdges) ↔ row.Valid right := by
  constructor
  · rintro ⟨hlabel, harity⟩
    have hlabel' : row.label < right.length := by
      simpa only [caiFuSelectedEdgesRightRoster_length] using hlabel
    refine ⟨hlabel', ?_⟩
    let i : Fin right.length := ⟨row.label, hlabel'⟩
    have hget := caiFuSelectedEdgesRightRoster_arity right
      target i selectedEdges
    exact harity.trans (by simpa [i] using hget)
  · rintro ⟨hlabel, harity⟩
    have hlabel' : row.label <
        (caiFuSelectedEdgesRightRoster right target
          selectedEdges).length := by
      simpa only [caiFuSelectedEdgesRightRoster_length] using hlabel
    refine ⟨hlabel', ?_⟩
    let i : Fin right.length := ⟨row.label, hlabel⟩
    have hget := caiFuSelectedEdgesRightRoster_arity right
      target i selectedEdges
    exact harity.trans (by simpa [i] using hget.symm)

/-- A fixed presentation whose only palette change is the named
right signature table. Its field and exact bit encoding are inherited. -/
def caiFuSelectedEdgesPresentation
    (P : Presentation 2)
    (target : Fin P.palette.right.length)
    (selectedEdges : List ℕ) : Presentation 2 :=
  { P with palette :=
      { left := P.palette.left
        right := caiFuSelectedEdgesRightRoster P.palette.right
          target selectedEdges } }

/-- The same complete raw code from a bounded parity presentation
with a selected transformed right table is a valid unrestricted raw
source for the original roster. No incidence is rewritten. -/
def caiFuSelectedEdgesPlaneInputToOriginalRaw
    (P : Presentation 2)
    (target : Fin P.palette.right.length)
    (selectedEdges : List ℕ) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedEQcPresentation
      (caiFuSelectedEdgesPresentation P target selectedEdges)
        maxArity)) :
    CaiFuEQcRawSource P.palette.right := by
  refine ⟨input.val, ?_⟩
  obtain ⟨hwell, hplane⟩ := input.property
  rcases hwell with ⟨_hleft, hright, hleftOnce, hrightOnce⟩
  refine ⟨?_, hleftOnce, hrightOnce, hplane⟩
  intro row hrow
  have hr := hright row hrow
  change row.Valid (caiFuSelectedEdgesRightRoster
    P.palette.right target selectedEdges) at hr
  exact (caiFuSelectedEdgesRightRoster_rowValid_iff
    P.palette.right target selectedEdges row).mp
    hr

/-- Table evaluation after the row's arity certificate has been
resolved. The helper makes replacement of an equal signature safe
without rewriting through a dependent `rowValue` branch. -/
private def caiFuCertifiedRowTable
    {F : Type} {e : ℕ}
    (signature : Statement.Signature F 2)
    (row : Row e) (harity : row.ports.length = signature.arity)
    (bits : Fin e → Fin 2) : F :=
  signature.table (fun port => bits
    (row.ports.get ⟨port.val, harity.symm ▸ port.isLt⟩))

private theorem caiFuCertifiedRowTable_congr
    {F : Type} {e : ℕ}
    {first second : Statement.Signature F 2}
    (h : first = second) (row : Row e)
    (hfirst : row.ports.length = first.arity)
    (hsecond : row.ports.length = second.arity)
    (bits : Fin e → Fin 2) :
    caiFuCertifiedRowTable first row hfirst bits =
      caiFuCertifiedRowTable second row hsecond bits := by
  cases h
  rfl

private theorem caiFuRowValue_valid_table
    {F : Type} [Zero F] {e : ℕ}
    (side : List (Statement.Signature F 2))
    (row : Row e) (hvalid : row.Valid side)
    (bits : Fin e → Fin 2) :
    rowValue side bits row =
      caiFuCertifiedRowTable
        (side.get ⟨row.label, hvalid.1⟩) row hvalid.2 bits := by
  rcases hvalid with ⟨hlabel, harity⟩
  simp only [rowValue, dite_eq_left hlabel,
    dite_eq_left harity, caiFuCertifiedRowTable]

/-- One original indexed right row reads the transformed roster
exactly through the fixed table factor from the all-occurrence
readout. Other indexed rows keep their original table. -/
theorem caiFuSelectedEdgesRightRoster_rowValue
    {F : Type} [Zero F]
    (right : List (Statement.Signature F 2))
    (target : Fin right.length) (selectedEdges : List ℕ)
    (code : RawCode) (row : Fin code.right.length)
    (hvalid : (code.right.get row).Valid right)
    (bits : Fin code.edgeCount → Fin 2) :
    rowValue (caiFuSelectedEdgesRightRoster right target
      selectedEdges) bits (code.right.get row) =
      if (code.right.get row).label = target.val then
        caiFuSelectedEdgesRightRowValue right code row hvalid
          selectedEdges bits
      else rowValue right bits (code.right.get row) := by
  let roster := caiFuSelectedEdgesRightRoster right target selectedEdges
  let oldRow := code.right.get row
  let hnew : oldRow.Valid roster :=
    (caiFuSelectedEdgesRightRoster_rowValid_iff right target
      selectedEdges oldRow).mpr hvalid
  let i : Fin right.length := ⟨oldRow.label, hvalid.1⟩
  have hsig : roster.get ⟨oldRow.label, hnew.1⟩ =
      if i = target then
        caiFuSelectedEdgesSignature (right.get i) selectedEdges
      else right.get i := by
    simpa [roster, i] using
      caiFuSelectedEdgesRightRoster_get right target i selectedEdges
  by_cases htarget : (code.right.get row).label = target.val
  · simp only [ite_eq_left htarget]
    have hi : i = target := Fin.ext htarget
    have hsig' : roster.get ⟨oldRow.label, hnew.1⟩ =
        caiFuSelectedEdgesSignature (right.get i)
          selectedEdges := by simpa [hi] using hsig
    calc
      rowValue roster bits oldRow =
          caiFuCertifiedRowTable
            (roster.get ⟨oldRow.label, hnew.1⟩)
            oldRow hnew.2 bits :=
        caiFuRowValue_valid_table roster oldRow hnew bits
      _ = caiFuCertifiedRowTable
            (caiFuSelectedEdgesSignature (right.get i)
              selectedEdges) oldRow hvalid.2 bits :=
        caiFuCertifiedRowTable_congr hsig' oldRow hnew.2
          hvalid.2 bits
      _ = caiFuSelectedEdgesRightRowValue right code row
          hvalid selectedEdges bits := rfl
  · simp only [ite_eq_right htarget]
    have hi : i ≠ target := by
      intro h
      exact htarget (congrArg Fin.val h)
    have hsig' : roster.get ⟨oldRow.label, hnew.1⟩ =
        right.get i := by simpa [hi] using hsig
    calc
      rowValue roster bits oldRow =
          caiFuCertifiedRowTable
            (roster.get ⟨oldRow.label, hnew.1⟩)
            oldRow hnew.2 bits :=
        caiFuRowValue_valid_table roster oldRow hnew bits
      _ = caiFuCertifiedRowTable (right.get i)
            oldRow hvalid.2 bits :=
        caiFuCertifiedRowTable_congr hsig' oldRow hnew.2
          hvalid.2 bits
      _ = rowValue right bits oldRow :=
        (caiFuRowValue_valid_table right oldRow hvalid bits).symm

/-- Reinterpret an original complete raw code under the transformed
right roster. The physical code, including every row label and port,
is unchanged. -/
def CaiFuEQcRawSource.toSelectedEdgesRoster
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (target : Fin right.length) (selectedEdges : List ℕ)
    (input : CaiFuEQcRawSource right) :
    CaiFuEQcRawSource
      (caiFuSelectedEdgesRightRoster right target selectedEdges) := by
  refine ⟨input.val, ?_⟩
  exact ⟨(fun row hrow =>
      (caiFuSelectedEdgesRightRoster_rowValid_iff right target
        selectedEdges row).mpr (input.property.rightValid row hrow)),
    input.property.leftOnce, input.property.rightOnce,
    input.property.plane⟩

/-- The roster cast commutes literally with relabeling the ignored
left EQc labels by their degrees. -/
theorem CaiFuEQcRawSource.toSelectedEdgesRoster_arityNormalized
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (target : Fin right.length) (selectedEdges : List ℕ)
    (input : CaiFuEQcRawSource right) :
    (input.toSelectedEdgesRoster right target selectedEdges).arityNormalized
        (caiFuSelectedEdgesRightRoster right target selectedEdges) =
      (input.arityNormalized right).toSelectedEdgesRoster right target
        selectedEdges := by
  apply Subtype.ext
  rfl

/-- The transformed-roster raw value is precisely the simultaneous
fixed-table value on the original, occurrence-indexed right rows. -/
theorem caiFuSelectedEdgesRightRoster_rawValue
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (target : Fin right.length) (selectedEdges : List ℕ)
    (input : CaiFuEQcRawSource right) :
    caiFuEQcRawValue
        (caiFuSelectedEdgesRightRoster right target selectedEdges)
        (input.toSelectedEdgesRoster right target selectedEdges) =
      caiFuOrderedAllOccurrenceFixedTablesValue right target
        selectedEdges input := by
  let original := input.arityNormalized right
  have hnormalize :=
    (input.toSelectedEdgesRoster right target selectedEdges).arityNormalized_value
      (caiFuSelectedEdgesRightRoster right target selectedEdges)
  rw [← hnormalize,
    CaiFuEQcRawSource.toSelectedEdgesRoster_arityNormalized]
  unfold caiFuEQcRawValue
    caiFuOrderedAllOccurrenceFixedTablesValue
  dsimp only [CaiFuEQcRawSource.toSelectedEdgesRoster]
  apply Finset.sum_congr rfl
  intro bits _
  congr 1
  rw [← List.ofFn_getElem_eq_map]
  apply congrArg List.prod
  apply List.ofFn_inj.mpr
  funext row
  exact caiFuSelectedEdgesRightRoster_rowValue right target
    selectedEdges original.val row
    (original.property.rightValid _
      (List.get_mem original.val.right row)) bits

/-- The bounded fixed-roster source has exactly the unrestricted
even-parity value of its raw incidence code, evaluated under the
changed right roster. -/
theorem caiFuSelectedEdgesPlaneInput_rawValue
    (P : Presentation 2)
    (target : Fin P.palette.right.length)
    (selectedEdges : List ℕ) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedEQcPresentation
      (caiFuSelectedEdgesPresentation P target selectedEdges)
      maxArity)) :
    planarHolantTarget
        (caiFuBoundedEQcPresentation
          (caiFuSelectedEdgesPresentation P target selectedEdges)
          maxArity) input =
      caiFuEQcRawValue
        (caiFuSelectedEdgesRightRoster P.palette.right target
          selectedEdges)
        ((caiFuSelectedEdgesPlaneInputToOriginalRaw P target
          selectedEdges maxArity input).toSelectedEdgesRoster
            P.palette.right target selectedEdges) := by
  unfold planarHolantTarget holant caiFuEQcRawValue
  apply Finset.sum_congr rfl
  intro bits _
  congr 1
  apply congrArg List.prod
  apply List.map_congr_left
  intro row hrow
  exact caiFuBoundedEQc_leftRowValue_eq_evenParity
    (caiFuSelectedEdgesRightRoster P.palette.right target
      selectedEdges) maxArity bits row
    (input.property.1.1 row hrow)

/-- The official fixed-roster source and the same original raw bytes
have the exact transformed-table value on every input. -/
theorem caiFuSelectedEdgesPlaneInput_fixedTablesValue
    (P : Presentation 2)
    (target : Fin P.palette.right.length)
    (selectedEdges : List ℕ) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedEQcPresentation
      (caiFuSelectedEdgesPresentation P target selectedEdges)
      maxArity)) :
    planarHolantTarget
        (caiFuBoundedEQcPresentation
          (caiFuSelectedEdgesPresentation P target selectedEdges)
          maxArity) input =
      caiFuOrderedAllOccurrenceFixedTablesValue P.palette.right
        target selectedEdges
        (caiFuSelectedEdgesPlaneInputToOriginalRaw P target
          selectedEdges maxArity input) := by
  rw [caiFuSelectedEdgesPlaneInput_rawValue]
  exact caiFuSelectedEdgesRightRoster_rawValue P.palette.right
    target selectedEdges
    (caiFuSelectedEdgesPlaneInputToOriginalRaw P target
      selectedEdges maxArity input)

/-- The exact official input bytes are parsed once and re-certified
as an unrestricted raw source for the original finite right roster.
Its output bytes are the unchanged complete raw incidence code. -/
noncomputable def caiFuSelectedEdgesPlaneInputToOriginalRawProgram
    (P : Presentation 2)
    (target : Fin P.palette.right.length)
    (selectedEdges : List ℕ) (maxArity : ℕ) :
    Program
      (PlaneInput (caiFuBoundedEQcPresentation
        (caiFuSelectedEdgesPresentation P target selectedEdges)
        maxArity))
      (CaiFuEQcRawSource P.palette.right)
      (planeInputBitEncoding (caiFuBoundedEQcPresentation
        (caiFuSelectedEdgesPresentation P target selectedEdges)
        maxArity))
      (caiFuEQcRawSourceBitEncoding P.palette.right) := by
  let Q := caiFuBoundedEQcPresentation
    (caiFuSelectedEdgesPresentation P target selectedEdges) maxArity
  let inputEncoding := planeInputBitEncoding Q
  let outputEncoding := caiFuEQcRawSourceBitEncoding P.palette.right
  let output (input : PlaneInput Q) :=
    caiFuSelectedEdgesPlaneInputToOriginalRaw P target
      selectedEdges maxArity input
  have hpoly : PolytimeComputable inputEncoding outputEncoding output := by
    apply PolytimeComputable.transport_encoding
      (rawOutputEncoding := rawCodeBitEncoding)
      (inputMap := id)
      (rawFunction := (erasePlaneInputProgram Q).run)
      (function := output)
    · intro input; rfl
    · intro input; rfl
    · exact (erasePlaneInputProgram Q).polytime
  exact Program.ofPolytime inputEncoding outputEncoding output hpoly

/-- The program translating a selected-edge plane input to the original raw instance computes that
    translation. -/
@[simp] theorem caiFuSelectedEdgesPlaneInputToOriginalRawProgram_run
    (P : Presentation 2)
    (target : Fin P.palette.right.length)
    (selectedEdges : List ℕ) (maxArity : ℕ)
    (input : PlaneInput (caiFuBoundedEQcPresentation
      (caiFuSelectedEdgesPresentation P target selectedEdges)
      maxArity)) :
    (caiFuSelectedEdgesPlaneInputToOriginalRawProgram P target
      selectedEdges maxArity).run input =
      caiFuSelectedEdgesPlaneInputToOriginalRaw P target
        selectedEdges maxArity input := rfl

/-- Any paid query for the fixed-table raw value lifts to the
official bounded EQc source whose selected roster already contains
that transformed table. The source conversion preserves its exact
printed incidence bytes. -/
noncomputable def caiFuSelectedEdgesPlaneInputLiftQuery
    (P : Presentation 2)
    (target : Fin P.palette.right.length)
    (selectedEdges : List ℕ) (maxArity : ℕ)
    (oracleRight : List (Statement.Signature P.K 2))
    (R : StructuredFiniteQuery
      (caiFuEQcRawSourceBitEncoding P.palette.right)
      (caiFuEQcRawSourceBitEncoding oracleRight)
      P.bitEncoding P.bitEncoding
      (caiFuOrderedAllOccurrenceFixedTablesValue P.palette.right
        target selectedEdges)
      (caiFuEQcRawValue oracleRight)) :
    StructuredFiniteQuery
      (planeInputBitEncoding (caiFuBoundedEQcPresentation
        (caiFuSelectedEdgesPresentation P target selectedEdges)
        maxArity))
      (caiFuEQcRawSourceBitEncoding oracleRight)
      P.bitEncoding P.bitEncoding
      (planarHolantTarget (caiFuBoundedEQcPresentation
        (caiFuSelectedEdgesPresentation P target selectedEdges)
        maxArity))
      (caiFuEQcRawValue oracleRight) := by
  let map := caiFuSelectedEdgesPlaneInputToOriginalRawProgram
    P target selectedEdges maxArity
  let old := R.precomposeInput map
  have hsource :
      (fun input => caiFuOrderedAllOccurrenceFixedTablesValue
        P.palette.right target selectedEdges (map.run input)) =
      planarHolantTarget (caiFuBoundedEQcPresentation
        (caiFuSelectedEdgesPresentation P target selectedEdges)
        maxArity) := by
    funext input
    exact (caiFuSelectedEdgesPlaneInput_fixedTablesValue
      P target selectedEdges maxArity input).symm
  exact old.changeSemantics hsource rfl

end SymPlGH.Bridge
