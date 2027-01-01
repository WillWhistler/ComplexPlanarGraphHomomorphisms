module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicScopeRouteTableProgram
public import SymPlGH.Complexity.Structured.FramedListLength

/-!
# Typed permutation tables from numeric identification rows

The public collision-search compiler prints route rows as framed lists
of natural numbers. A genuine schedule supplies an erased certificate
that each row is the value table of a finite permutation. The standard
TM2 below copies the row and computes its width tag. The proof-erased
dependent table has exactly those bytes; no permutation search is
included in its runtime claim.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Core
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- One complete numeric row with an erased proof that it is a
permutation table at some positive width. -/
abbrev CertifiedNumericRouteRow :=
  {row : List ℕ //
    ∃ n : ℕ, ∃ permutation : Equiv.Perm (Fin (n + 1)),
      row = List.ofFn (fun index : Fin (n + 1) =>
        (permutation index).val)}

/-- The bit encoding of `CertifiedNumericRouteRow`. -/
noncomputable def certifiedNumericRouteRowBitEncoding :
    BitEncoding CertifiedNumericRouteRow :=
  BitEncoding.restrict (listBitEncoding natBitEncoding) _

/-- The selected permutation is uniquely fixed by the numeric row;
its proof is erased from the bit encoding. -/
noncomputable def CertifiedNumericRouteRow.toFinitePermutationTable
    (source : CertifiedNumericRouteRow) : FinitePermutationTable := by
  let n := Classical.choose source.property
  let hpermutation := Classical.choose_spec source.property
  let permutation : Equiv.Perm (Fin (n + 1)) :=
    Classical.choose hpermutation
  exact ⟨n, permutation⟩

private theorem CertifiedNumericRouteRow.row_eq_ofFn
    (source : CertifiedNumericRouteRow) :
    source.val = List.ofFn
      (fun index : Fin (source.toFinitePermutationTable.1 + 1) =>
        (source.toFinitePermutationTable.2 index).val) := by
  simpa only [CertifiedNumericRouteRow.toFinitePermutationTable]
    using Classical.choose_spec
      (Classical.choose_spec source.property)

private theorem finitePermutationTable_eq_of_valueRows
    (first second : FinitePermutationTable)
    (hrows :
      List.ofFn (fun index : Fin (first.1 + 1) =>
        (first.2 index).val) =
      List.ofFn (fun index : Fin (second.1 + 1) =>
        (second.2 index).val)) :
    first = second := by
  cases first with
  | mk m firstTable =>
      cases second with
      | mk n secondTable =>
          have hwidth : m = n := by
            have hlength := congrArg List.length hrows
            simp only [List.length_ofFn] at hlength
            omega
          subst n
          have hvalues :
              (fun index : Fin (m + 1) =>
                (firstTable index).val) =
              (fun index : Fin (m + 1) =>
                (secondTable index).val) :=
            List.ofFn_injective hrows
          have htable : firstTable = secondTable := by
            funext index
            apply Fin.ext
            exact congrFun hvalues index
          subst secondTable
          rfl

/-- A numeric route row determines its width and its permutation
uniquely, despite the existential certificate being erased. -/
theorem CertifiedNumericRouteRow.toFinitePermutationTable_eq
    (source : CertifiedNumericRouteRow)
    (n : ℕ)
    (permutation : Equiv.Perm (Fin (n + 1)))
    (hrow : source.val = List.ofFn
      (fun index : Fin (n + 1) => (permutation index).val)) :
    source.toFinitePermutationTable =
      ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩ :=
  finitePermutationTable_eq_of_valueRows
    source.toFinitePermutationTable
    ⟨n, (permutation : Fin (n + 1) → Fin (n + 1))⟩
    (source.row_eq_ofFn.symm.trans hrow)


theorem certifiedNumericRouteRow_encode
    (source : CertifiedNumericRouteRow) :
    finitePermutationTableBitEncoding.encode
        source.toFinitePermutationTable =
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding)).encode
          (source.val.length - 1, source.val) := by
  let n := source.toFinitePermutationTable.1
  let permutation := source.toFinitePermutationTable.2
  have hrow : source.val = List.ofFn
      (fun index : Fin (n + 1) => (permutation index).val) :=
    source.row_eq_ofFn
  have hlength : source.val.length - 1 = n := by
    rw [hrow, List.length_ofFn]
    omega
  rw [hlength]
  change (prodBitEncoding natBitEncoding bitstringEncoding).encode
    (n, (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun index : Fin (n + 1) =>
        (finBitEncoding (n + 1)).encode (permutation index))) =
    (prodBitEncoding natBitEncoding
      (listBitEncoding natBitEncoding)).encode (n, source.val)
  simp only [prodBitEncoding_encode, bitstringEncoding_encode]
  congr 1
  have hcell :
      (List.ofFn fun index : Fin (n + 1) =>
        (finBitEncoding (n + 1)).encode (permutation index)) =
      source.val.map natBitEncoding.encode := by
    rw [hrow, List.map_ofFn]
    rfl
  rw [hcell]
  exact listBitEncoding_encode_map_of_encode_eq
    natBitEncoding bitstringEncoding natBitEncoding.encode
      (by intro value; rfl) source.val

/-- A standard TM2 obtains the binary width tag by counting the
physical row frames, then copies the full numeric row. -/
noncomputable def numericRouteRowRawTableProgram :
    Program (List ℕ) (ℕ × List ℕ)
      (listBitEncoding natBitEncoding)
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding)) := by
  let L := listBitEncoding natBitEncoding
  let n := subtractSucc.comp
    ((lengthFramedList natBitEncoding).fanout
      (constant L natBitEncoding 0))
  exact n.fanout (Program.identity L)

/-- The raw table program pairs a route row with its width. -/
@[simp] theorem numericRouteRowRawTableProgram_run
    (row : List ℕ) :
    numericRouteRowRawTableProgram.run row =
      (row.length - 1, row) := by
  simp [numericRouteRowRawTableProgram]

/-- Convert a certified public route row to the exact dependent table
expected by the physical permutation-route compiler. -/
noncomputable def certifiedNumericRouteRowTableProgram :
    Program CertifiedNumericRouteRow FinitePermutationTable
      certifiedNumericRouteRowBitEncoding
      finitePermutationTableBitEncoding := by
  let raw := numericRouteRowRawTableProgram
  exact {
    run := CertifiedNumericRouteRow.toFinitePermutationTable
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val CertifiedNumericRouteRow.toFinitePermutationTable
      (fun _ => rfl)
      (fun input => by
        rw [numericRouteRowRawTableProgram_run]
        exact (certifiedNumericRouteRow_encode input).symm)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val CertifiedNumericRouteRow.toFinitePermutationTable
      (fun _ => rfl)
      (fun input => by
        rw [numericRouteRowRawTableProgram_run]
        exact (certifiedNumericRouteRow_encode input).symm)
      raw.polytime }

/-- The table program converts a certified route row to a permutation table. -/
@[simp] theorem certifiedNumericRouteRowTableProgram_run
    (input : CertifiedNumericRouteRow) :
    certifiedNumericRouteRowTableProgram.run input =
      input.toFinitePermutationTable := rfl

end SymPlGH.Bridge
