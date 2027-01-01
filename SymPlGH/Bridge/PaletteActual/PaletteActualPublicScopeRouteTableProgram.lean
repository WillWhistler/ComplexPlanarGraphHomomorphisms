module

public import SymPlGH.Bridge.PaletteActual.PaletteActualPublicScopeRouteRow
public import SymPlGH.Core.PermutationTableAdjacentWord
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Typed finite permutation table from the public scope row

The numeric source word carries a public constraint and one unary
number `n`, representing a global cable of width `n+1`. A proof-erased
in-range certificate turns the computed canonical row into the exact
dependent finite permutation table used by the physical actual-route
compiler. No permutation table is supplied in the source.
-/

@[expose] public section

namespace SymPlGH.Bridge


open SymPlGH
open SymPlGH.Core
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

/-- The entire route input is the literal constraint word plus unary
`n`; only well-formedness is erased. -/
abbrev PublicScopeRouteInput :=
  { pair : RawConstraint × ℕ //
    ∀ value ∈ pair.1.scope, value < pair.2 + 1 }

/-- The bit encoding of `PublicScopeRouteInput`. -/
noncomputable def publicScopeRouteInputBitEncoding :
    BitEncoding PublicScopeRouteInput :=
  BitEncoding.restrict
    (prodBitEncoding RawConstraint.bitEncoding unaryNatBitEncoding) _

/-- The typed canonical table has one slot per global variable. -/
noncomputable def PublicScopeRouteInput.toFinitePermutationTable
    (input : PublicScopeRouteInput) : FinitePermutationTable :=
  ⟨input.val.2,
    publicScopeRoutePerm input.val.1 (input.val.2 + 1)
      input.property⟩

private theorem publicScopeRoutePerm_row
    (item : RawConstraint) (n : ℕ)
    (hbound : ∀ value ∈ item.scope, value < n + 1) :
    List.ofFn (fun index : Fin (n + 1) =>
      (publicScopeRoutePerm item (n + 1) hbound index).val) =
      publicScopeRouteRow item (n + 1) := by
  let row := publicScopeRouteRow item (n + 1)
  let hlength := publicScopeRouteRow_length item (n + 1) hbound
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hlength.symm
  · intro index hleft hright
    rw [List.getElem_ofFn]
    change row.get
      (Fin.cast hlength.symm ⟨index, by simpa using hleft⟩) = row[index]
    rfl

theorem publicScopeRouteTable_encode
    (input : PublicScopeRouteInput) :
    finitePermutationTableBitEncoding.encode
        input.toFinitePermutationTable =
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding)).encode
          (input.val.2,
            publicScopeRouteRow input.val.1 (input.val.2 + 1)) := by
  let n := input.val.2
  let row := publicScopeRouteRow input.val.1 (n + 1)
  have hrow := publicScopeRoutePerm_row input.val.1 n input.property
  change (prodBitEncoding natBitEncoding bitstringEncoding).encode
    (n, (listBitEncoding bitstringEncoding).encode
      (List.ofFn fun index : Fin (n + 1) =>
        (finBitEncoding (n + 1)).encode
          (publicScopeRoutePerm input.val.1 (n + 1)
            input.property index))) =
    (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)).encode
      (n, row)
  simp only [prodBitEncoding_encode, bitstringEncoding_encode]
  congr 1
  have hcell :
      (List.ofFn fun index : Fin (n + 1) =>
        (finBitEncoding (n + 1)).encode
          (publicScopeRoutePerm input.val.1 (n + 1)
            input.property index)) =
      row.map natBitEncoding.encode := by
    simp only [finBitEncoding_encode]
    calc
      (List.ofFn fun index : Fin (n + 1) =>
          natBitEncoding.encode
            (publicScopeRoutePerm input.val.1 (n + 1)
              input.property index).val) =
          (List.ofFn fun index : Fin (n + 1) =>
            (publicScopeRoutePerm input.val.1 (n + 1)
              input.property index).val).map
                natBitEncoding.encode := by
            rw [List.map_ofFn]
            rfl
      _ = row.map natBitEncoding.encode := by rw [hrow]
  rw [hcell]
  exact listBitEncoding_encode_map_of_encode_eq
    natBitEncoding bitstringEncoding natBitEncoding.encode
      (by intro value; rfl) row

/-- Raw bits for the width tag and the complete canonical row. -/
noncomputable def publicScopeRouteRawTableProgram :
    Program (RawConstraint × ℕ) (ℕ × List ℕ)
      (prodBitEncoding RawConstraint.bitEncoding unaryNatBitEncoding)
      (prodBitEncoding natBitEncoding
        (listBitEncoding natBitEncoding)) := by
  let R := RawConstraint.bitEncoding
  let U := unaryNatBitEncoding
  let item := projectFirst R U
  let n := projectSecond R U
  let width := successorUnary.comp n
  let row := publicScopeRouteRowProgram.comp (item.fanout width)
  exact (unaryToBinary.comp n).fanout row

/-- The raw table program pairs the width with the scope route row. -/
@[simp] theorem publicScopeRouteRawTableProgram_run
    (item : RawConstraint) (n : ℕ) :
    publicScopeRouteRawTableProgram.run (item, n) =
      (n, publicScopeRouteRow item (n + 1)) := by
  simp [publicScopeRouteRawTableProgram]

/-- The checked public row has byte-for-byte the dependent finite
permutation encoding; this transports the raw standard TM2 witness. -/
noncomputable def publicScopeFinitePermutationTableProgram :
    Program PublicScopeRouteInput FinitePermutationTable
      publicScopeRouteInputBitEncoding
      finitePermutationTableBitEncoding := by
  let raw := publicScopeRouteRawTableProgram
  exact {
    run := PublicScopeRouteInput.toFinitePermutationTable
    outputSize := PolynomialOutputSize.transport_encoding
      Subtype.val PublicScopeRouteInput.toFinitePermutationTable
      (fun _ => rfl)
      (fun input => by
        rw [publicScopeRouteRawTableProgram_run]
        exact (publicScopeRouteTable_encode input).symm)
      raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      Subtype.val PublicScopeRouteInput.toFinitePermutationTable
      (fun _ => rfl)
      (fun input => by
        rw [publicScopeRouteRawTableProgram_run]
        exact (publicScopeRouteTable_encode input).symm)
      raw.polytime }

/-- The table program converts the input to a permutation table. -/
@[simp] theorem publicScopeFinitePermutationTableProgram_run
    (input : PublicScopeRouteInput) :
    publicScopeFinitePermutationTableProgram.run input =
      input.toFinitePermutationTable := rfl

end SymPlGH.Bridge
