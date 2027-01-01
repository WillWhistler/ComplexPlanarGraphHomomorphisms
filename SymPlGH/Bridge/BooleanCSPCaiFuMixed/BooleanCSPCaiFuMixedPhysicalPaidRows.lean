module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalLeftInverseTable
public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalRightInverseTable

/-!
# Costed physical row reordering for the mixed CSP writer

The input supplies the padded numeric physical code and unary left
base, right base, and exceptional-occurrence counts. The fixed actual
gadget compiles both local permutations. The output is exactly the
numeric image of the typed planar candidate when those counts come
from the certified source.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

abbrev U_booleanCSPCaiFuMixedPhysicalPaidRows := unaryNatBitEncoding
abbrev Pair_booleanCSPCaiFuMixedPhysicalPaidRows := prodBitEncoding U_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows
abbrev BooleanCSPCaiFuMixedPhysicalPaidRows.Counts := prodBitEncoding Pair_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows
open BooleanCSPCaiFuMixedPhysicalPaidRows
abbrev Input_booleanCSPCaiFuMixedPhysicalPaidRows := prodBitEncoding numericCodeBitEncoding Counts
private abbrev LN := listBitEncoding natBitEncoding

/-- One standard-TM2 program prints both inverse row tables and
reorders the physical numeric code. The three unary dimensions pay
for every output row. -/
noncomputable def PaletteFormalBoundary.physicalMixedRowReorderProgram
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false)) :
    Program (NumericCode × ((ℕ × ℕ) × ℕ)) NumericCode Input_booleanCSPCaiFuMixedPhysicalPaidRows
      numericCodeBitEncoding := by
  let raw : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidRows numericCodeBitEncoding :=
    projectFirst numericCodeBitEncoding Counts
  let counts : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidRows Counts :=
    projectSecond numericCodeBitEncoding Counts
  let bases : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidRows Pair_booleanCSPCaiFuMixedPhysicalPaidRows :=
    (projectFirst Pair_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows).comp counts
  let leftBase : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows :=
    (projectFirst U_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows).comp bases
  let rightBase : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows :=
    (projectSecond U_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows).comp bases
  let occurrence : Program _ _ Input_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows :=
    (projectSecond Pair_booleanCSPCaiFuMixedPhysicalPaidRows U_booleanCSPCaiFuMixedPhysicalPaidRows).comp counts
  let leftTable := actual.physicalLeftInverseTableProgram.comp
    (leftBase.fanout occurrence)
  let rightTable := (numericFixedBlockInverseRowTable
    (Fintype.card actual.toOpenCSPWitness.Constraint)
    actual.physicalToWriterRightSlot).comp
      (rightBase.fanout occurrence)
  exact numericRawRowReorderProgram.comp
    (raw.fanout (leftTable.fanout rightTable))

/-- The row reorder program applies the left and right inverse tables. -/
@[simp] theorem PaletteFormalBoundary.physicalMixedRowReorderProgram_run
    {F : Type} [Field F] {d n : ℕ}
    {palette : Palette F d}
    (actual : PaletteFormalBoundary palette (fun _ : Fin n => false))
    (raw : NumericCode) (leftBase rightBase occurrence : ℕ) :
    actual.physicalMixedRowReorderProgram.run
      (raw, ((leftBase, rightBase), occurrence)) =
    numericRawRowReorderProgram.run
      (raw,
        ((actual.physicalLeftInverseTableProgram).run
          (leftBase, occurrence),
         (numericFixedBlockInverseRowTable
           (Fintype.card actual.toOpenCSPWitness.Constraint)
           actual.physicalToWriterRightSlot).run
            (rightBase, occurrence))) := by
  rfl

/-- On the certified physical source, the paid row printer emits
exactly the padded and permuted planar candidate's numeric code. -/
theorem actualCanonicalMixedCandidate_paidRows_exact
    (Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → Q.K)
    (actual : PaletteFormalBoundary Q.palette
      (fun _ : Fin 3 => false))
    (scalar : Q.K) (hscalar : scalar ≠ 0)
    (htable : ∀ ports : Fin 3 → Fin 2,
      actual.sourceValue ports = scalar * table ports)
    (source : PlaneInput
      (Q.extend [] [caiFuActualTernarySignature table]))
    (selected : RawInstance.CheckedInstance (fixedTableFamily 3))
    (hcount : foreignVertexCount Q.palette
      (canonicalExtendedHost Q []
        [caiFuActualTernarySignature table] source).code =
        selected.val.constraints.length) :
    let padded := actualCanonicalPaddedRaw Q table actual scalar
      hscalar htable source selected
    let ordinaryCount := Fintype.card (CanonicalBaseRightIndex Q
      [caiFuActualTernarySignature table] source)
    actual.physicalMixedRowReorderProgram.run
      (padded.toNumeric,
        ((source.val.left.length, ordinaryCount),
          selected.val.constraints.length)) =
      (actualCanonicalMixedCandidate Q table actual scalar hscalar
        htable source selected hcount).toNumeric := by
  dsimp only
  have hright :
      (numericFixedBlockInverseRowTable
        (Fintype.card actual.toOpenCSPWitness.Constraint)
        actual.physicalToWriterRightSlot).run
          (Fintype.card (CanonicalBaseRightIndex Q
            [caiFuActualTernarySignature table] source),
            selected.val.constraints.length) =
        List.ofFn (fun target : Fin
          (actualCanonicalPaddedRaw Q table actual scalar hscalar
            htable source selected).right.length =>
          ((actualCanonicalFinalRightPerm Q table actual scalar hscalar
            htable source).symm target).val) := by
    rw [← hcount]
    exact actualCanonicalRightInverseTable_exact Q table actual scalar
      hscalar htable source
  rw [actual.physicalMixedRowReorderProgram_run,
    actualCanonicalLeftInverseTable_exact Q table actual scalar hscalar
      htable source selected hcount, hright]
  exact numericRawRowReorderProgram_actualCanonicalMixedCandidate
    Q table actual scalar hscalar htable source selected hcount

end SymPlGH.Bridge
