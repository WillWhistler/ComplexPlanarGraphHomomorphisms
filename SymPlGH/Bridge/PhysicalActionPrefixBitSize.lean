module

public import SymPlGH.Bridge.PhysicalActionPrefixFormula
public import SymPlGH.Bridge.Presented.PresentedMatrixVectorSize

/-!
# Bit size of arbitrary physical action prefixes

The exact prefix matrix-word formula is combined here with the
presented-field matrix-vector height estimate. A raw input row pays
for every one of its decoded entries; missing coordinates contribute
the fixed cost of zero. The degree-dependent action-palette cost
remains explicit in this module.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

/-- Any decoded value of an arbitrary physical feature row is paid
for by that row's complete framed word, plus the fixed encoding of
zero for a missing coordinate. -/
theorem decodePhysicalFeatureRow_size_le
    {d : ℕ} (P : Presentation d)
    {I : Type} [BEq I]
    (order : List I) (raw : List P.K) (i : I) :
    P.bitEncoding.size
        (decodePhysicalFeatureRow order raw i) ≤
      P.bitEncoding.size (0 : P.K) +
        (listBitEncoding P.bitEncoding).size raw := by
  unfold decodePhysicalFeatureRow
  cases h : raw[order.idxOf i]? with
  | none => simp
  | some value =>
      obtain ⟨hindex, hvalue⟩ :=
        List.getElem?_eq_some_iff.mp h
      have hmem : value ∈ raw := by
        rw [← hvalue]
        exact List.getElem_mem hindex
      have hsize := elementSize_le_listBitEncodingSize
        P.bitEncoding hmem
      simpa [h] using
        (hsize.trans (Nat.le_add_left _ _))

/-- A displayed upper bound for each entry after a nonempty action
prefix. The action matrix palette and bounded-feature dimension are
degree dependent and therefore remain visible. -/
noncomputable def physicalActionPrefixEntryBitBound
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (generators : A → Matrix X X P.K)
    (n : ℕ) (raw : List P.K) (prefixLength : ℕ) : ℕ :=
  let I := BoundedMonomialExponent (X × X) n
  let matrices : A → Matrix I I P.K :=
    fun a => (canonicalPrintedActionTable P generators n).entries a
  let E := P.matrixWordEntryBitCost matrices * (prefixLength + 1)
  let V := P.bitEncoding.size (0 : P.K) +
    (listBitEncoding P.bitEncoding).size raw
  2 * (P.dimension *
    (3 * P.bitEncoding.size 0 +
      9 * (1 + Fintype.card I *
        (P.variableProductCost * (E + V + 3) + 1)) + 4) + 1)

/-- Complete framed-state budget after a nonempty physical prefix.
The bounded-feature count is at most the source-paid Cartesian grid. -/
noncomputable def physicalActionPrefixStateBitBound
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (generators : A → Matrix X X P.K)
    (n : ℕ) (raw : List P.K) (prefixLength : ℕ) : ℕ :=
  2 * (2 * (n + 1)) + 1 +
    2 * (((n + 1) ^ Fintype.card (X × X)) *
      (physicalActionPrefixEntryBitBound P generators
        n raw prefixLength + 1) + 1)

/-- The entire serialized state of an arbitrary physical action
prefix has a source-visible bit bound. Only the finite matrix
palette's degree-dependent coefficient cost needs a separate global
polynomial majorant for the generic threaded fold. -/
theorem physicalActionFoldl_arbitrary_state_size_le
    {d : ℕ} (P : Presentation d)
    {X A : Type} [Fintype X] [DecidableEq X]
    [Fintype A] [BEq A] [LawfulBEq A]
    (aEncoding : BitEncoding A)
    (generators : A → Matrix X X P.K)
    (n : ℕ)
    [BEq (BoundedMonomialExponent (X × X) n)]
    [LawfulBEq (BoundedMonomialExponent (X × X) n)]
    [DecidableEq (BoundedMonomialExponent (X × X) n)]
    (raw : List P.K) (a : A) (rest : List A) :
    let state := (a :: rest).foldl
      (fun state letter =>
        (physicalPositiveWordActionStepProgram P aEncoding
          generators).run (state, letter)) (n, raw)
    (prodBitEncoding unaryNatBitEncoding
      (listBitEncoding P.bitEncoding)).size state ≤
      physicalActionPrefixStateBitBound P generators n raw
        (a :: rest).length := by
  classical
  intro state
  have hstate := physicalActionFoldl_arbitrary_matrixWord
    P aEncoding generators n raw a rest
  dsimp only at hstate
  dsimp only [state]
  rw [hstate]
  let order := boundedFeatureCoordinateOrder (C := X × X) n
  let matrices : A → Matrix
      (BoundedMonomialExponent (X × X) n)
      (BoundedMonomialExponent (X × X) n) P.K :=
    fun letter =>
      (canonicalPrintedActionTable P generators n).entries letter
  let M := positiveMatrixWord matrices (a :: rest).reverse
  let v := decodePhysicalFeatureRow order raw
  have hM : ∀ j k,
      P.bitEncoding.size (M j k) ≤
        P.matrixWordEntryBitCost matrices *
          ((a :: rest).length + 1) := by
    intro j k
    simpa only [List.length_reverse] using
      (canonicalActionMatrixWord_entry_size_le
        P generators (a :: rest).reverse j k)
  have hv : ∀ j,
      P.bitEncoding.size (v j) ≤
        P.bitEncoding.size (0 : P.K) +
          (listBitEncoding P.bitEncoding).size raw := by
    intro j
    exact decodePhysicalFeatureRow_size_le P order raw j
  have hrow :
      (listBitEncoding P.bitEncoding).size
        (order.map (Matrix.mulVec M v)) ≤
      2 * (order.length *
        (physicalActionPrefixEntryBitBound P generators n raw
          (a :: rest).length + 1) + 1) := by
    have h := listBitEncoding_size_le P.bitEncoding
      (order.map (Matrix.mulVec M v))
      (physicalActionPrefixEntryBitBound P generators n raw
        (a :: rest).length) (by
        intro value hvalue
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hvalue
        exact presentedMatrix_mulVec_entry_size_le P M v
          (P.matrixWordEntryBitCost matrices *
            ((a :: rest).length + 1))
          (P.bitEncoding.size (0 : P.K) +
            (listBitEncoding P.bitEncoding).size raw)
          hM hv i)
    simpa only [List.length_map] using h
  have hlength : order.length ≤
      (n + 1) ^ Fintype.card (X × X) :=
    boundedFeatureCoordinateOrder_length_le (C := X × X) n
  dsimp only [physicalActionPrefixStateBitBound]
  simp only [prodBitEncoding_size, unaryNatBitEncoding_size]
  exact Nat.add_le_add_left
    (hrow.trans (by gcongr)) _

end SymPlGH.Bridge
