module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuFourNamedCircleFree
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55CopyHardness
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55OuterClear
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PowerFiniteQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55RegularPaired

/-!
# Both projective orders of the four-port transfer

An actual nonsingular paired transfer pays right EQ₄ by one fixed
scalar power or by the costed infinite-order interpolation. Named
corolla substitution discharges the free-circle hypotheses of the
infinite-order printer while keeping the original palette as oracle.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu SymPlGH.Reduction.Exact

private theorem fourEqualitySignature_eq_copy (K : Type) [Field K] :
    caiFuFourTableSignature (caiFuRightEQFourTable (K := K)) = caiFuCopySignature 4 := by
  unfold caiFuFourTableSignature caiFuCopySignature
  congr 1
  funext word
  unfold caiFuRightEQFourTable
  have equal : (word 0 = word 1 ∧ word 1 = word 2 ∧ word 2 = word 3) ↔
      word = (fun _ => 0) ∨ word = (fun _ => 1) :=
    (by decide : ∀ w : Fin 4 → Fin 2, (w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3) ↔
      w = (fun _ => 0) ∨ w = (fun _ => 1)) word
  by_cases zero : word = (fun _ => 0)
  · simp [zero, show (fun _ : Fin 4 => (0 : Fin 2)) ≠ (fun _ => 1) by decide]
  by_cases one : word = (fun _ => 1)
  · simp [one, show (fun _ : Fin 4 => (1 : Fin 2)) ≠ (fun _ => 0) by decide]
  · simp [equal, zero, one]

private theorem namedInfiniteOrder_structuredHard
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (caps : ActualEqualityCaps P.palette)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (paired : CaiFuFourPairedOnly source.sourceValue)
    (sourceCircleFree : source.gadget.shape.circles = 0)
    (capCircleFree : (caps.cap false).gadget.shape.circles = 0)
    (nonsingular : (caiFuFourOuterBlock source.sourceValue).det ≠ 0)
    (noScalar : ∀ k : ℕ, 0 < k → ∀ scalar : P.K, caiFuFourOuterBlock source.sourceValue ^ k ≠
      scalar • (1 : Matrix (Fin 2) (Fin 2) P.K)) :
    CaiFuStructuredPlanarHard P := by
  let paid (sig : SymPlGH.Statement.Signature P.K 2) :=
    let Q := P.extend [] [sig]
    Nonempty (StructuredFiniteQuery (planeInputBitEncoding Q) (planeInputBitEncoding P)
      (valueBitEncoding Q) (valueBitEncoding P) (planarHolantTarget Q) (planarHolantTarget P))
  have power : paid (caiFuFourTableSignature caiFuRightEQFourTable) :=
    ⟨caiFuFourVirtualEqualityStructuredFiniteQuery P caps source paired sourceCircleFree capCircleFree
      nonsingular noScalar⟩
  obtain ⟨remove⟩ : paid (caiFuCopySignature 4) :=
    (congrArg paid (fourEqualitySignature_eq_copy P.K)).mp power
  let i := res.interpolation
  exact caiFuNonFourthDiagonal_structuredHard_of_rightCopyFourFiniteQuery P res.pin res.binary res.ternary
    i.cap i.scale i.ratio i.scaleNonzero i.ratioNonzero i.ratioFourth i.capValue remove

/-- A nonsingular paired transfer gives structured hardness with the
actual non-fourth-root diagonal and named left parity gates. -/
theorem caiFuTheorem55_paired_structuredHard
    (P : Presentation 2) (res : CaiFuTheorem55Resources P)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin 4 => false))
    (paired : CaiFuFourPairedOnly source.sourceValue)
    (nonsingular : (caiFuFourOuterBlock source.sourceValue).det ≠ 0) :
    CaiFuStructuredPlanarHard P := by
  classical
  by_cases finite : ∃ k : ℕ, 0 < k ∧ ∃ scalar : P.K, caiFuFourOuterBlock source.sourceValue ^ k =
      scalar • (1 : Matrix (Fin 2) (Fin 2) P.K)
  · let i := res.interpolation
    exact caiFuFourFiniteProjectiveOrder_structuredHard P res.pin res.binary res.ternary res.caps source
      paired nonsingular finite i.cap i.scale i.ratio i.scaleNonzero i.ratioNonzero i.ratioFourth i.capValue
  · let sig := caiFuFourTableSignature source.sourceValue
    let Q := P.extend [] [sig]
    obtain ⟨caps, named, same, sourceCircles, capCircles, ⟨remove⟩⟩ :=
      caiFuFourSource_paidCircleFree P res.caps res.binary source
    have namedPaired : CaiFuFourPairedOnly (K := P.K) named.sourceValue := by
      rw [same]
      exact paired
    have namedNonsingular : (caiFuFourOuterBlock (K := P.K) named.sourceValue).det ≠ 0 := by
      rw [same]
      exact nonsingular
    have noScalar (k : ℕ) (positive : 0 < k) (scalar : P.K) : caiFuFourOuterBlock named.sourceValue ^ k ≠
        scalar • (1 : Matrix (Fin 2) (Fin 2) P.K) := by
      rw [same]
      exact fun scalarPower => finite ⟨k, positive, scalar, scalarPower⟩
    exact (namedInfiniteOrder_structuredHard Q (res.extendRight sig) caps named namedPaired
      sourceCircles capCircles namedNonsingular noScalar).of_finite_query remove

/-- The unequal determinant-squares branch of Theorem 5.5, with the
outer block already cleared, pays every intermediate label. -/
theorem CaiFuTheorem55ClearedFourPort.regular_structured_hard {P : Presentation 2}
    (cleared : CaiFuTheorem55ClearedFourPort P)
    (different : caiFuFourOuterDet cleared.source.sourceValue ^ 2 ≠
      caiFuFourInnerDet cleared.source.sourceValue ^ 2) :
    CaiFuStructuredPlanarHard P := by
  let Q := cleared.presentation
  let res := cleared.resources
  let i := res.interpolation
  obtain ⟨z, paired, support, nonsingular, ⟨remove⟩⟩ :=
    caiFuTheorem55RegularCase2_paidPaired Q res.caps res.ternary cleared.source cleared.vacuum cleared.even
      cleared.outerRightZero cleared.outerLeftZero cleared.topNonzero different
      i.cap i.scale i.ratio i.scaleNonzero i.ratioNonzero i.ratioFourth i.capValue
  let sig := guoWilliamsMarkedDiagonalSignature (1 : Q.K) z
  let R := Q.extend [] [sig]
  exact (caiFuTheorem55_paired_structuredHard R (res.extendRight sig) paired support nonsingular).of_finite_query
    (cleared.query.comp remove)

/-- The cleared opposite-determinant diagonal inner block gives the
same paid hard paired transfer after its cyclic turn. -/
theorem CaiFuTheorem55ClearedFourPort.opposite_diagonal_structured_hard {P : Presentation 2}
    (cleared : CaiFuTheorem55ClearedFourPort P)
    (opposite : caiFuFourOuterDet cleared.source.sourceValue = -caiFuFourInnerDet cleared.source.sourceValue)
    (diagonal : CaiFuFourInnerDiagonal cleared.source.sourceValue) :
    CaiFuStructuredPlanarHard P := by
  let Q := cleared.presentation
  let _ : CharZero Q.K := algebraRat.charZero Q.K
  let turned := caiFuFourRotateOne cleared.source
  have read : turned.sourceValue = caiFuFourRotateOneTable cleared.source.sourceValue :=
    funext (caiFuFourRotateOne_value cleared.source)
  have paired : CaiFuFourPairedOnly turned.sourceValue := by
    rw [read]
    exact caiFuFourRotateOne_pairedOnly _ cleared.even cleared.outerRightZero cleared.outerLeftZero diagonal
  have nonsingular : (caiFuFourOuterBlock turned.sourceValue).det ≠ 0 := by
    rw [read]
    exact caiFuFourRotateOne_outerDet_nonzero _ cleared.vacuum cleared.outerRightZero
      cleared.outerLeftZero cleared.topNonzero opposite diagonal
  exact (caiFuTheorem55_paired_structuredHard Q cleared.resources turned paired nonsingular).of_finite_query cleared.query

end SymPlGH.Bridge
