module

public import SymPlGH.Problem.Twin.TwinSplitComputedPathQuery
public import PlanarHom.FisherCodeProgram

/-!
# Numeric occurrence code for a twin-splitting query

An edge-end package position has the address
`position + packageLength * (sideBit + 2 * edgeNumber)`.
The four lists below retain the physical edge families in a fixed order.
They are total list functions on numeric incidence rows; their validity
and cost properties are proved separately.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open PlanarHom.Complexity

/-- Numeric address of one position in one edge-end package. -/
def twinNumericPort (package : TwinMomentPackage)
    (edge position : ℕ) (side : Bool) : ℕ :=
  position + (package.evenDegrees.length + 1) *
    ((if side then 1 else 0) + 2 * edge)

/-- The arithmetic address is a bijection on the declared vertex range. -/
def twinNumericPortEquiv (m : ℕ) (package : TwinMomentPackage) :
    ((Fin m × Bool) × Fin (package.evenDegrees.length + 1)) ≃
      Fin ((m * 2) * (package.evenDegrees.length + 1)) :=
  (Equiv.prodCongr
      ((Equiv.prodCongr (Equiv.refl (Fin m)) finTwoEquiv.symm).trans
        finProdFinEquiv)
      (Equiv.refl _)).trans finProdFinEquiv

/-- The numeric port equivalence sends `((edge, side), position)` to the numeric twin port of
    `edge`, `position` and `side`. -/
@[simp] theorem twinNumericPortEquiv_val (m : ℕ)
    (package : TwinMomentPackage) (edge : Fin m) (side : Bool)
    (position : Fin (package.evenDegrees.length + 1)) :
    (twinNumericPortEquiv m package ((edge, side), position)).val =
      twinNumericPort package edge.val position.val side := by
  cases side <;>
    simp [twinNumericPortEquiv, twinNumericPort,
      finProdFinEquiv, finTwoEquiv, Nat.mul_comm, Nat.mul_left_comm]

abbrev NumericEdge := ℕ × (ℕ × ℕ)

/-- One original-matrix edge for every source edge occurrence. -/
def twinNumericOriginalEdges (m : ℕ) (package : TwinMomentPackage) :
    List NumericEdge :=
  (List.range m).map (fun edge =>
    (twinNumericPort package edge 0 false,
      (twinNumericPort package edge 0 true, 0)))

/-- One class-diagonal edge between consecutive package positions. -/
def twinNumericPackagePaths (m : ℕ) (package : TwinMomentPackage) :
    List NumericEdge :=
  (List.range m).flatMap (fun edge =>
    [false, true].flatMap (fun side =>
      (List.range package.evenDegrees.length).map (fun position =>
        (twinNumericPort package edge position side,
          (twinNumericPort package edge (position + 1) side, 1)))))

/-! The loop template is fixed with the package. Repeated positions
represent distinct loop occurrences. -/

/-- The numeric occurrence code of the loop template of a twin moment package. -/
def twinNumericLoopTemplate (package : TwinMomentPackage) : List ℕ :=
  (List.ofFn (fun position : Fin (package.evenDegrees.length + 1) =>
    List.replicate (package.loopCountAt position) position.val)).flatten

/-- The prescribed number of original-matrix loops at each package
position, with every copy retained as a separate list occurrence. -/
def twinNumericPackageLoops (m : ℕ) (package : TwinMomentPackage) :
    List NumericEdge :=
  (List.range m).flatMap (fun edge =>
    [false, true].flatMap (fun side =>
      (twinNumericLoopTemplate package).map (fun position =>
        (twinNumericPort package edge position side,
          (twinNumericPort package edge position side, 0)))))

/-- Consecutive computed edge ends at a source vertex are joined by a
twin-indicator edge. Defaults only make the function total on malformed
row lists. -/
def twinNumericVertexPaths (package : TwinMomentPackage)
    (rows : PlanarHom.FisherContourOrder.Rows) : List NumericEdge :=
  rows.flatMap (fun row =>
    (List.range (row.length - 1)).map (fun i =>
      let a := row.getD i (0, false)
      let b := row.getD (i + 1) (0, false)
      (twinNumericPort package a.1 0 a.2,
        (twinNumericPort package b.1 0 b.2, 2))))

/-- The fixed three-resource mixed query in explicit numeric order. -/
def twinNumericMixedCode (m : ℕ) (package : TwinMomentPackage)
    (rows : PlanarHom.FisherContourOrder.Rows) : MixedCode where
  vertices := (m * 2) * (package.evenDegrees.length + 1)
  edges := twinNumericOriginalEdges m package ++
    twinNumericPackagePaths m package ++
    twinNumericPackageLoops m package ++
    twinNumericVertexPaths package rows
  unaries := []

end SymPlGH.GHStatement
