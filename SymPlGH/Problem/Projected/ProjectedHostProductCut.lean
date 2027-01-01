module

public import SymPlGH.Problem.Projected.ProjectedHostCornerContext
public import SymPlGH.Problem.Native.NativeHostCornerMoves
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
/-!
# Degree-two replacement in an enclosing paid host

Multiplication may be reassociated at a cut. Entire strips remain
operands, and any strip enclosing the cut acts on the entire
replacement. The original context transports the correction linearly.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH.TwoSorted SymPlGH.CopyPartition
open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I] (H : Matrix I I ℂ)

abbrev ProjectedHostProductCut.regular (side : Bool) := hostRegularVector (checkerboardRegularHost H side)
open ProjectedHostProductCut
abbrev ProjectedHostProductCut.Strip := ArchivedHostStrip (K := ℂ) (regular H)
abbrev ProjectedHostProductCut.eval (strips : ℕ → Strip H) (fringe : ArchivedHostFringe → I → ℂ)
    (colour : LiveHostProjectorMark → I) :=
  LayeredHostProduct.value strips ProjectedHostLeaf.shore (projectedHostLeafRead fringe colour)

/-- The value of a projector leaf is the corner projector at the leaf's colour. -/
theorem projectedHostLeafValue_projector (strips : ℕ → Strip H) (fringe : ArchivedHostFringe → I → ℂ)
    (colour : LiveHostProjectorMark → I) (mark : LiveHostProjectorMark) (choices : List Unit) :
    eval H strips fringe colour (.leaf (some (.inr mark)) choices) =
      if mark.1 then checkerboardColumnProjection H (colour mark)
      else checkerboardRowProjection (colour mark) := by
  change hostRegularVector (checkerboardRegularHost H mark.1) (Pi.single (colour mark) 1) = _
  rw [NativeFringePlacement.regularVector_sum]
  simp [Pi.single_apply,ite_smul]

namespace ProjectedHostCornerContext

variable (strips : ℕ → Strip H) (fringe : ArchivedHostFringe → I → ℂ) (colour : LiveHostProjectorMark → I)

local notation "Eval" => eval H strips fringe colour

/-- An original addressed context acts linearly on a new value at
its hole. Each step uses its whole sibling or saved strip. -/
def valueMap : ProjectedHostCornerContext → Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ
  | .hole _ => LinearMap.id
  | .strip address _ child =>
    let saved := strips address
    letI : Fintype saved.Carrier := saved.finite
    letI : DecidableEq saved.Carrier := saved.equal
    (saved.crossing.whole.block saved.output saved.input).comp (valueMap child)
  | .leftFactor _ child sibling => (LinearMap.mulRight ℂ (Eval sibling)).comp (valueMap child)
  | .rightFactor _ sibling child => (LinearMap.mulLeft ℂ (Eval sibling)).comp (valueMap child)

/-- The value of a filled context is the context's value map applied to the tree value. -/
theorem value_fill (context : ProjectedHostCornerContext) (tree : ProjectedHostTree) :
    Eval (context.fill tree) = context.valueMap H strips fringe colour (Eval tree) := by
  induction context with
  | hole choices => rfl
  | strip address choices child ih =>
    simp only [fill,valueMap,LayeredHostProduct.value,LinearMap.comp_apply,ih]
  | leftFactor choices child sibling ih =>
    simp only [fill,valueMap,LayeredHostProduct.value,LinearMap.comp_apply,LinearMap.mulRight_apply,ih]
  | rightFactor choices sibling child ih =>
    simp only [fill,valueMap,LayeredHostProduct.value,LinearMap.comp_apply,LinearMap.mulLeft_apply,ih]

end ProjectedHostCornerContext

/-- The factors at one product seam. A unary subtree is kept whole. -/
def projectedHostFactors : ProjectedHostTree → List ProjectedHostTree
  | .binary _ _ first last => projectedHostFactors first ++ projectedHostFactors last
  | tree => [tree]

variable (strips : ℕ → Strip H) (fringe : ArchivedHostFringe → I → ℂ) (colour : LiveHostProjectorMark → I)

local notation "Eval" => eval H strips fringe colour

/-- The product of the values of the factors of a projected host tree is the value of the tree. -/
theorem projectedHostFactors_value (tree : ProjectedHostTree) :
    ((projectedHostFactors tree).map Eval).prod = Eval tree := by
  induction tree with
  | leaf tag choices => exact mul_one _
  | unary address choices child ih => exact mul_one _
  | binary tag choices first last left right =>
    simp only [projectedHostFactors,List.map_append,List.prod_append,left,right,LayeredHostProduct.value]

/-- The value of a projected product of trees is the product of their values. -/
theorem projectedProduct_read (trees : List ProjectedHostTree) :
    Eval (projectedProduct trees) = (trees.map Eval).prod := by
  induction trees with
  | nil => rfl
  | cons first rest ih =>
    change Eval first * Eval (projectedProduct rest) = _
    rw [ih]
    rfl

/-- A cut across two literal factors of the same product spine.
Both endpoints retain their original names and hint rows. Every
containing strip is in the common outer context. -/
structure ProjectedHostDegreeTwoCut (tree : ProjectedHostTree)
    (leading centre following : LiveHostProjectorMark) where
  context : ProjectedHostCornerContext
  product : ProjectedHostTree
  outsideBefore : List ProjectedHostTree
  middle : List ProjectedHostTree
  outsideAfter : List ProjectedHostTree
  firstHints : List Unit
  lastHints : List Unit
  insertedAt : tree = context.fill product
  factors : projectedHostFactors product =
    outsideBefore ++ .leaf (some (.inr leading)) firstHints ::
      (middle ++ .leaf (some (.inr following)) lastHints :: outsideAfter)
  centreAt : ∃ hit ∈ projectedHostCornerOccurrences (projectedProduct middle), hit.1 = centre

namespace ProjectedHostDegreeTwoCut

variable {tree : ProjectedHostTree} {leading centre following : LiveHostProjectorMark}
  (cut : ProjectedHostDegreeTwoCut tree leading centre following)

/-- The saved interval still has its centre and all enclosed
strips. Roots and exterior siblings keep their original operands. -/
def saved : ProjectedHostTree := projectedProduct cut.middle

/-- The value of the enclosing host with the cut replaced by `value`: the products outside the cut
    before and after it. -/
def exterior (value : Matrix I I ℂ) : Matrix I I ℂ :=
  ((cut.outsideBefore.map Eval).prod * value) * (cut.outsideAfter.map Eval).prod

/-- The value of the tree is the context map applied to the exterior value of the cut leaf. -/
theorem oldValue :
    Eval tree =
      cut.context.valueMap H strips fringe colour
        (cut.exterior H strips fringe colour
          (Eval (.leaf (some (.inr leading)) cut.firstHints) * Eval cut.saved *
            Eval (.leaf (some (.inr following)) cut.lastHints))) := by
  rw [congrArg Eval cut.insertedAt,ProjectedHostCornerContext.value_fill,
    ← projectedHostFactors_value H strips fringe colour cut.product,cut.factors]
  simp only [exterior, saved, projectedProduct_read, List.map_cons, List.map_append, List.prod_cons, List.prod_append,
      mul_assoc]

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X]
  {pass : Matrix (X × I) (I × X) ℂ}

end ProjectedHostDegreeTwoCut

end SymPlGH.Record
