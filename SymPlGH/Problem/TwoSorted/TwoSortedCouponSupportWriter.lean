module

public import SymPlGH.Problem.TwoSorted.TwoSortedCompletedUnionWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedCouponSupport
public import SymPlGH.Complexity.Structured.Conditional
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-! Source-paid edges and flags for the two-center coupon support. -/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

abbrev TwoSortedCouponSupportWriter.NatBits := natBitEncoding
open TwoSortedCouponSupportWriter
abbrev TwoSortedCouponSupportWriter.UnaryBits := unaryNatBitEncoding
abbrev TwoSortedCouponSupportWriter.EdgeBits := prodBitEncoding NatBits NatBits
abbrev TwoSortedCouponSupportWriter.EdgesBits := listBitEncoding EdgeBits
abbrev FlagsBits := listBitEncoding boolBitEncoding
abbrev RootsBits := listBitEncoding NatBits
abbrev TwoSortedCouponSupportWriter.InputBits := prodBitEncoding graphNumericEncoding RootsBits

def anchorCouponEdgeProgram :
    Program ((ℕ × ℕ) × ℕ) (ℕ × ℕ) (prodBitEncoding EdgeBits NatBits) EdgeBits := by
  let counts := projectFirst EdgeBits NatBits
  let anchor := projectSecond EdgeBits NatBits
  let left := (projectFirst NatBits NatBits).comp counts
  let right := (projectSecond NatBits NatBits).comp counts
  let isLeft := lessThan.comp (anchor.fanout left)
  let leftEdge := anchor.fanout right
  let rightEdge := left.fanout (subtract.comp (anchor.fanout left))
  exact (selectByBool EdgeBits).comp (isLeft.fanout (leftEdge.fanout rightEdge))

private theorem anchorCouponEdgeProgram_run (left right anchor : ℕ) :
    anchorCouponEdgeProgram.run ((left, right), anchor) =
      if anchor < left then (anchor, right) else (left, anchor - left) := by
  simp [anchorCouponEdgeProgram]

def numericCouponCountPair :
    Program (GraphCode × List ℕ) (ℕ × ℕ) InputBits EdgeBits := by
  let source := projectFirst graphNumericEncoding RootsBits
  let left := unaryToBinary.comp (GraphCode.leftCountProgram.comp source)
  let right := unaryToBinary.comp (GraphCode.rightCountProgram.comp source)
  exact left.fanout right

def numericCouponExtraEdges :
    Program (GraphCode × List ℕ) (List (ℕ × ℕ)) InputBits EdgesBits := by
  let center := (singletonFramedList EdgeBits).comp numericCouponCountPair
  let roots := projectSecond graphNumericEncoding RootsBits
  let links := (retainedWordRow anchorCouponEdgeProgram).comp (numericCouponCountPair.fanout roots)
  exact (appendFramedList EdgeBits).comp (center.fanout links)

private theorem numericCouponExtraEdges_run (g : GraphCode) (roots : List ℕ) :
    numericCouponExtraEdges.run (g, roots) = (g.leftVertices, g.rightVertices) ::
      roots.map (fun a => if a < g.leftVertices then (a, g.rightVertices)
        else (g.leftVertices, a - g.leftVertices)) := by
  simp [numericCouponExtraEdges, numericCouponCountPair, anchorCouponEdgeProgram_run]

def numericCouponGraph :
    Program (GraphCode × List ℕ) GraphCode InputBits graphNumericEncoding := by
  let source := projectFirst graphNumericEncoding RootsBits
  let left := addUnary.comp ((GraphCode.leftCountProgram.comp source).fanout
    (constant InputBits UnaryBits 1))
  let right := addUnary.comp ((GraphCode.rightCountProgram.comp source).fanout
    (constant InputBits UnaryBits 1))
  let old := GraphCode.edgeRowsProgram.comp source
  let edges := (appendFramedList EdgeBits).comp (old.fanout numericCouponExtraEdges)
  let record := left.fanout (right.fanout edges)
  let graph : GraphCode × List ℕ → GraphCode := fun input =>
    ⟨left.run input, right.run input, edges.run input⟩
  exact Program.ofPolytime _ _ graph (by
    apply PolytimeComputable.transport_encoding (inputMap := id) (raw := record.polytime)
    · intro input
      rfl
    · intro input
      rfl)

/-- Print the enlarged graph, its original edge flags and the flags
for the central edge and each component link in root order. -/
def numericCouponSupportProgram :
    Program (GraphCode × List ℕ) (GraphCode × List Bool) InputBits
      (prodBitEncoding graphNumericEncoding FlagsBits) := by
  let old := GraphCode.edgeRowsProgram.comp (projectFirst graphNumericEncoding RootsBits)
  let oldFlags := (mapFramedList (constant EdgeBits boolBitEncoding false)).comp old
  let newFlags := (mapFramedList (constant EdgeBits boolBitEncoding true)).comp numericCouponExtraEdges
  let flags := (appendFramedList boolBitEncoding).comp (oldFlags.fanout newFlags)
  exact numericCouponGraph.fanout flags

/-- The coupon support program returns the numbered coupon support and flags. -/
theorem numericCouponSupportProgram_run (g : GraphCode) (roots : List ℕ) :
    numericCouponSupportProgram.run (g, roots) =
      (g.numberedCouponSupport roots, g.numberedCouponFlags roots) := by
  simp [numericCouponSupportProgram, numericCouponGraph, numericCouponExtraEdges_run,
    GraphCode.numberedCouponSupport, GraphCode.numberedAnchorEdge, GraphCode.numberedCouponFlags,
    Function.comp_def, List.replicate_succ, constant_run]
  change g.edges.map (fun _ => false) = _
  simp

end SymPlGH.TwoSorted
