module

public import SymPlGH.Problem.TwoSorted.TwoSortedVariableRootedMacroCode
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicSwapWriter
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.UnaryMultiplication
public import SymPlGH.Complexity.Structured.UnaryConversion
public import SymPlGH.Complexity.Structured.UnaryArithmetic
public import Mathlib.Tactic

/-!
# Standard-TM2 writer for fixed rooted bipartite macro families

The source word contains the plane graph and one finite template label per
old vertex. The program computes the new shore sizes and every numbered
macro edge occurrence from that paid label row.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.TwoSorted

open SymPlGH
open SymPlGH.Complexity.Structured

abbrev MacroNatBits := natBitEncoding
abbrev MacroUnaryBits := unaryNatBitEncoding
abbrev MacroEdgeBits := prodBitEncoding MacroNatBits MacroNatBits
abbrev MacroEdgeListBits := listBitEncoding MacroEdgeBits
abbrev MacroHeadersBits :=
  prodBitEncoding MacroNatBits MacroNatBits
abbrev MacroIndexLabelBits (paletteSize : ℕ) :=
  prodBitEncoding MacroNatBits (finBitEncoding paletteSize)
abbrev MacroEntryBits (paletteSize : ℕ) :=
  prodBitEncoding MacroHeadersBits (MacroIndexLabelBits paletteSize)

/-- Numeric edge endpoints before the root index is cast to a checked
vertex. This total formula is the one physically printed by the machine. -/
def RootedBipartiteMacro.leftEdgeNat
    {same opposite edgeCount : ℕ}
    (M : RootedBipartiteMacro same opposite edgeCount)
    (left right root : ℕ) (edge : Fin edgeCount) : ℕ × ℕ :=
  (match M.sameEnd edge with
    | none => root
    | some site => left + root * same + site.val,
   right + root * opposite + (M.oppositeEnd edge).val)

/-- The numbered ends of a macro edge attached at a right root. -/
def RootedBipartiteMacro.rightEdgeNat
    {same opposite edgeCount : ℕ}
    (M : RootedBipartiteMacro same opposite edgeCount)
    (left right root : ℕ) (edge : Fin edgeCount) : ℕ × ℕ :=
  (left + left * same + root * opposite + (M.oppositeEnd edge).val,
   match M.sameEnd edge with
    | none => root
    | some site => right + left * opposite + root * same + site.val)

/-- Left macro edges agree with their numeric form. -/
theorem GraphCode.leftMacroEdge_eq_nat (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (root : Fin g.leftVertices)
    (M : RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) :
    g.leftMacroEdge same opposite edgeCount root M edge =
      M.leftEdgeNat g.leftVertices g.rightVertices root.val edge := rfl

/-- Right macro edges agree with their numeric form. -/
theorem GraphCode.rightMacroEdge_eq_nat (g : GraphCode)
    (same opposite edgeCount : ℕ)
    (root : Fin g.rightVertices)
    (M : RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) :
    g.rightMacroEdge same opposite edgeCount root M edge =
      M.rightEdgeNat g.leftVertices g.rightVertices root.val edge := rfl

def macroSlotHasSame {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) (label : Fin paletteSize) : Bool :=
  (template label).sameEnd edge |>.isSome

def macroSlotSameIndex {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) (label : Fin paletteSize) : ℕ :=
  match (template label).sameEnd edge with
  | none => 0
  | some site => site.val

def macroSlotOppositeIndex {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) (label : Fin paletteSize) : ℕ :=
  ((template label).oppositeEnd edge).val

/-- One fixed local edge, addressed by a physical root number and a
finite template label. Every arithmetic operation is a standard TM2. -/
noncomputable def leftMacroEdgeAtProgram
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) :
    Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (ℕ × ℕ)
      (MacroEntryBits paletteSize) MacroEdgeBits := by
  let headers := projectFirst MacroHeadersBits (MacroIndexLabelBits paletteSize)
  let entry := projectSecond MacroHeadersBits (MacroIndexLabelBits paletteSize)
  let left := (projectFirst MacroNatBits MacroNatBits).comp headers
  let right := (projectSecond MacroNatBits MacroNatBits).comp headers
  let root := (projectFirst MacroNatBits (finBitEncoding paletteSize)).comp entry
  let label := (projectSecond MacroNatBits (finBitEncoding paletteSize)).comp entry
  let hasSame := (ofFiniteDomain (finBitEncoding paletteSize)
    boolBitEncoding (macroSlotHasSame template edge)).comp label
  let sameIndex := (ofFiniteDomain (finBitEncoding paletteSize)
    MacroNatBits (macroSlotSameIndex template edge)).comp label
  let oppositeIndex := (ofFiniteDomain (finBitEncoding paletteSize)
    MacroNatBits (macroSlotOppositeIndex template edge)).comp label
  let rootSame := multiplication.comp
    (root.fanout (constant (MacroEntryBits paletteSize) MacroNatBits same))
  let rootOpposite := multiplication.comp
    (root.fanout (constant (MacroEntryBits paletteSize) MacroNatBits opposite))
  let privateLeft := add.comp
    ((add.comp (left.fanout rootSame)).fanout sameIndex)
  let leftEnd := (selectByBool MacroNatBits).comp
    (hasSame.fanout (privateLeft.fanout root))
  let rightEnd := add.comp
    ((add.comp (right.fanout rootOpposite)).fanout oppositeIndex)
  exact (leftEnd.fanout rightEnd).transport
    (fun input => (template input.2.2).leftEdgeNat
      input.1.1 input.1.2 input.2.1 edge)
    (by
      rintro ⟨⟨l, r⟩, ⟨rootNumber, labelValue⟩⟩
      cases h : (template labelValue).sameEnd edge with
      | none =>
        simp [leftEnd, rightEnd, privateLeft, rootSame,
          rootOpposite, hasSame, sameIndex, oppositeIndex,
          left, right, root, label, headers, entry,
          macroSlotHasSame, macroSlotSameIndex,
          macroSlotOppositeIndex,
          RootedBipartiteMacro.leftEdgeNat, h]
      | some site =>
        simp [leftEnd, rightEnd, privateLeft, rootSame,
          rootOpposite, hasSame, sameIndex, oppositeIndex,
          left, right, root, label, headers, entry,
          macroSlotHasSame, macroSlotSameIndex,
          macroSlotOppositeIndex,
          RootedBipartiteMacro.leftEdgeNat, h])

/-- The right-root version includes both earlier left-root private blocks
in its two shore offsets. -/
noncomputable def rightMacroEdgeAtProgram
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (edge : Fin edgeCount) :
    Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (ℕ × ℕ)
      (MacroEntryBits paletteSize) MacroEdgeBits := by
  let headers := projectFirst MacroHeadersBits (MacroIndexLabelBits paletteSize)
  let entry := projectSecond MacroHeadersBits (MacroIndexLabelBits paletteSize)
  let left := (projectFirst MacroNatBits MacroNatBits).comp headers
  let right := (projectSecond MacroNatBits MacroNatBits).comp headers
  let root := (projectFirst MacroNatBits (finBitEncoding paletteSize)).comp entry
  let label := (projectSecond MacroNatBits (finBitEncoding paletteSize)).comp entry
  let hasSame := (ofFiniteDomain (finBitEncoding paletteSize)
    boolBitEncoding (macroSlotHasSame template edge)).comp label
  let sameIndex := (ofFiniteDomain (finBitEncoding paletteSize)
    MacroNatBits (macroSlotSameIndex template edge)).comp label
  let oppositeIndex := (ofFiniteDomain (finBitEncoding paletteSize)
    MacroNatBits (macroSlotOppositeIndex template edge)).comp label
  let leftSame := multiplication.comp
    (left.fanout (constant (MacroEntryBits paletteSize) MacroNatBits same))
  let leftOpposite := multiplication.comp
    (left.fanout (constant (MacroEntryBits paletteSize) MacroNatBits opposite))
  let rootSame := multiplication.comp
    (root.fanout (constant (MacroEntryBits paletteSize) MacroNatBits same))
  let rootOpposite := multiplication.comp
    (root.fanout (constant (MacroEntryBits paletteSize) MacroNatBits opposite))
  let leftEnd := add.comp
    ((add.comp
      ((add.comp (left.fanout leftSame)).fanout rootOpposite)).fanout
        oppositeIndex)
  let privateRight := add.comp
    ((add.comp
      ((add.comp (right.fanout leftOpposite)).fanout rootSame)).fanout
        sameIndex)
  let rightEnd := (selectByBool MacroNatBits).comp
    (hasSame.fanout (privateRight.fanout root))
  exact (leftEnd.fanout rightEnd).transport
    (fun input => (template input.2.2).rightEdgeNat
      input.1.1 input.1.2 input.2.1 edge)
    (by
      rintro ⟨⟨l, r⟩, ⟨rootNumber, labelValue⟩⟩
      cases h : (template labelValue).sameEnd edge with
      | none =>
        simp [leftEnd, rightEnd, privateRight, leftSame,
          leftOpposite, rootSame, rootOpposite,
          hasSame, sameIndex, oppositeIndex,
          left, right, root, label, headers, entry,
          macroSlotHasSame, macroSlotSameIndex,
          macroSlotOppositeIndex,
          RootedBipartiteMacro.rightEdgeNat, h]
      | some site =>
        simp [leftEnd, rightEnd, privateRight, leftSame,
          leftOpposite, rootSame, rootOpposite,
          hasSame, sameIndex, oppositeIndex,
          left, right, root, label, headers, entry,
          macroSlotHasSame, macroSlotSameIndex,
          macroSlotOppositeIndex,
          RootedBipartiteMacro.rightEdgeNat, h])

/-- A fixed-length rooted row is compiled from one standard-TM2 endpoint
program per local edge occurrence. -/
noncomputable def leftMacroRowProgram
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount) :
    Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (List (ℕ × ℕ))
      (MacroEntryBits paletteSize) MacroEdgeListBits :=
  listFixedPrograms (MacroEntryBits paletteSize) MacroEdgeBits
    (List.ofFn (fun edge : Fin edgeCount =>
      leftMacroEdgeAtProgram template edge))

/-- Running `leftMacroRowProgram` on `(headers, (root, label))` returns `List.ofFn (fun edge : Fin
    edgeCount => (template label).leftEdgeNat headers.1 headers.2 root edge)`. -/
@[simp] theorem leftMacroRowProgram_run
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (headers : ℕ × ℕ) (root : ℕ) (label : Fin paletteSize) :
    (leftMacroRowProgram template).run (headers, (root, label)) =
      List.ofFn (fun edge : Fin edgeCount =>
        (template label).leftEdgeNat headers.1 headers.2 root edge) := by
  simp [leftMacroRowProgram, listFixedPrograms_run, List.map_ofFn]
  funext edge
  rfl

/-- The polynomial-time program sending `(headers, (root, label))` to `List.ofFn (fun edge : Fin
    edgeCount => (template label).rightEdgeNat headers.1 headers.2 root edge)`. -/
noncomputable def rightMacroRowProgram
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount) :
    Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (List (ℕ × ℕ))
      (MacroEntryBits paletteSize) MacroEdgeListBits :=
  listFixedPrograms (MacroEntryBits paletteSize) MacroEdgeBits
    (List.ofFn (fun edge : Fin edgeCount =>
      rightMacroEdgeAtProgram template edge))

/-- Running `rightMacroRowProgram` on `(headers, (root, label))` returns `List.ofFn (fun edge : Fin
    edgeCount => (template label).rightEdgeNat headers.1 headers.2 root edge)`. -/
@[simp] theorem rightMacroRowProgram_run
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (headers : ℕ × ℕ) (root : ℕ) (label : Fin paletteSize) :
    (rightMacroRowProgram template).run (headers, (root, label)) =
      List.ofFn (fun edge : Fin edgeCount =>
        (template label).rightEdgeNat headers.1 headers.2 root edge) := by
  simp [rightMacroRowProgram, listFixedPrograms_run, List.map_ofFn]
  funext edge
  rfl

/-- Concatenate the root-major left rows for an explicitly paid label list. -/
def labelledLeftMacroEdges
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (headers : ℕ × ℕ) (labels : List (Fin paletteSize)) :
    List (ℕ × ℕ) :=
  (labels.mapIdx fun root label =>
    List.ofFn (fun edge : Fin edgeCount =>
      (template label).leftEdgeNat headers.1 headers.2 root edge)).flatten

/-- The polynomial-time program sending `(headers, labels)` to `labelledLeftMacroEdges template
    headers labels`. -/
noncomputable def labelledLeftMacroEdgesProgram
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount) :
    Program ((ℕ × ℕ) × List (Fin paletteSize)) (List (ℕ × ℕ))
      (prodBitEncoding MacroHeadersBits
        (listBitEncoding (finBitEncoding paletteSize)))
      MacroEdgeListBits :=
  (flattenFramedList MacroEdgeBits).comp
    ((retainedWordRow (leftMacroRowProgram template)).comp
      ((Program.identity MacroHeadersBits).parallel
        (enumerateFramedList (finBitEncoding paletteSize))))

/-- Running `labelledLeftMacroEdgesProgram` on `(headers, labels)` returns `labelledLeftMacroEdges
    template headers labels`. -/
@[simp] theorem labelledLeftMacroEdgesProgram_run
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (headers : ℕ × ℕ) (labels : List (Fin paletteSize)) :
    (labelledLeftMacroEdgesProgram template).run (headers, labels) =
      labelledLeftMacroEdges template headers labels := by
  simp [labelledLeftMacroEdgesProgram, labelledLeftMacroEdges,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext index
  simp

/-- The numbered edges of the macros attached at the right roots according to their labels. -/
def labelledRightMacroEdges
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (headers : ℕ × ℕ) (labels : List (Fin paletteSize)) :
    List (ℕ × ℕ) :=
  (labels.mapIdx fun root label =>
    List.ofFn (fun edge : Fin edgeCount =>
      (template label).rightEdgeNat headers.1 headers.2 root edge)).flatten

/-- The polynomial-time program sending `(headers, labels)` to `labelledRightMacroEdges template
    headers labels`. -/
noncomputable def labelledRightMacroEdgesProgram
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount) :
    Program ((ℕ × ℕ) × List (Fin paletteSize)) (List (ℕ × ℕ))
      (prodBitEncoding MacroHeadersBits
        (listBitEncoding (finBitEncoding paletteSize)))
      MacroEdgeListBits :=
  (flattenFramedList MacroEdgeBits).comp
    ((retainedWordRow (rightMacroRowProgram template)).comp
      ((Program.identity MacroHeadersBits).parallel
        (enumerateFramedList (finBitEncoding paletteSize))))

/-- Running `labelledRightMacroEdgesProgram` on `(headers, labels)` returns
    `labelledRightMacroEdges template headers labels`. -/
@[simp] theorem labelledRightMacroEdgesProgram_run
    {paletteSize same opposite edgeCount : ℕ}
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (headers : ℕ × ℕ) (labels : List (Fin paletteSize)) :
    (labelledRightMacroEdgesProgram template).run (headers, labels) =
      labelledRightMacroEdges template headers labels := by
  simp [labelledRightMacroEdgesProgram, labelledRightMacroEdges,
    List.mapIdx_eq_ofFn, List.map_ofFn]
  congr 1
  apply List.ofFn_inj.mpr
  funext index
  simp

/-- With one label per old left vertex, the physically generated row is
the exact numbered `attachFamily` row. -/
theorem labelledLeftMacroEdges_ofFn
    {paletteSize same opposite edgeCount : ℕ}
    (g : GraphCode)
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (labels : Fin g.leftVertices → Fin paletteSize) :
    labelledLeftMacroEdges template (g.leftVertices, g.rightVertices)
      (List.ofFn labels) =
      g.leftMacroEdges same opposite edgeCount (fun root => template (labels root)) := by
  rw [g.leftMacroEdges_eq_flatten]
  unfold labelledLeftMacroEdges
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext root
  apply List.ofFn_inj.mpr
  funext edge
  simp [g.leftMacroEdge_eq_nat]

/-- Labelled right macro edges are the right macro edges of the labelled templates. -/
theorem labelledRightMacroEdges_ofFn
    {paletteSize same opposite edgeCount : ℕ}
    (g : GraphCode)
    (template : Fin paletteSize →
      RootedBipartiteMacro same opposite edgeCount)
    (labels : Fin g.rightVertices → Fin paletteSize) :
    labelledRightMacroEdges template (g.leftVertices, g.rightVertices)
      (List.ofFn labels) =
      g.rightMacroEdges same opposite edgeCount (fun root => template (labels root)) := by
  rw [g.rightMacroEdges_eq_flatten]
  unfold labelledRightMacroEdges
  rw [List.mapIdx_eq_ofFn]
  simp only [List.length_ofFn]
  apply congrArg List.flatten
  apply List.ofFn_inj.mpr
  funext root
  apply List.ofFn_inj.mpr
  funext edge
  simp [g.rightMacroEdge_eq_nat]

/-- The left assignment equivalence reads old left colours. -/
@[simp] theorem GraphCode.macroLeftAssignmentEquiv_old
    (g : GraphCode) (same opposite : ℕ) (Colours : Type)
    (assignment : Fin (g.macroLeftVertices same opposite) → Colours)
    (root : Fin g.leftVertices) :
    (g.macroLeftAssignmentEquiv same opposite Colours assignment).1 root =
      assignment ⟨root.val, by
        dsimp [GraphCode.macroLeftVertices]
        omega⟩ := rfl

/-- The right assignment equivalence reads old right colours. -/
@[simp] theorem GraphCode.macroRightAssignmentEquiv_old
    (g : GraphCode) (same opposite : ℕ) (Colours : Type)
    (assignment : Fin (g.macroRightVertices same opposite) → Colours)
    (root : Fin g.rightVertices) :
    (g.macroRightAssignmentEquiv same opposite Colours assignment).1 root =
      assignment ⟨root.val, by
        dsimp [GraphCode.macroRightVertices]
        omega⟩ := rfl

/-- The left assignment equivalence reads same-shore left macro colours. -/
@[simp] theorem GraphCode.macroLeftAssignmentEquiv_leftSame
    (g : GraphCode) (same opposite : ℕ) (Colours : Type)
    (assignment : Fin (g.macroLeftVertices same opposite) → Colours)
    (root : Fin g.leftVertices) (site : Fin same) :
    (g.macroLeftAssignmentEquiv same opposite Colours assignment).2.1
        (root, site) =
      assignment ⟨g.leftMacroSame same opposite root site,
        g.leftMacroSame_lt same opposite root site⟩ := by
  apply congrArg assignment
  apply Fin.ext
  change (Fin.castAdd (g.rightVertices * opposite)
    (Fin.natAdd g.leftVertices (finProdFinEquiv (root, site)))).val =
      g.leftMacroSame same opposite root site
  simp [GraphCode.leftMacroSame, finProdFinEquiv, Nat.mul_comm, Nat.add_comm]
  omega

/-- The left assignment equivalence reads opposite-shore right macro colours. -/
@[simp] theorem GraphCode.macroLeftAssignmentEquiv_rightOpposite
    (g : GraphCode) (same opposite : ℕ) (Colours : Type)
    (assignment : Fin (g.macroLeftVertices same opposite) → Colours)
    (root : Fin g.rightVertices) (site : Fin opposite) :
    (g.macroLeftAssignmentEquiv same opposite Colours assignment).2.2
        (root, site) =
      assignment ⟨g.rightMacroOpposite same opposite root site,
        g.rightMacroOpposite_lt same opposite root site⟩ := by
  apply congrArg assignment
  apply Fin.ext
  change (Fin.natAdd (g.leftVertices + g.leftVertices * same)
    (finProdFinEquiv (root, site))).val =
      g.rightMacroOpposite same opposite root site
  simp [GraphCode.rightMacroOpposite, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm]
  omega

/-- The right assignment equivalence reads opposite-shore left macro colours. -/
@[simp] theorem GraphCode.macroRightAssignmentEquiv_leftOpposite
    (g : GraphCode) (same opposite : ℕ) (Colours : Type)
    (assignment : Fin (g.macroRightVertices same opposite) → Colours)
    (root : Fin g.leftVertices) (site : Fin opposite) :
    (g.macroRightAssignmentEquiv same opposite Colours assignment).2.1
        (root, site) =
      assignment ⟨g.leftMacroOpposite same opposite root site,
        g.leftMacroOpposite_lt same opposite root site⟩ := by
  apply congrArg assignment
  apply Fin.ext
  change (Fin.castAdd (g.rightVertices * same)
    (Fin.natAdd g.rightVertices (finProdFinEquiv (root, site)))).val =
      g.leftMacroOpposite same opposite root site
  simp [GraphCode.leftMacroOpposite, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm]
  omega

/-- The right assignment equivalence reads same-shore right macro colours. -/
@[simp] theorem GraphCode.macroRightAssignmentEquiv_rightSame
    (g : GraphCode) (same opposite : ℕ) (Colours : Type)
    (assignment : Fin (g.macroRightVertices same opposite) → Colours)
    (root : Fin g.rightVertices) (site : Fin same) :
    (g.macroRightAssignmentEquiv same opposite Colours assignment).2.2
        (root, site) =
      assignment ⟨g.rightMacroSame same opposite root site,
        g.rightMacroSame_lt same opposite root site⟩ := by
  apply congrArg assignment
  apply Fin.ext
  change (Fin.natAdd (g.rightVertices + g.leftVertices * opposite)
    (finProdFinEquiv (root, site))).val =
      g.rightMacroSame same opposite root site
  simp [GraphCode.rightMacroSame, finProdFinEquiv,
    Nat.mul_comm, Nat.add_comm]
  omega

abbrev MacroGraphTuple :=
  ℕ × (ℕ × List (ℕ × ℕ))
abbrev MacroGraphTupleBits :=
  prodBitEncoding MacroUnaryBits
    (prodBitEncoding MacroUnaryBits MacroEdgeListBits)
abbrev MacroLabelListsBits (leftPalette rightPalette : ℕ) :=
  prodBitEncoding
    (listBitEncoding (finBitEncoding leftPalette))
    (listBitEncoding (finBitEncoding rightPalette))
abbrev MacroRecordBits (leftPalette rightPalette : ℕ) :=
  prodBitEncoding MacroGraphTupleBits
    (MacroLabelListsBits leftPalette rightPalette)

/-- The exact numeric graph printed from a source graph and two physically
framed finite-template label rows. -/
def attachLabelledMacroTuple
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (input : MacroGraphTuple ×
      (List (Fin leftPalette) × List (Fin rightPalette))) :
    MacroGraphTuple :=
  let left := input.1.1
  let right := input.1.2.1
  (left + left * same + right * opposite,
    (right + left * opposite + right * same,
      input.1.2.2 ++
        labelledLeftMacroEdges leftTemplate (left, right) input.2.1 ++
        labelledRightMacroEdges rightTemplate (left, right) input.2.2))

abbrev MacroRowsInput (size : ℕ) :=
  prodBitEncoding MacroHeadersBits (listBitEncoding (finBitEncoding size))

noncomputable def assembleMacroTupleProgram
    {leftPalette rightPalette : ℕ} (same opposite : ℕ)
    (leftRows : Program ((ℕ × ℕ) × List (Fin leftPalette)) (List (ℕ × ℕ))
      (MacroRowsInput leftPalette) MacroEdgeListBits)
    (rightRows : Program ((ℕ × ℕ) × List (Fin rightPalette)) (List (ℕ × ℕ))
      (MacroRowsInput rightPalette) MacroEdgeListBits) :
    Program (MacroGraphTuple ×
        (List (Fin leftPalette) × List (Fin rightPalette)))
      MacroGraphTuple
      (MacroRecordBits leftPalette rightPalette) MacroGraphTupleBits := by
  let source := projectFirst MacroGraphTupleBits
    (MacroLabelListsBits leftPalette rightPalette)
  let labels := projectSecond MacroGraphTupleBits
    (MacroLabelListsBits leftPalette rightPalette)
  let leftUnary :=
    (projectFirst MacroUnaryBits
      (prodBitEncoding MacroUnaryBits MacroEdgeListBits)).comp source
  let tail :=
    (projectSecond MacroUnaryBits
      (prodBitEncoding MacroUnaryBits MacroEdgeListBits)).comp source
  let rightUnary :=
    (projectFirst MacroUnaryBits MacroEdgeListBits).comp tail
  let oldEdges :=
    (projectSecond MacroUnaryBits MacroEdgeListBits).comp tail
  let leftLabelProgram :=
    (projectFirst
      (listBitEncoding (finBitEncoding leftPalette))
      (listBitEncoding (finBitEncoding rightPalette))).comp labels
  let rightLabelProgram :=
    (projectSecond
      (listBitEncoding (finBitEncoding leftPalette))
      (listBitEncoding (finBitEncoding rightPalette))).comp labels
  let binaryHeaders :=
    (unaryToBinary.comp leftUnary).fanout
      (unaryToBinary.comp rightUnary)
  let leftEdges :=
    leftRows.comp
      (binaryHeaders.fanout leftLabelProgram)
  let rightEdges :=
    rightRows.comp
      (binaryHeaders.fanout rightLabelProgram)
  let allEdges :=
    (appendFramedList MacroEdgeBits).comp
      (((appendFramedList MacroEdgeBits).comp
        (oldEdges.fanout leftEdges)).fanout rightEdges)
  let leftSame := mulUnary.comp
    (leftUnary.fanout
      (constant (MacroRecordBits leftPalette rightPalette)
        MacroUnaryBits same))
  let rightOpposite := mulUnary.comp
    (rightUnary.fanout
      (constant (MacroRecordBits leftPalette rightPalette)
        MacroUnaryBits opposite))
  let leftCount := addUnary.comp
    ((addUnary.comp (leftUnary.fanout leftSame)).fanout rightOpposite)
  let leftOpposite := mulUnary.comp
    (leftUnary.fanout
      (constant (MacroRecordBits leftPalette rightPalette)
        MacroUnaryBits opposite))
  let rightSame := mulUnary.comp
    (rightUnary.fanout
      (constant (MacroRecordBits leftPalette rightPalette)
        MacroUnaryBits same))
  let rightCount := addUnary.comp
    ((addUnary.comp (rightUnary.fanout leftOpposite)).fanout rightSame)
  exact leftCount.fanout (rightCount.fanout allEdges)

theorem assembleMacroTupleProgram_run
    {leftPalette rightPalette : ℕ} (same opposite : ℕ)
    (leftRows : Program ((ℕ × ℕ) × List (Fin leftPalette)) (List (ℕ × ℕ))
      (MacroRowsInput leftPalette) MacroEdgeListBits)
    (rightRows : Program ((ℕ × ℕ) × List (Fin rightPalette)) (List (ℕ × ℕ))
      (MacroRowsInput rightPalette) MacroEdgeListBits)
    (l r : ℕ) (edges : List (ℕ × ℕ))
    (leftLabels : List (Fin leftPalette)) (rightLabels : List (Fin rightPalette)) :
    (assembleMacroTupleProgram same opposite leftRows rightRows).run
      ((l, (r, edges)), (leftLabels, rightLabels)) =
    (l + l * same + r * opposite, (r + l * opposite + r * same,
      edges ++ leftRows.run ((l, r), leftLabels) ++ rightRows.run ((l, r), rightLabels))) := by
  simp [assembleMacroTupleProgram]

/-- Costed bulk macro printer. The unary shore headers pay for the new
private vertices; each physically framed label pays for one fixed local
edge row. Existing edges are copied as the literal first segment. -/
noncomputable def attachLabelledMacroTupleProgram
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount) :
    Program (MacroGraphTuple ×
        (List (Fin leftPalette) × List (Fin rightPalette)))
      MacroGraphTuple
      (MacroRecordBits leftPalette rightPalette) MacroGraphTupleBits :=
  (assembleMacroTupleProgram same opposite
    (labelledLeftMacroEdgesProgram leftTemplate)
    (labelledRightMacroEdgesProgram rightTemplate)).transport
    (attachLabelledMacroTuple leftTemplate rightTemplate) (by
      rintro ⟨⟨left, right, edges⟩, leftLabels, rightLabels⟩
      simp only [assembleMacroTupleProgram_run, labelledLeftMacroEdgesProgram_run,
        labelledRightMacroEdgesProgram_run, attachLabelledMacroTuple])

/-- Running `attachLabelledMacroTupleProgram` on `input` returns `attachLabelledMacroTuple
    leftTemplate rightTemplate input`. -/
@[simp] theorem attachLabelledMacroTupleProgram_run
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (input : MacroGraphTuple ×
      (List (Fin leftPalette) × List (Fin rightPalette))) :
    (attachLabelledMacroTupleProgram leftTemplate rightTemplate).run input =
      attachLabelledMacroTuple leftTemplate rightTemplate input := rfl

/-- The numeric graph-code result on physically framed template labels. -/
def GraphCode.attachLabelledMacro
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (g : GraphCode)
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (leftLabels : List (Fin leftPalette))
    (rightLabels : List (Fin rightPalette)) : GraphCode where
  leftVertices := g.macroLeftVertices same opposite
  rightVertices := g.macroRightVertices same opposite
  edges := g.edges ++
    labelledLeftMacroEdges leftTemplate
      (g.leftVertices, g.rightVertices) leftLabels ++
    labelledRightMacroEdges rightTemplate
      (g.leftVertices, g.rightVertices) rightLabels

/-- A program on the numeric two-sorted graph encoding; the typed
GraphCode fields are transported from the exact tuple circuit. -/
noncomputable def GraphCode.attachLabelledMacroNumericProgram
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount) :
    Program (GraphCode ×
        (List (Fin leftPalette) × List (Fin rightPalette))) GraphCode
      (prodBitEncoding graphNumericEncoding
        (MacroLabelListsBits leftPalette rightPalette))
      graphNumericEncoding where
  run payload := payload.1.attachLabelledMacro leftTemplate rightTemplate
    payload.2.1 payload.2.2
  outputSize := by
    apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
      (inputMap := fun payload : GraphCode ×
          (List (Fin leftPalette) × List (Fin rightPalette)) =>
        ((payload.1.leftVertices,
          (payload.1.rightVertices, payload.1.edges)), payload.2))
      (function := fun payload : GraphCode ×
          (List (Fin leftPalette) × List (Fin rightPalette)) =>
        payload.1.attachLabelledMacro leftTemplate rightTemplate
          payload.2.1 payload.2.2)
      (raw := (attachLabelledMacroTupleProgram
        leftTemplate rightTemplate).outputSize)
    · intro _; rfl
    · intro _; rfl
  polytime := by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := fun payload : GraphCode ×
          (List (Fin leftPalette) × List (Fin rightPalette)) =>
        ((payload.1.leftVertices,
          (payload.1.rightVertices, payload.1.edges)), payload.2))
      (function := fun payload : GraphCode ×
          (List (Fin leftPalette) × List (Fin rightPalette)) =>
        payload.1.attachLabelledMacro leftTemplate rightTemplate
          payload.2.1 payload.2.2)
      (raw := (attachLabelledMacroTupleProgram
        leftTemplate rightTemplate).polytime)
    · intro _; rfl
    · intro _; rfl

/-- Running `GraphCode.attachLabelledMacroNumericProgram` on `(g, (leftLabels, rightLabels))`
    returns `g.attachLabelledMacro leftTemplate rightTemplate leftLabels rightLabels`. -/
@[simp] theorem GraphCode.attachLabelledMacroNumericProgram_run
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (g : GraphCode) (leftLabels : List (Fin leftPalette))
    (rightLabels : List (Fin rightPalette)) :
    (GraphCode.attachLabelledMacroNumericProgram
      leftTemplate rightTemplate).run
        (g, (leftLabels, rightLabels)) =
      g.attachLabelledMacro leftTemplate rightTemplate
        leftLabels rightLabels := rfl

/-- Attaching labelled macros attaches the macro families of the labels. -/
theorem GraphCode.attachLabelledMacro_ofFn
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (g : GraphCode)
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (leftLabels : Fin g.leftVertices → Fin leftPalette)
    (rightLabels : Fin g.rightVertices → Fin rightPalette) :
    g.attachLabelledMacro leftTemplate rightTemplate
      (List.ofFn leftLabels) (List.ofFn rightLabels) =
    g.attachMacroFamilies same opposite edgeCount
      (fun root => leftTemplate (leftLabels root))
      (fun root => rightTemplate (rightLabels root)) := by
  simp [GraphCode.attachLabelledMacro,
    GraphCode.attachMacroFamilies,
    labelledLeftMacroEdges_ofFn, labelledRightMacroEdges_ofFn]

private theorem ofFn_get_cast {α : Type} (labels : List α)
    (count : ℕ) (hlen : labels.length = count) :
    List.ofFn (fun index : Fin count =>
      labels.get (Fin.cast hlen.symm index)) = labels := by
  subst count
  exact List.ofFn_get labels

/-- Typed source label rows produce precisely the graph whose rooted
family incidence and planarity were proved in the code layer. -/
theorem GraphCode.attachLabelledMacro_ofLengths
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (g : GraphCode)
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (leftLabels : List (Fin leftPalette))
    (rightLabels : List (Fin rightPalette))
    (hleft : leftLabels.length = g.leftVertices)
    (hright : rightLabels.length = g.rightVertices) :
    g.attachLabelledMacro leftTemplate rightTemplate
      leftLabels rightLabels =
    g.attachMacroFamilies same opposite edgeCount
      (fun root => leftTemplate
        (leftLabels.get (Fin.cast hleft.symm root)))
      (fun root => rightTemplate
        (rightLabels.get (Fin.cast hright.symm root))) := by
  let leftAt : Fin g.leftVertices → Fin leftPalette :=
    fun root => leftLabels.get (Fin.cast hleft.symm root)
  let rightAt : Fin g.rightVertices → Fin rightPalette :=
    fun root => rightLabels.get (Fin.cast hright.symm root)
  have hL : List.ofFn leftAt = leftLabels :=
    ofFn_get_cast leftLabels g.leftVertices hleft
  have hR : List.ofFn rightAt = rightLabels :=
    ofFn_get_cast rightLabels g.rightVertices hright
  calc
    g.attachLabelledMacro leftTemplate rightTemplate leftLabels rightLabels =
        g.attachLabelledMacro leftTemplate rightTemplate
          (List.ofFn leftAt) (List.ofFn rightAt) := by rw [hL, hR]
    _ = g.attachMacroFamilies same opposite edgeCount
        (fun root => leftTemplate (leftAt root))
        (fun root => rightTemplate (rightAt root)) :=
      g.attachLabelledMacro_ofFn leftTemplate rightTemplate leftAt rightAt
    _ = _ := rfl

/-- One source-paid finite template label at each old vertex, on either
shore. The two list-length proofs erase from the encoded input word. -/
abbrev LabelledMacroPlaneInput (leftPalette rightPalette : ℕ) :=
  {record : PlaneInput ×
    (List (Fin leftPalette) × List (Fin rightPalette)) //
    record.2.1.length = record.1.val.leftVertices ∧
      record.2.2.length = record.1.val.rightVertices}

/-- The bit encoding of `LabelledMacroPlaneInput leftPalette rightPalette`. -/
noncomputable def labelledMacroPlaneInputBits
    (leftPalette rightPalette : ℕ) :
    BitEncoding (LabelledMacroPlaneInput leftPalette rightPalette) :=
  (prodBitEncoding publicInputBits
    (MacroLabelListsBits leftPalette rightPalette)).restrict
      (fun record =>
        record.2.1.length = record.1.val.leftVertices ∧
          record.2.2.length = record.1.val.rightVertices)

/-- The official plane query, certified by the actual finite rooted
family and the checked incidence equivalence. -/
noncomputable def LabelledMacroPlaneInput.query
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (input : LabelledMacroPlaneInput leftPalette rightPalette)
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (hleft : ∀ label, (leftTemplate label).toLeftRootedGraph.Planar)
    (hright : ∀ label, (rightTemplate label).toRightRootedGraph.Planar) :
    PlaneInput :=
  input.val.1.attachMacroFamilies same opposite edgeCount
    (fun root => leftTemplate
      (input.val.2.1.get (Fin.cast input.property.1.symm root)))
    (fun root => rightTemplate
      (input.val.2.2.get (Fin.cast input.property.2.symm root)))
    (fun _ => hleft _)
    (fun _ => hright _)

/-- The labelled macro query attaches the labelled macros. -/
theorem LabelledMacroPlaneInput.query_val
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (input : LabelledMacroPlaneInput leftPalette rightPalette)
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (hleft : ∀ label, (leftTemplate label).toLeftRootedGraph.Planar)
    (hright : ∀ label, (rightTemplate label).toRightRootedGraph.Planar) :
    (input.query leftTemplate rightTemplate hleft hright).val =
      input.val.1.val.attachLabelledMacro leftTemplate rightTemplate
        input.val.2.1 input.val.2.2 := by
  exact (input.val.1.val.attachLabelledMacro_ofLengths
    leftTemplate rightTemplate input.val.2.1 input.val.2.2
    input.property.1 input.property.2).symm

/-- The standard-TM2 public printer: parse the exact source graph word,
enumerate each finite template label, print all numbered edges, and
serialize the certified plane query. -/
noncomputable def LabelledMacroPlaneInput.queryProgram
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (hleft : ∀ label, (leftTemplate label).toLeftRootedGraph.Planar)
    (hright : ∀ label, (rightTemplate label).toRightRootedGraph.Planar) :
    Program (LabelledMacroPlaneInput leftPalette rightPalette)
      PlaneInput (labelledMacroPlaneInputBits leftPalette rightPalette)
      publicInputBits := by
  let labelBits := MacroLabelListsBits leftPalette rightPalette
  let numeric := (GraphCode.attachLabelledMacroNumericProgram
    leftTemplate rightTemplate).comp
      (PlaneInput.publicToNumericProgram.parallel
        (Program.identity labelBits))
  let raw := GraphCode.numericToPublicProgram.comp numeric
  let restricted := raw.restrictInput
    (predicate := fun record : PlaneInput ×
      (List (Fin leftPalette) × List (Fin rightPalette)) =>
      record.2.1.length = record.1.val.leftVertices ∧
        record.2.2.length = record.1.val.rightVertices)
  let result (input : LabelledMacroPlaneInput leftPalette rightPalette) :
      PlaneInput :=
    input.query leftTemplate rightTemplate hleft hright
  exact {
    run := result
    outputSize := by
      apply SymPlGH.Complexity.PolynomialOutputSize.transport_encoding
        (inputMap := id) (function := result)
        (raw := restricted.outputSize)
      · intro _; rfl
      · intro input
        change SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode
          (input.val.1.val.attachLabelledMacro leftTemplate rightTemplate
            input.val.2.1 input.val.2.2)) =
          SymPlGH.Bridge.encodeAlphabetWord
            (encodeGraphCode (result input).val)
        exact congrArg
          (fun code => SymPlGH.Bridge.encodeAlphabetWord
            (encodeGraphCode code))
          (input.query_val leftTemplate rightTemplate hleft hright).symm
    polytime := by
      apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
        (inputMap := id) (function := result)
        (raw := restricted.polytime)
      · intro _; rfl
      · intro input
        change SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode
          (input.val.1.val.attachLabelledMacro leftTemplate rightTemplate
            input.val.2.1 input.val.2.2)) =
          SymPlGH.Bridge.encodeAlphabetWord
            (encodeGraphCode (result input).val)
        exact congrArg
          (fun code => SymPlGH.Bridge.encodeAlphabetWord
            (encodeGraphCode code))
          (input.query_val leftTemplate rightTemplate hleft hright).symm
  }

/-- The query program writes the graph code with each labelled root expanded by its macro. -/
@[simp] theorem LabelledMacroPlaneInput.queryProgram_run
    {leftPalette rightPalette same opposite edgeCount : ℕ}
    (leftTemplate : Fin leftPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (rightTemplate : Fin rightPalette →
      RootedBipartiteMacro same opposite edgeCount)
    (hleft : ∀ label, (leftTemplate label).toLeftRootedGraph.Planar)
    (hright : ∀ label, (rightTemplate label).toRightRootedGraph.Planar)
    (input : LabelledMacroPlaneInput leftPalette rightPalette) :
    (LabelledMacroPlaneInput.queryProgram
      leftTemplate rightTemplate hleft hright).run input =
    input.query leftTemplate rightTemplate hleft hright := rfl


noncomputable def chooseMacroRowProgram {paletteSize : ℕ}
    (rows : Fin paletteSize →
      Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (List (ℕ × ℕ))
        (MacroEntryBits paletteSize) MacroEdgeListBits) :
    Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (List (ℕ × ℕ))
      (MacroEntryBits paletteSize) MacroEdgeListBits := by
  let label := (projectSecond MacroNatBits (finBitEncoding paletteSize)).comp
    (projectSecond MacroHeadersBits (MacroIndexLabelBits paletteSize))
  let number := (ofFiniteDomain (finBitEncoding paletteSize) MacroNatBits Fin.val).comp label
  let allRows := listFixedPrograms (MacroEntryBits paletteSize) MacroEdgeListBits (List.ofFn rows)
  exact (selectFramedListGetD MacroEdgeListBits []).comp (number.fanout allRows)

theorem chooseMacroRowProgram_run {paletteSize : ℕ}
    (rows : Fin paletteSize →
      Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (List (ℕ × ℕ))
        (MacroEntryBits paletteSize) MacroEdgeListBits)
    (headers : ℕ × ℕ) (root : ℕ) (label : Fin paletteSize) :
    (chooseMacroRowProgram rows).run (headers, (root, label)) =
      (rows label).run (headers, (root, label)) := by
  simp [chooseMacroRowProgram, List.map_ofFn, label.isLt]

noncomputable def labelledVariableRowsProgram {paletteSize : ℕ}
    (row : Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (List (ℕ × ℕ))
      (MacroEntryBits paletteSize) MacroEdgeListBits) :
    Program ((ℕ × ℕ) × List (Fin paletteSize)) (List (ℕ × ℕ))
      (MacroRowsInput paletteSize) MacroEdgeListBits :=
  (flattenFramedList MacroEdgeBits).comp
    ((retainedWordRow row).comp
      ((Program.identity MacroHeadersBits).parallel
        (enumerateFramedList (finBitEncoding paletteSize))))

theorem labelledVariableRowsProgram_run {paletteSize : ℕ}
    (row : Program ((ℕ × ℕ) × (ℕ × Fin paletteSize)) (List (ℕ × ℕ))
      (MacroEntryBits paletteSize) MacroEdgeListBits)
    (headers : ℕ × ℕ) (labels : List (Fin paletteSize)) :
    (labelledVariableRowsProgram row).run (headers, labels) =
      (labels.mapIdx (fun i label => row.run (headers, (i, label)))).flatten := by
  simp [labelledVariableRowsProgram, List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]

def leftVariableRows {paletteSize same opposite : ℕ}
    (template : Fin paletteSize → VariableRootedBipartiteMacro same opposite)
    (headers : ℕ × ℕ) (labels : List (Fin paletteSize)) : List (ℕ × ℕ) :=
  (labels.mapIdx fun i label => List.ofFn (fun e : Fin (template label).1 =>
    (template label).2.leftEdgeNat headers.1 headers.2 i e)).flatten

def rightVariableRows {paletteSize same opposite : ℕ}
    (template : Fin paletteSize → VariableRootedBipartiteMacro same opposite)
    (headers : ℕ × ℕ) (labels : List (Fin paletteSize)) : List (ℕ × ℕ) :=
  (labels.mapIdx fun i label => List.ofFn (fun e : Fin (template label).1 =>
    (template label).2.rightEdgeNat headers.1 headers.2 i e)).flatten

noncomputable def leftVariableRowsProgram {paletteSize same opposite : ℕ}
    (template : Fin paletteSize → VariableRootedBipartiteMacro same opposite) :
    Program ((ℕ × ℕ) × List (Fin paletteSize)) (List (ℕ × ℕ))
      (MacroRowsInput paletteSize) MacroEdgeListBits :=
  (labelledVariableRowsProgram (chooseMacroRowProgram fun label =>
    leftMacroRowProgram (fun _ => (template label).2))).transport
    (fun input => leftVariableRows template input.1 input.2) (by
      rintro ⟨headers, labels⟩
      simp only [labelledVariableRowsProgram_run, chooseMacroRowProgram_run,
        leftMacroRowProgram_run, leftVariableRows])

noncomputable def rightVariableRowsProgram {paletteSize same opposite : ℕ}
    (template : Fin paletteSize → VariableRootedBipartiteMacro same opposite) :
    Program ((ℕ × ℕ) × List (Fin paletteSize)) (List (ℕ × ℕ))
      (MacroRowsInput paletteSize) MacroEdgeListBits :=
  (labelledVariableRowsProgram (chooseMacroRowProgram fun label =>
    rightMacroRowProgram (fun _ => (template label).2))).transport
    (fun input => rightVariableRows template input.1 input.2) (by
      rintro ⟨headers, labels⟩
      simp only [labelledVariableRowsProgram_run, chooseMacroRowProgram_run,
        rightMacroRowProgram_run, rightVariableRows])

/-- Number the selected edge lists while retaining the original graph prefix. -/
def GraphCode.attachLabelledVariableMacro
    {leftPalette rightPalette same opposite : ℕ} (g : GraphCode)
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite)
    (leftLabels : List (Fin leftPalette)) (rightLabels : List (Fin rightPalette)) : GraphCode where
  leftVertices := g.macroLeftVertices same opposite
  rightVertices := g.macroRightVertices same opposite
  edges := g.edges ++ leftVariableRows left (g.leftVertices, g.rightVertices) leftLabels ++
    rightVariableRows right (g.leftVertices, g.rightVertices) rightLabels

/-- The selected macro row may have any of the fixed menu's lengths. -/
noncomputable def GraphCode.attachLabelledVariableMacroNumericProgram
    {leftPalette rightPalette same opposite : ℕ}
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite) :
    Program (GraphCode × (List (Fin leftPalette) × List (Fin rightPalette))) GraphCode
      (prodBitEncoding graphNumericEncoding (MacroLabelListsBits leftPalette rightPalette))
      graphNumericEncoding :=
  Program.ofPolytime _ _
    (fun input => input.1.attachLabelledVariableMacro left right input.2.1 input.2.2) (by
      apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
        (inputMap := fun payload : GraphCode ×
          (List (Fin leftPalette) × List (Fin rightPalette)) =>
          ((payload.1.leftVertices, (payload.1.rightVertices, payload.1.edges)), payload.2))
        (raw := (assembleMacroTupleProgram same opposite
          (leftVariableRowsProgram left) (rightVariableRowsProgram right)).polytime)
      · intro _; rfl
      · rintro ⟨g, leftLabels, rightLabels⟩
        rw [assembleMacroTupleProgram_run]
        rfl)

/-- Running `GraphCode.attachLabelledVariableMacroNumericProgram` on `(g, (leftLabels,
    rightLabels))` returns `g.attachLabelledVariableMacro left right leftLabels rightLabels`. -/
@[simp] theorem GraphCode.attachLabelledVariableMacroNumericProgram_run
    {leftPalette rightPalette same opposite : ℕ}
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite)
    (g : GraphCode) (leftLabels : List (Fin leftPalette))
    (rightLabels : List (Fin rightPalette)) :
    (GraphCode.attachLabelledVariableMacroNumericProgram left right).run
        (g, (leftLabels, rightLabels)) =
      g.attachLabelledVariableMacro left right leftLabels rightLabels := rfl

private theorem mapIdx_eq_ofFn_of_length {α β : Type*} {n : ℕ} (labels : List α)
    (hlen : labels.length = n) (map : ℕ → α → β) :
    labels.mapIdx map = List.ofFn (fun index : Fin n =>
      map index.val (labels.get (Fin.cast hlen.symm index))) := by
  subst n
  rw [List.mapIdx_eq_ofFn]
  rfl

/-- Attaching labelled variable macros attaches the variable macro families of the labels. -/
theorem GraphCode.attachLabelledVariableMacro_ofLengths
    {leftPalette rightPalette same opposite : ℕ} (g : GraphCode)
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite)
    (ls : List (Fin leftPalette)) (rs : List (Fin rightPalette))
    (hleft : ls.length = g.leftVertices) (hright : rs.length = g.rightVertices) :
    g.attachLabelledVariableMacro left right ls rs =
      g.attachVariableMacroFamilies
        (fun i => left (ls.get (Fin.cast hleft.symm i)))
        (fun i => right (rs.get (Fin.cast hright.symm i))) := by
  simp only [attachLabelledVariableMacro, attachVariableMacroFamilies, leftVariableRows,
    rightVariableRows, mapIdx_eq_ofFn_of_length ls hleft,
    mapIdx_eq_ofFn_of_length rs hright, List.append_assoc]
  rfl

/-- Select the rooted attachment at each old vertex by its literal label. -/
noncomputable def LabelledMacroPlaneInput.variableQuery
    {leftPalette rightPalette same opposite : ℕ}
    (input : LabelledMacroPlaneInput leftPalette rightPalette)
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite)
    (hleft : ∀ i, (left i).2.toLeftRootedGraph.Planar)
    (hright : ∀ i, (right i).2.toRightRootedGraph.Planar) : PlaneInput :=
  input.val.1.attachVariableMacroFamilies
    (fun i => left (input.val.2.1.get (Fin.cast input.property.1.symm i)))
    (fun i => right (input.val.2.2.get (Fin.cast input.property.2.symm i)))
    (fun _ => hleft _) (fun _ => hright _)

/-- The variable macro query attaches the labelled variable macros. -/
theorem LabelledMacroPlaneInput.variableQuery_val
    {leftPalette rightPalette same opposite : ℕ}
    (input : LabelledMacroPlaneInput leftPalette rightPalette)
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite)
    (hleft : ∀ i, (left i).2.toLeftRootedGraph.Planar)
    (hright : ∀ i, (right i).2.toRightRootedGraph.Planar) :
    (input.variableQuery left right hleft hright).val =
      input.val.1.val.attachLabelledVariableMacro left right input.val.2.1 input.val.2.2 :=
  (input.val.1.val.attachLabelledVariableMacro_ofLengths left right input.val.2.1
    input.val.2.2 input.property.1 input.property.2).symm

/-- Print the official plane query from paid labels and variable edge rows. -/
noncomputable def LabelledMacroPlaneInput.variableQueryProgram
    {leftPalette rightPalette same opposite : ℕ}
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite)
    (hleft : ∀ i, (left i).2.toLeftRootedGraph.Planar)
    (hright : ∀ i, (right i).2.toRightRootedGraph.Planar) :
    Program (LabelledMacroPlaneInput leftPalette rightPalette) PlaneInput
      (labelledMacroPlaneInputBits leftPalette rightPalette) publicInputBits := by
  let numeric := (GraphCode.attachLabelledVariableMacroNumericProgram left right).comp
    (PlaneInput.publicToNumericProgram.parallel
      (Program.identity (MacroLabelListsBits leftPalette rightPalette)))
  let raw := (GraphCode.numericToPublicProgram.comp numeric).restrictInput
    (predicate := fun p => p.2.1.length = p.1.val.leftVertices ∧
      p.2.2.length = p.1.val.rightVertices)
  exact Program.ofPolytime _ _
    (fun input : LabelledMacroPlaneInput leftPalette rightPalette =>
      input.variableQuery left right hleft hright) (by
    apply SymPlGH.Complexity.PolytimeComputable.transport_encoding
      (inputMap := id) (raw := raw.polytime)
    · intro _; rfl
    · intro input
      change SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode
        (input.val.1.val.attachLabelledVariableMacro left right input.val.2.1 input.val.2.2)) =
        SymPlGH.Bridge.encodeAlphabetWord (encodeGraphCode
          (LabelledMacroPlaneInput.variableQuery input left right hleft hright).val)
      rw [LabelledMacroPlaneInput.variableQuery_val input left right hleft hright])

/-- Running `LabelledMacroPlaneInput.variableQueryProgram` on `input` returns `input.variableQuery
    left right hleft hright`. -/
@[simp] theorem LabelledMacroPlaneInput.variableQueryProgram_run
    {leftPalette rightPalette same opposite : ℕ}
    (left : Fin leftPalette → VariableRootedBipartiteMacro same opposite)
    (right : Fin rightPalette → VariableRootedBipartiteMacro same opposite)
    (hleft : ∀ i, (left i).2.toLeftRootedGraph.Planar)
    (hright : ∀ i, (right i).2.toRightRootedGraph.Planar)
    (input : LabelledMacroPlaneInput leftPalette rightPalette) :
    (LabelledMacroPlaneInput.variableQueryProgram left right hleft hright).run input =
      input.variableQuery left right hleft hright := rfl

private def numberedMacroPrototype : RootedBipartiteMacro 1 2 2 where
  sameEnd edge := if edge.val = 0 then none else some 0
  oppositeEnd edge := if edge.val = 0 then 0 else 1

private def numberedMacroPrototypeSource : GraphCode where
  leftVertices := 2
  rightVertices := 1
  edges := [(0, 0)]

/-- One old edge, one originally isolated left vertex, and one macro at
each old vertex. The old occurrence remains first; all six new endpoints
land in their declared disjoint blocks. -/
example :
    (numberedMacroPrototypeSource.attachMacroFamilies 1 2 2
      (fun _ => numberedMacroPrototype)
      (fun _ => numberedMacroPrototype)).edges =
      [(0, 0), (0, 1), (2, 2), (1, 3),
       (3, 4), (4, 0), (5, 5)] := by
  decide

end SymPlGH.TwoSorted
