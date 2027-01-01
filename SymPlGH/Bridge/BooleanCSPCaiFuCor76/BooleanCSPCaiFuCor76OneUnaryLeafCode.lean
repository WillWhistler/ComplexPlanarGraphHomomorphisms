module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafSchedule

/-!
# Explicit incidence code for repeated original-unary leaves

Original edge identifiers remain the first `E` identifiers. The new
identifier `E+i` belongs to the `i`-th requested leaf in the source
site list. Variable rotations place leaves immediately after their old
site edge, newest first when a site repeats. Constraint rows are the
old right rows followed by one singleton row per requested leaf.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- Embed an old incidence edge in the expanded edge count. -/
def caiFuCor76PowerOldEdge (base : RawCode) (leafCount : ℕ)
    (edge : Fin base.edgeCount) : Fin (base.edgeCount + leafCount) :=
  Fin.castAdd leafCount edge

/-- The new edge of one appended original-unary row. -/
def caiFuCor76PowerNewEdge (base : RawCode) (leafCount : ℕ)
    (index : Fin leafCount) : Fin (base.edgeCount + leafCount) :=
  Fin.natAdd base.edgeCount index

/-- New leaves scheduled at one old occurrence edge, in reverse
insertion order. Repeated surgery at the old dart puts the newest
leaf immediately after it, while numeric right rows retain source
order. -/
def caiFuCor76PowerLeavesAt
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    List (Fin (base.edgeCount + sites.length)) :=
  ((List.finRange sites.length).reverse.filter fun index =>
      sites[index.val] == edge).map
    (caiFuCor76PowerNewEdge base sites.length)

/-- Extend one variable's cyclic incidence row. Every leaf remains
at its source variable, even when the unary's variable occurs more
than once elsewhere in the source CSP. -/
def caiFuCor76PowerLeafLeftRow
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) :
    Row (base.edgeCount + sites.length) where
  label := row.label
  ports := row.ports.flatMap fun edge =>
    caiFuCor76PowerOldEdge base sites.length edge ::
      caiFuCor76PowerLeavesAt base sites edge

/-- An old right row, re-indexed after adding one leaf edge per site. -/
def caiFuCor76PowerLeafOldRightRow
    (base : RawCode) (sites : List (Fin base.edgeCount))
    (row : Row base.edgeCount) :
    Row (base.edgeCount + sites.length) where
  label := row.label
  ports := row.ports.map
    (caiFuCor76PowerOldEdge base sites.length)

/-- Actual encoded incidence code for the numeric unary-power rewrite.
All geometry labels are carried from the source or set to zero; CSP
signature labels remain solely in the numeric constraint word. -/
def caiFuCor76OneUnaryLeafCode
    (code : RawInstance) (base : RawCode) : RawCode :=
  let sites := caiFuCor76OneUnaryLeafSites code base
  { edgeCount := base.edgeCount + sites.length
    left := base.left.map (caiFuCor76PowerLeafLeftRow base sites)
    right := base.right.map (caiFuCor76PowerLeafOldRightRow base sites) ++
      List.ofFn fun index : Fin sites.length =>
        { label := 0,
          ports := [caiFuCor76PowerNewEdge base sites.length index] } }

/-- The one-unary leaf code adds one edge per leaf site. -/
@[simp] theorem caiFuCor76OneUnaryLeafCode_edgeCount
    (code : RawInstance) (base : RawCode) :
    (caiFuCor76OneUnaryLeafCode code base).edgeCount =
      base.edgeCount + (caiFuCor76OneUnaryLeafSites code base).length :=
  rfl

/-- The one-unary leaf code has as many left rows as the base code. -/
@[simp] theorem caiFuCor76OneUnaryLeafCode_left_length
    (code : RawInstance) (base : RawCode) :
    (caiFuCor76OneUnaryLeafCode code base).left.length =
      base.left.length := by
  simp [caiFuCor76OneUnaryLeafCode]

/-- The one-unary leaf code adds one right row per leaf site. -/
@[simp] theorem caiFuCor76OneUnaryLeafCode_right_length
    (code : RawInstance) (base : RawCode) :
    (caiFuCor76OneUnaryLeafCode code base).right.length =
      base.right.length +
        (caiFuCor76OneUnaryLeafSites code base).length := by
  simp [caiFuCor76OneUnaryLeafCode]

/-- Old right arities are unchanged and every appended row is unary. -/
theorem caiFuCor76OneUnaryLeafCode_rightPortLengths
    (code : RawInstance) (base : RawCode) :
    (caiFuCor76OneUnaryLeafCode code base).right.map
        (fun row => row.ports.length) =
      base.right.map (fun row => row.ports.length) ++
        List.replicate
          (caiFuCor76OneUnaryLeafSites code base).length 1 := by
  simp only [caiFuCor76OneUnaryLeafCode, List.map_append,
    List.map_ofFn, List.map_map]
  congr 1
  · simp [Function.comp_def, caiFuCor76PowerLeafOldRightRow]
  · simp [Function.comp_def, List.ofFn_const]

/-- Dummy geometry labels remain zero through the repeated-leaf code. -/
theorem caiFuCor76OneUnaryLeafCode_zeroLabels
    (code : RawInstance) (base : RawCode)
    (hleft : ∀ row ∈ base.left, row.label = 0)
    (hright : ∀ row ∈ base.right, row.label = 0) :
    (∀ row ∈ (caiFuCor76OneUnaryLeafCode code base).left,
      row.label = 0) ∧
    (∀ row ∈ (caiFuCor76OneUnaryLeafCode code base).right,
      row.label = 0) := by
  constructor
  · intro row hmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
    exact hleft old hold
  · intro row hmem
    rcases List.mem_append.mp hmem with hold | hleaf
    · obtain ⟨old, holdOld, rfl⟩ := List.mem_map.mp hold
      exact hright old holdOld
    · obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hleaf
      rfl

end SymPlGH.Bridge
