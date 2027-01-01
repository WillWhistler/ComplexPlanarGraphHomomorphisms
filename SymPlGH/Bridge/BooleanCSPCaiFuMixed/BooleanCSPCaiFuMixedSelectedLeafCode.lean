module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedSelectedLeafSitesProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafLeftIncidence

/-!
# Explicit physical incidence code for selected exceptional leaves

Old edge IDs are retained. The `i`-th selected site receives the
new edge `E+i`; its variable-row position follows the physical
marker surgery order. Ordinary right rows and all their edge IDs
remain intact, while one singleton right row is appended per
exceptional port.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP

/-- The actual enlarged raw incidence code for selected unary leaves.
The geometry labels are zero on new unary rows; signature labels live
in the accompanying numeric CSP word. -/
def caiFuMixedSelectedLeafCode
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) : RawCode :=
  let sites := caiFuMixedSelectedLeafSites code base exceptionalLabel
  { edgeCount := base.edgeCount + sites.length
    left := base.left.map (caiFuCor76PowerLeafLeftRow base sites)
    right := base.right.map (caiFuCor76PowerLeafOldRightRow base sites) ++
      List.ofFn fun index : Fin sites.length =>
        { label := 0
          ports := [caiFuCor76PowerNewEdge base sites.length index] } }

/-- The selected leaf code adds one edge per leaf site. -/
@[simp] theorem caiFuMixedSelectedLeafCode_edgeCount
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount =
      base.edgeCount +
        (caiFuMixedSelectedLeafSites code base exceptionalLabel).length :=
  rfl

/-- The selected leaf code has as many left rows as the base code. -/
@[simp] theorem caiFuMixedSelectedLeafCode_left_length
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    (caiFuMixedSelectedLeafCode code base exceptionalLabel).left.length =
      base.left.length := by
  simp [caiFuMixedSelectedLeafCode]

/-- The selected leaf code adds one right row per leaf site. -/
@[simp] theorem caiFuMixedSelectedLeafCode_right_length
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    (caiFuMixedSelectedLeafCode code base exceptionalLabel).right.length =
      base.right.length +
        (caiFuMixedSelectedLeafSites code base exceptionalLabel).length := by
  simp [caiFuMixedSelectedLeafCode]

/-- Old right row arities stay fixed; each exceptional port adds a
one-port unary row. Nullary ordinary rows stay nullary. -/
theorem caiFuMixedSelectedLeafCode_rightPortLengths
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    (caiFuMixedSelectedLeafCode code base exceptionalLabel).right.map
        (fun row => row.ports.length) =
      base.right.map (fun row => row.ports.length) ++
        List.replicate
          (caiFuMixedSelectedLeafSites code base exceptionalLabel).length 1 := by
  simp only [caiFuMixedSelectedLeafCode, List.map_append,
    List.map_ofFn, List.map_map]
  congr 1
  · simp [Function.comp_def, caiFuCor76PowerLeafOldRightRow]
  · simp [Function.comp_def, List.ofFn_const]

/-- The expanded right-shore physical port word lists all old edge
IDs first, followed by one fresh ID for each selected site. -/
theorem caiFuMixedSelectedLeafCode_rightPortWord
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    sidePorts (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).right =
      (sidePorts base.right).map
        (caiFuCor76PowerOldEdge base
          (caiFuMixedSelectedLeafSites code base
            exceptionalLabel).length) ++
      List.ofFn (caiFuCor76PowerNewEdge base
        (caiFuMixedSelectedLeafSites code base
          exceptionalLabel).length) := by
  simp only [sidePorts, caiFuMixedSelectedLeafCode,
    List.flatMap_append, caiFuCor76PowerLeafOldRightRow,
    List.flatMap_map, List.map_flatMap]
  congr 1
  let sites := caiFuMixedSelectedLeafSites code base exceptionalLabel
  have hsingle (items : List (Fin sites.length)) :
      (items.map fun index =>
        [caiFuCor76PowerNewEdge base sites.length index]).flatten =
      items.map (caiFuCor76PowerNewEdge base sites.length) := by
    induction items with
    | nil => rfl
    | cons index rest ih => simp [ih]
  simpa [List.ofFn_eq_map, List.flatMap_map,
    List.flatMap_def, List.map_map, Function.comp_def] using
    hsingle (List.finRange sites.length)

/-- Right-major numbering keeps every old edge ID and appends the
selected leaf edge IDs in exactly the source selection order. -/
theorem caiFuMixedSelectedLeafCode_rightMajor
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ)
    (hmajor : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount) :
    (sidePorts (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).right).map Fin.val =
      List.range (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).edgeCount := by
  let sites := caiFuMixedSelectedLeafSites code base exceptionalLabel
  change (sidePorts (caiFuMixedSelectedLeafCode code base
    exceptionalLabel).right).map
      (fun edge : Fin (base.edgeCount + sites.length) => edge.val) =
      List.range (base.edgeCount + sites.length)
  rw [caiFuMixedSelectedLeafCode_rightPortWord, List.map_append]
  have hold : ((sidePorts base.right).map
      (caiFuCor76PowerOldEdge base sites.length)).map Fin.val =
      List.range base.edgeCount := by
    simpa [List.map_map, caiFuCor76PowerOldEdge,
      Function.comp_def] using hmajor
  have hnew : (List.ofFn
      (caiFuCor76PowerNewEdge base sites.length)).map Fin.val =
      (List.range sites.length).map
        (fun index => base.edgeCount + index) := by
    calc
      _ = (List.finRange sites.length).map
          (fun index => base.edgeCount + index.val) := by
            simp only [List.ofFn_eq_map, List.map_map]
            congr 1
      _ = _ := by
        rw [← List.map_coe_finRange_eq_range]
        simp only [List.map_map, Function.comp_def]
  rw [hold, hnew]
  exact (List.range_add).symm

/-- Every new right row is a literal singleton unary, so the
enlargement preserves complete right incidence. -/
theorem caiFuMixedSelectedLeafCode_rightIncidence
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ)
    (hmajor : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount)
    (edge : Fin
      (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount) :
    (sidePorts (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).right).count edge = 1 := by
  have hmajorNew := caiFuMixedSelectedLeafCode_rightMajor
    code base exceptionalLabel hmajor
  have hcount : (sidePorts (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).right).count edge =
      (List.range (caiFuMixedSelectedLeafCode code base
        exceptionalLabel).edgeCount).count edge.val := by
    rw [← hmajorNew]
    exact (List.count_map_of_injective _ Fin.val
      Fin.val_injective edge).symm
  rw [hcount]
  have hlt : edge.val < base.edgeCount +
      (caiFuMixedSelectedLeafSites code base exceptionalLabel).length :=
    edge.isLt
  simp [List.count_range, hlt]

private theorem caiFuMixedSelectedLeafCode_sidePortsLeft
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ) :
    let sites := caiFuMixedSelectedLeafSites code base exceptionalLabel
    sidePorts (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).left =
      (sidePorts base.left).flatMap fun old =>
        caiFuCor76PowerOldEdge base sites.length old ::
          caiFuCor76PowerLeavesAt base sites old := by
  dsimp only
  simp [sidePorts, caiFuMixedSelectedLeafCode,
    caiFuCor76PowerLeafLeftRow,
    List.flatMap_map, List.flatMap_assoc]

/-- Each old edge and each selected fresh leaf has exactly one
variable-shore incidence, even when two exceptional ports share
their numeric CSP variable. -/
theorem caiFuMixedSelectedLeafCode_leftIncidence
    (code : RawInstance) (base : RawCode)
    (exceptionalLabel : ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin
      (caiFuMixedSelectedLeafCode code base exceptionalLabel).edgeCount) :
    (sidePorts (caiFuMixedSelectedLeafCode code base
      exceptionalLabel).left).count edge = 1 := by
  rw [caiFuMixedSelectedLeafCode_sidePortsLeft]
  let sites := caiFuMixedSelectedLeafSites code base exceptionalLabel
  refine Fin.addCases (motive := fun current =>
    ((sidePorts base.left).flatMap fun old =>
      caiFuCor76PowerOldEdge base sites.length old ::
        caiFuCor76PowerLeavesAt base sites old).count current = 1)
    ?_ ?_ edge
  · intro old
    change ((sidePorts base.left).flatMap fun original =>
      caiFuCor76PowerOldEdge base sites.length original ::
        caiFuCor76PowerLeavesAt base sites original).count
          (caiFuCor76PowerOldEdge base sites.length old) = 1
    rw [caiFuCor76PowerLeafPorts_count_old]
    exact hleft old
  · intro index
    change ((sidePorts base.left).flatMap fun original =>
      caiFuCor76PowerOldEdge base sites.length original ::
        caiFuCor76PowerLeavesAt base sites original).count
          (caiFuCor76PowerNewEdge base sites.length index) = 1
    rw [caiFuCor76PowerLeafPorts_count_new]
    exact hleft sites[index.val]

/-- The concrete mixed source enlargement is right-major and has
complete incidence on both shores. -/
theorem caiFuMixedSelectedLeafCode_sourceIncidence
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table)) :
    let target := caiFuMixedSelectedLeafCode input.val.1 input.val.2
      P.palette.right.length
    (∀ edge : Fin target.edgeCount,
      (sidePorts target.left).count edge = 1) ∧
    (∀ edge : Fin target.edgeCount,
      (sidePorts target.right).count edge = 1) ∧
    (sidePorts target.right).map Fin.val =
      List.range target.edgeCount := by
  dsimp only
  have hmajor : (sidePorts input.val.2.right).map Fin.val =
      List.range input.val.2.edgeCount := by
    simpa [sidePorts, List.flatMap_def,
      List.map_flatten, List.map_map, Function.comp_def] using
      input.source_right_port_word P
        (caiFuCor76MixedLanguage P table)
  refine ⟨?_, ?_, ?_⟩
  · exact caiFuMixedSelectedLeafCode_leftIncidence
      input.val.1 input.val.2 P.palette.right.length
      (input.incidence_counts P (caiFuCor76MixedLanguage P table)).1
  · exact caiFuMixedSelectedLeafCode_rightIncidence
      input.val.1 input.val.2 P.palette.right.length hmajor
  · exact caiFuMixedSelectedLeafCode_rightMajor
      input.val.1 input.val.2 P.palette.right.length hmajor

end SymPlGH.Bridge
