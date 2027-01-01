module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PhysicalRows
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceCriterion
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSourceEndpoint
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceGeometry

/-!
# Encoded unary-leaf incidence rows for Cai–Fu Corollary 7.6

Each source occurrence edge receives one new pendant unary edge. The old
edge identifiers stay in the first half; the new identifier for old edge
`e` is `E + e`, where `E` is the source edge count. This choice works even
when several ternary ports name the same CSP variable, since each port has
its own occurrence edge.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.Structured

/-- An original occurrence edge in the enlarged incidence code. -/
def caiFuCor76OldEdge (base : RawCode) (edge : Fin base.edgeCount) :
    Fin (base.edgeCount + base.edgeCount) :=
  Fin.castAdd base.edgeCount edge

/-- The unary leaf edge attached at one original occurrence edge. -/
def caiFuCor76LeafEdge (base : RawCode) (edge : Fin base.edgeCount) :
    Fin (base.edgeCount + base.edgeCount) :=
  Fin.natAdd base.edgeCount edge

/-- Insert the leaf edge immediately after its original occurrence in
the cyclic row at the source variable. -/
def caiFuCor76LeafLeftRow (base : RawCode) (row : Row base.edgeCount) :
    Row (base.edgeCount + base.edgeCount) where
  label := row.label
  ports := row.ports.flatMap fun edge =>
    [caiFuCor76OldEdge base edge, caiFuCor76LeafEdge base edge]

/-- Extend an original right row without changing its ordered ports. -/
def caiFuCor76LeafOldRightRow (base : RawCode)
    (row : Row base.edgeCount) :
    Row (base.edgeCount + base.edgeCount) where
  label := row.label
  ports := row.ports.map (caiFuCor76OldEdge base)

/-- The complete encoded incidence code. The label function supplies
one of the four available unary labels for each old occurrence edge. -/
def caiFuCor76LeafCode (base : RawCode)
    (unaryLabel : Fin base.edgeCount → ℕ) : RawCode where
  edgeCount := base.edgeCount + base.edgeCount
  left := base.left.map (caiFuCor76LeafLeftRow base)
  right := base.right.map (caiFuCor76LeafOldRightRow base) ++
    List.ofFn fun edge : Fin base.edgeCount =>
      { label := unaryLabel edge
        ports := [caiFuCor76LeafEdge base edge] }

/-- The leaf code doubles the number of edges. -/
@[simp] theorem caiFuCor76LeafCode_edgeCount
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ) :
    (caiFuCor76LeafCode base unaryLabel).edgeCount =
      base.edgeCount + base.edgeCount := rfl

/-- The leaf code has as many left rows as the base code. -/
@[simp] theorem caiFuCor76LeafCode_left_length
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ) :
    (caiFuCor76LeafCode base unaryLabel).left.length =
      base.left.length := by
  simp [caiFuCor76LeafCode]

/-- The leaf code adds one right row per edge. -/
@[simp] theorem caiFuCor76LeafCode_right_length
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ) :
    (caiFuCor76LeafCode base unaryLabel).right.length =
      base.right.length + base.edgeCount := by
  simp [caiFuCor76LeafCode]

/-- Each left leaf row has twice as many ports as the original row. -/
@[simp] theorem caiFuCor76LeafLeftRow_ports_length
    (base : RawCode) (row : Row base.edgeCount) :
    (caiFuCor76LeafLeftRow base row).ports.length =
      2 * row.ports.length := by
  simp [caiFuCor76LeafLeftRow, List.length_flatMap]
  omega

/-- The old right rows of the leaf code keep their number of ports. -/
@[simp] theorem caiFuCor76LeafOldRightRow_ports_length
    (base : RawCode) (row : Row base.edgeCount) :
    (caiFuCor76LeafOldRightRow base row).ports.length =
      row.ports.length := by
  simp [caiFuCor76LeafOldRightRow]

/-- The right row arities retain the source arities and append exactly
one unary row per original occurrence edge. -/
theorem caiFuCor76LeafCode_rightPortLengths
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ) :
    (caiFuCor76LeafCode base unaryLabel).right.map
        (fun row => row.ports.length) =
      base.right.map (fun row => row.ports.length) ++
        List.replicate base.edgeCount 1 := by
  simp only [caiFuCor76LeafCode, List.map_append,
    List.map_ofFn, List.map_map]
  congr 1
  · simp [Function.comp_def, caiFuCor76LeafOldRightRow]
  · simp [Function.comp_def, List.ofFn_const]

private theorem oldEdge_ne_leafEdge
    (base : RawCode) (first second : Fin base.edgeCount) :
    caiFuCor76OldEdge base first ≠
      caiFuCor76LeafEdge base second := by
  intro heq
  have hval := congrArg Fin.val heq
  simp [caiFuCor76OldEdge, caiFuCor76LeafEdge] at hval
  omega

private theorem oldEdge_injective (base : RawCode) :
    Function.Injective (caiFuCor76OldEdge base) := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg
    (fun edge : Fin (base.edgeCount + base.edgeCount) => edge.val) heq
  simpa [caiFuCor76OldEdge] using hval

private theorem leafEdge_injective (base : RawCode) :
    Function.Injective (caiFuCor76LeafEdge base) := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa [caiFuCor76LeafEdge] using Nat.add_left_cancel hval

private theorem leafPorts_count_old
    (base : RawCode) (ports : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    (ports.flatMap fun old =>
      [caiFuCor76OldEdge base old,
        caiFuCor76LeafEdge base old]).count
        (caiFuCor76OldEdge base edge) = ports.count edge := by
  induction ports with
  | nil => rfl
  | cons old tail ih =>
      have hne := oldEdge_ne_leafEdge base edge old
      have hinj := oldEdge_injective base
      simp [List.flatMap_cons, List.count_cons, ih,
        beq_iff_eq, hne.symm, hinj.eq_iff]

private theorem leafPorts_count_new
    (base : RawCode) (ports : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    (ports.flatMap fun old =>
      [caiFuCor76OldEdge base old,
        caiFuCor76LeafEdge base old]).count
        (caiFuCor76LeafEdge base edge) = ports.count edge := by
  induction ports with
  | nil => rfl
  | cons old tail ih =>
      have hne := oldEdge_ne_leafEdge base old edge
      have hinj := leafEdge_injective base
      simp [List.flatMap_cons, List.count_cons, ih,
        beq_iff_eq, hne, hinj.eq_iff]

private theorem sidePorts_leafLeft
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ) :
    sidePorts (caiFuCor76LeafCode base unaryLabel).left =
      (sidePorts base.left).flatMap fun edge =>
        [caiFuCor76OldEdge base edge,
          caiFuCor76LeafEdge base edge] := by
  simp [sidePorts, caiFuCor76LeafCode,
    caiFuCor76LeafLeftRow, List.flatMap_map,
    List.flatMap_assoc]

/-- Each old occurrence and each appended leaf occurs once on the
variable shore when the source incidence is complete. -/
theorem caiFuCor76LeafCode_leftIncidence
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ)
    (hleft : ∀ edge : Fin base.edgeCount,
      (sidePorts base.left).count edge = 1)
    (edge : Fin (caiFuCor76LeafCode base unaryLabel).edgeCount) :
    (sidePorts (caiFuCor76LeafCode base unaryLabel).left).count edge = 1 := by
  rw [sidePorts_leafLeft]
  refine Fin.addCases (motive := fun current =>
    ((sidePorts base.left).flatMap fun original =>
      [caiFuCor76OldEdge base original,
        caiFuCor76LeafEdge base original]).count current = 1)
    ?_ ?_ edge
  · intro old
    change ((sidePorts base.left).flatMap fun original =>
      [caiFuCor76OldEdge base original,
        caiFuCor76LeafEdge base original]).count
          (caiFuCor76OldEdge base old) = 1
    rw [leafPorts_count_old]
    exact hleft old
  · intro old
    change ((sidePorts base.left).flatMap fun original =>
      [caiFuCor76OldEdge base original,
        caiFuCor76LeafEdge base original]).count
          (caiFuCor76LeafEdge base old) = 1
    rw [leafPorts_count_new]
    exact hleft old

private theorem sidePorts_leafRight
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ) :
    sidePorts (caiFuCor76LeafCode base unaryLabel).right =
      (sidePorts base.right).map (caiFuCor76OldEdge base) ++
      List.ofFn (caiFuCor76LeafEdge base) := by
  have hsingle (ports : List (Fin base.edgeCount)) :
      (ports.flatMap fun edge => [caiFuCor76LeafEdge base edge]) =
        ports.map (caiFuCor76LeafEdge base) := by
    induction ports with
    | nil => rfl
    | cons edge tail ih => simp [ih]
  simp only [sidePorts, caiFuCor76LeafCode,
    List.flatMap_append, caiFuCor76LeafOldRightRow,
    List.flatMap_map, List.map_flatMap]
  congr 1
  rw [List.ofFn_eq_map]
  rw [List.flatMap_map]
  simpa [List.ofFn_eq_map] using hsingle (List.finRange base.edgeCount)

private theorem oldPorts_count_new
    (base : RawCode) (ports : List (Fin base.edgeCount))
    (edge : Fin base.edgeCount) :
    (ports.map (caiFuCor76OldEdge base)).count
      (caiFuCor76LeafEdge base edge) = 0 := by
  induction ports with
  | nil => rfl
  | cons old tail ih =>
      have hne := oldEdge_ne_leafEdge base old edge
      simp [hne, ih]

private theorem newPorts_count_old
    (base : RawCode) (edge : Fin base.edgeCount) :
    (List.ofFn (caiFuCor76LeafEdge base)).count
      (caiFuCor76OldEdge base edge) = 0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  obtain ⟨original, hvalue⟩ := List.mem_ofFn.mp hmem
  exact oldEdge_ne_leafEdge base edge original hvalue.symm

private theorem newPorts_count_new
    (base : RawCode) (edge : Fin base.edgeCount) :
    (List.ofFn (caiFuCor76LeafEdge base)).count
      (caiFuCor76LeafEdge base edge) = 1 := by
  rw [List.ofFn_eq_map, List.count_map_of_injective
    _ _ (leafEdge_injective base)]
  exact List.count_finRange edge

/-- The original right rows and singleton unary rows enumerate every
edge exactly once, in append-only edge order. -/
theorem caiFuCor76LeafCode_rightIncidence
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ)
    (hright : ∀ edge : Fin base.edgeCount,
      (sidePorts base.right).count edge = 1)
    (edge : Fin (caiFuCor76LeafCode base unaryLabel).edgeCount) :
    (sidePorts (caiFuCor76LeafCode base unaryLabel).right).count edge = 1 := by
  rw [sidePorts_leafRight]
  refine Fin.addCases (motive := fun current =>
    ((sidePorts base.right).map (caiFuCor76OldEdge base) ++
      List.ofFn (caiFuCor76LeafEdge base)).count current = 1)
    ?_ ?_ edge
  · intro old
    change ((sidePorts base.right).map
      (caiFuCor76OldEdge base) ++
        List.ofFn (caiFuCor76LeafEdge base)).count
          (caiFuCor76OldEdge base old) = 1
    rw [List.count_append,
      List.count_map_of_injective _ _ (oldEdge_injective base),
      newPorts_count_old, hright]
  · intro old
    change ((sidePorts base.right).map
      (caiFuCor76OldEdge base) ++
        List.ofFn (caiFuCor76LeafEdge base)).count
          (caiFuCor76LeafEdge base old) = 1
    rw [List.count_append, oldPorts_count_new,
      newPorts_count_new]

/-- The new right port word is still right-major: first all old edge
identifiers, then the leaf identifiers in the same occurrence order. -/
theorem caiFuCor76LeafCode_rightMajor
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ)
    (hmajor : (sidePorts base.right).map Fin.val =
      List.range base.edgeCount) :
    (sidePorts (caiFuCor76LeafCode base unaryLabel).right).map Fin.val =
      List.range (caiFuCor76LeafCode base unaryLabel).edgeCount := by
  change (sidePorts (caiFuCor76LeafCode base unaryLabel).right).map
    (fun edge : Fin (base.edgeCount + base.edgeCount) => edge.val) =
      List.range (base.edgeCount + base.edgeCount)
  rw [sidePorts_leafRight]
  rw [List.map_append]
  have hold : ((sidePorts base.right).map
        (caiFuCor76OldEdge base)).map Fin.val =
      List.range base.edgeCount := by
    simpa [List.map_map, caiFuCor76OldEdge,
      Function.comp_def] using hmajor
  have hnew : (List.ofFn (caiFuCor76LeafEdge base)).map Fin.val =
      (List.range base.edgeCount).map
        (fun edge => base.edgeCount + edge) := by
    calc
      _ = (List.finRange base.edgeCount).map
          (fun edge => base.edgeCount + edge.val) := by
            simp only [List.ofFn_eq_map, List.map_map]
            congr 1
      _ = _ := by
        rw [← List.map_coe_finRange_eq_range]
        simp only [List.map_map, Function.comp_def]
  rw [hold, hnew]
  exact (List.range_add).symm

/-- For a certified encoded source, the new right row lengths match
the complete physically ordered numeric CSP rewrite. -/
theorem caiFuCor76LeafCode_sourceRightPortLengths
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
    (choice : Fin 3 → Fin 4)
    (unaryLabel : Fin input.val.2.edgeCount → ℕ) :
    (caiFuCor76LeafCode input.val.2 unaryLabel).right.map
        (fun row => row.ports.length) =
      (caiFuCor76PhysicalRawRewrite choice input.val.1).constraints.map
        (fun row => row.scope.length) := by
  rw [caiFuCor76LeafCode_rightPortLengths,
    input.rightPortCounts_eq_scopeLengths P
      (caiFuCor76ExceptionalLanguage (K := P.K)),
    caiFuCor76PhysicalRawRewrite_scopeLengths
      choice input.val.1 input.property.wellFormed,
    input.scopeEntryCount_eq_edgeCount P
      (caiFuCor76ExceptionalLanguage (K := P.K))]

/-- The concrete source's right-major edge numbering extends without
renumbering old edges. -/
theorem caiFuCor76LeafCode_sourceRightMajor
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
    (unaryLabel : Fin input.val.2.edgeCount → ℕ) :
    (sidePorts (caiFuCor76LeafCode input.val.2 unaryLabel).right).map
        Fin.val =
      List.range (caiFuCor76LeafCode input.val.2 unaryLabel).edgeCount := by
  apply caiFuCor76LeafCode_rightMajor
  simpa [sidePorts, List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def] using
      input.source_right_port_word P
        (caiFuCor76ExceptionalLanguage (K := P.K))

/-- The encoded incidence side is geometry-only: all row labels are
zero, while the five signature labels live in the numeric CSP rows. -/
def caiFuCor76LeafGeometryCode (base : RawCode) : RawCode :=
  caiFuCor76LeafCode base (fun _ => 0)

/-- The source-facing geometry operation reads just the public encoded
base incidence code. -/
def caiFuCor76LeafCodeForSource
    (input : RawInstance × RawCode) : RawCode :=
  caiFuCor76LeafGeometryCode input.2

/-- If all rows of the base code have label zero, so do all rows of the leaf geometry code. -/
theorem caiFuCor76LeafGeometryCode_zeroLabels
    (base : RawCode)
    (hleft : ∀ row ∈ base.left, row.label = 0)
    (hright : ∀ row ∈ base.right, row.label = 0) :
    (∀ row ∈ (caiFuCor76LeafGeometryCode base).left,
      row.label = 0) ∧
    (∀ row ∈ (caiFuCor76LeafGeometryCode base).right,
      row.label = 0) := by
  constructor
  · intro row hmem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hmem
    exact hleft old hold
  · intro row hmem
    rcases List.mem_append.mp hmem with hold | hleaf
    · obtain ⟨old, holdOld, rfl⟩ := List.mem_map.mp hold
      exact hright old holdOld
    · obtain ⟨edge, rfl⟩ := List.mem_ofFn.mp hleaf
      rfl

/-- The certified source's dummy geometry labels remain zero after
adding the unary leaves. -/
theorem caiFuCor76LeafCodeForSource_zeroLabels
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K))) :
    (∀ row ∈ (caiFuCor76LeafCodeForSource input.val).left,
      row.label = 0) ∧
    (∀ row ∈ (caiFuCor76LeafCodeForSource input.val).right,
      row.label = 0) := by
  apply caiFuCor76LeafGeometryCode_zeroLabels
  · rw [input.code_eq_embedding P
      (caiFuCor76ExceptionalLanguage (K := P.K))]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl
  · rw [input.code_eq_embedding P
      (caiFuCor76ExceptionalLanguage (K := P.K))]
    intro row hmem
    simp only [BooleanCSPIncidenceCodeOrder.rawCode] at hmem
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hmem
    rfl

private theorem caiFuCor76LeafRow_scan
    (base : RawCode) (unaryLabel : Fin base.edgeCount → ℕ)
    (source : List ℕ) (hsize : source.length = base.edgeCount)
    (hbase : ∀ (row : Fin base.left.length)
      (edge : Fin base.edgeCount),
        edge ∈ (base.left.get row).ports →
          source[edge.val]? = some row.val)
    (row : Fin (caiFuCor76LeafCode base unaryLabel).left.length)
    (id : ℕ)
    (hmem : id ∈
      ((caiFuCor76LeafCode base unaryLabel).left.get row).ports.map
        Fin.val) :
    (source ++ source)[id]? = some row.val := by
  let originalRow : Fin base.left.length :=
    ⟨row.val, by
      simpa only [caiFuCor76LeafCode_left_length] using row.isLt⟩
  have hports :
      ((caiFuCor76LeafCode base unaryLabel).left.get row).ports =
        ((base.left.get originalRow).ports.flatMap fun edge =>
          [caiFuCor76OldEdge base edge,
            caiFuCor76LeafEdge base edge]) := by
    change ((base.left.map (caiFuCor76LeafLeftRow base))[row.val]).ports =
      (base.left[originalRow.val].ports.flatMap fun edge =>
        [caiFuCor76OldEdge base edge,
          caiFuCor76LeafEdge base edge])
    rw [List.getElem_map]
    rfl
  obtain ⟨targetEdge, htarget, hid⟩ := List.mem_map.mp hmem
  rw [hports] at htarget
  obtain ⟨old, hold, hpair⟩ := List.mem_flatMap.mp htarget
  have hsource := hbase originalRow old hold
  rcases List.mem_cons.mp hpair with hfirst | hrest
  · subst targetEdge
    rw [← hid]
    change (source ++ source)[old.val]? = some row.val
    rw [List.getElem?_append_left (by rw [hsize]; exact old.isLt)]
    exact hsource
  · have hsecond := List.mem_singleton.mp hrest
    subst targetEdge
    rw [← hid]
    change (source ++ source)[base.edgeCount + old.val]? = some row.val
    rw [List.getElem?_append_right (by omega)]
    simpa [hsize] using hsource

private theorem caiFuCor76NestedScan_of_rows
    (source : List ℕ) (rows : List (List ℕ))
    (hrows : ∀ (i : ℕ) (hi : i < rows.length) (id : ℕ),
      id ∈ rows[i] → source[id]? = some i) :
    ∀ triple ∈ nestedFramedPositions rows,
      source[triple.2.2]? = some triple.1 := by
  intro triple hmem
  obtain ⟨inner, houter, hinner⟩ := List.mem_flatten.mp hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.mp houter
  obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.mp hinner
  exact hrows i hi rows[i][j] (List.getElem_mem hj)

/-- The actual physical CSP rotation checker accepts the enlarged
incidence word. Each old edge and its new unary leaf are listed at
the same variable row, including repeated variables in a ternary
scope. -/
theorem caiFuCor76LeafCodeForSource_rotationAccepted
    (P : Presentation 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76ExceptionalLanguage (K := P.K)))
    (choice : Fin 3 → Fin 4) :
    physicalRawRotationValidityProgram.run
      (caiFuCor76PhysicalRawRewrite choice input.val.1,
        (caiFuCor76LeafCodeForSource input.val).left.map
          (fun row => row.ports.map Fin.val)) = true := by
  let source := input.val.1
  let base := input.val.2
  let target := caiFuCor76LeafCodeForSource input.val
  let printed := caiFuCor76PhysicalRawRewrite choice source
  have hrows : target.left.length = printed.variableCount := by
    change (caiFuCor76LeafCode base (fun _ => 0)).left.length =
      source.variableCount
    rw [caiFuCor76LeafCode_left_length]
    exact (input.rowCounts P
      (caiFuCor76ExceptionalLanguage (K := P.K))).1
  have hsourceSize : source.scopeOccurrenceRow.length = base.edgeCount := by
    simpa [RawInstance.scopeOccurrenceRow,
      RawInstance.scopeEntryCount] using
      (input.scopeEntryCount_eq_edgeCount P
        (caiFuCor76ExceptionalLanguage (K := P.K)))
  have hsize : printed.scopeOccurrenceRow.length = target.edgeCount := by
    rw [caiFuCor76PhysicalRawRewrite_scopeOccurrenceRow
      choice source input.property.wellFormed]
    change (source.scopeOccurrenceRow ++ source.scopeOccurrenceRow).length =
      base.edgeCount + base.edgeCount
    simp [hsourceSize]
  have hleft : ∀ edge : Fin target.edgeCount,
      (sidePorts target.left).count edge = 1 := by
    exact caiFuCor76LeafCode_leftIncidence base (fun _ => 0)
      (input.incidence_counts P
        (caiFuCor76ExceptionalLanguage (K := P.K))).1
  have hbase : ∀ (row : Fin base.left.length)
      (edge : Fin base.edgeCount),
        edge ∈ (base.left.get row).ports →
          source.scopeOccurrenceRow[edge.val]? = some row.val := by
    intro row edge hmem
    exact input.source_left_edge_scope P
      (caiFuCor76ExceptionalLanguage (K := P.K)) row edge hmem
  have hscan : ∀ triple ∈ nestedFramedPositions
      (target.left.map (fun row => row.ports.map Fin.val)),
        printed.scopeOccurrenceRow[triple.2.2]? = some triple.1 := by
    rw [caiFuCor76PhysicalRawRewrite_scopeOccurrenceRow
      choice source input.property.wellFormed]
    apply caiFuCor76NestedScan_of_rows
    intro i hi id hmem
    let row : Fin target.left.length :=
      ⟨i, by simpa only [List.length_map] using hi⟩
    have hrow :
        (target.left.map (fun current => current.ports.map Fin.val))[i] =
          (target.left.get row).ports.map Fin.val := by
      simp [row, List.get_eq_getElem]
    rw [hrow] at hmem
    change id ∈ ((caiFuCor76LeafCode base (fun _ => 0)).left.get
      row).ports.map Fin.val at hmem
    exact caiFuCor76LeafRow_scan base (fun _ => 0)
      source.scopeOccurrenceRow hsourceSize hbase row id
      hmem
  exact physicalRawRotationValidity_of_completeScan
    printed target hrows hsize hleft hscan
end SymPlGH.Bridge
