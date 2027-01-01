module

public import SymPlGH.Statement.EncodingSize

/-!
# Disjoint union of concrete bipartite inputs

The two inputs retain their row and port order. Their edge sets occupy the
initial and final segments of the combined finite edge set.
-/

@[expose] public section

namespace SymPlGH.Statement

/-- Rename every edge in a row, preserving its signature label and port order. -/
def Row.mapEdges {e f : ℕ} (rename : Fin e → Fin f) (row : Row e) : Row f where
  label := row.label
  ports := row.ports.map rename

/-- Renaming the edges of a row keeps its length. -/
@[simp] theorem Row.mapEdges_ports_length {e f : ℕ}
    (rename : Fin e → Fin f) (row : Row e) :
    (row.mapEdges rename).ports.length = row.ports.length := by
  simp [Row.mapEdges]

/-- Renaming edges renames each port of a row. -/
theorem Row.get_mapEdges {e f : ℕ}
    (rename : Fin e → Fin f) (row : Row e)
    (i : Fin (row.mapEdges rename).ports.length) :
    (row.mapEdges rename).ports.get i =
      rename (row.ports.get
        (Fin.cast (Row.mapEdges_ports_length rename row) i)) := by
  rcases row with ⟨label, ports⟩
  rcases i with ⟨index, hi⟩
  simp [Row.mapEdges, List.get_eq_getElem]
  rfl

/-- The next-port operation commutes with edge renaming. -/
theorem Row.nextPort_mapEdges {e f : ℕ}
    (rename : Fin e → Fin f) (row : Row e)
    (i : Fin (row.mapEdges rename).ports.length) :
    (row.mapEdges rename).nextPort i =
      rename (row.nextPort (Fin.cast (Row.mapEdges_ports_length rename row) i)) := by
  simp [Row.nextPort, Row.mapEdges]
  rfl

/-- Put two bipartite codes side by side, with disjoint edge names. -/
def RawCode.disjointUnion (first second : RawCode) : RawCode where
  edgeCount := first.edgeCount + second.edgeCount
  left :=
    first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount))
  right :=
    first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount))

/-- A disjoint union has the sum of the edge counts. -/
@[simp] theorem RawCode.disjointUnion_edgeCount (first second : RawCode) :
    (first.disjointUnion second).edgeCount =
      first.edgeCount + second.edgeCount := rfl

/-- The left rows of a disjoint union are the shifted left rows of both codes. -/
@[simp] theorem RawCode.disjointUnion_left (first second : RawCode) :
    (first.disjointUnion second).left =
      first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount)) := rfl

/-- The right rows of a disjoint union are the shifted right rows of both codes. -/
@[simp] theorem RawCode.disjointUnion_right (first second : RawCode) :
    (first.disjointUnion second).right =
      first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
        second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount)) := rfl

/-- Edge renaming leaves label validity and arity unchanged. -/
theorem Row.valid_mapEdges {K : Type} {d e f : ℕ}
    (side : List (Signature K d)) (rename : Fin e → Fin f)
    (row : Row e) :
    (row.mapEdges rename).Valid side ↔ row.Valid side := by
  simp [Row.Valid, Row.mapEdges]

/-- Flattening all rows commutes with renaming their edges. -/
theorem sidePorts_mapEdges {e f : ℕ}
    (rows : List (Row e)) (rename : Fin e → Fin f) :
    sidePorts (rows.map (Row.mapEdges rename)) =
      (sidePorts rows).map rename := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simpa [sidePorts, Row.mapEdges] using
        congrArg (row.ports.map rename ++ ·) ih

/-- The side ports of concatenated rows are the concatenated side ports. -/
@[simp] theorem sidePorts_append {e : ℕ}
    (first second : List (Row e)) :
    sidePorts (first ++ second) = sidePorts first ++ sidePorts second := by
  simp [sidePorts]

private theorem castAdd_ne_natAdd {m n : ℕ}
    (first : Fin m) (second : Fin n) :
    Fin.castAdd n first ≠ Fin.natAdd m second := by
  intro heq
  have hval := congrArg Fin.val heq
  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
  omega

private theorem count_union_left {m n : ℕ}
    (first : List (Fin m)) (second : List (Fin n))
    (edge : Fin m) :
    (first.map (Fin.castAdd n) ++ second.map (Fin.natAdd m)).count
        (Fin.castAdd n edge) = first.count edge := by
  rw [List.count_append,
    List.count_map_of_injective first (Fin.castAdd n)
      (Fin.castAdd_injective m n) edge]
  have hnone : Fin.castAdd n edge ∉ second.map (Fin.natAdd m) := by
    intro hmem
    obtain ⟨other, _, heq⟩ := List.mem_map.mp hmem
    exact (castAdd_ne_natAdd edge other) heq.symm
  rw [List.count_eq_zero_of_not_mem hnone, Nat.add_zero]

private theorem count_union_right {m n : ℕ}
    (first : List (Fin m)) (second : List (Fin n))
    (edge : Fin n) :
    (first.map (Fin.castAdd n) ++ second.map (Fin.natAdd m)).count
        (Fin.natAdd m edge) = second.count edge := by
  rw [List.count_append,
    List.count_map_of_injective second (Fin.natAdd m)
      (Fin.natAdd_injective n m) edge]
  have hnone : Fin.natAdd m edge ∉ first.map (Fin.castAdd n) := by
    intro hmem
    obtain ⟨other, _, heq⟩ := List.mem_map.mp hmem
    exact (castAdd_ne_natAdd other edge) heq
  rw [List.count_eq_zero_of_not_mem hnone, Nat.zero_add]

/-- The union has one port for each of its edges on either fixed side. -/
theorem RawCode.disjointUnion_side_count
    (first second : RawCode)
    (firstRows : List (Row first.edgeCount))
    (secondRows : List (Row second.edgeCount))
    (hfirst : ∀ edge : Fin first.edgeCount,
      (sidePorts firstRows).count edge = 1)
    (hsecond : ∀ edge : Fin second.edgeCount,
      (sidePorts secondRows).count edge = 1) :
    ∀ edge : Fin (first.edgeCount + second.edgeCount),
      (sidePorts
        (firstRows.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
          secondRows.map (Row.mapEdges (Fin.natAdd first.edgeCount)))).count edge = 1 := by
  intro edge
  rw [sidePorts_append, sidePorts_mapEdges, sidePorts_mapEdges]
  induction edge using Fin.addCases with
  | left edge => exact (count_union_left _ _ edge).trans (hfirst edge)
  | right edge => exact (count_union_right _ _ edge).trans (hsecond edge)

/-- Every row of a valid disjoint union retains a valid signature label. -/
theorem RawCode.disjointUnion_rows_valid {K : Type} {d : ℕ}
    (palette : Palette K d) (first second : RawCode)
    (hfirst : first.WellFormed palette)
    (hsecond : second.WellFormed palette) :
    (∀ row ∈ (first.disjointUnion second).left, row.Valid palette.left) ∧
      (∀ row ∈ (first.disjointUnion second).right,
        row.Valid palette.right) := by
  constructor
  · intro row hrow
    change row ∈ first.left.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.left.map (Row.mapEdges (Fin.natAdd first.edgeCount)) at hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hfirst.1 old hmem)
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hsecond.1 old hmem)
  · intro row hrow
    change row ∈ first.right.map (Row.mapEdges (Fin.castAdd second.edgeCount)) ++
      second.right.map (Row.mapEdges (Fin.natAdd first.edgeCount)) at hrow
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hfirst.2.1 old hmem)
    · obtain ⟨old, hmem, rfl⟩ := List.mem_map.mp hrow
      exact (Row.valid_mapEdges _ _ _).2 (hsecond.2.1 old hmem)

/-- Disjoint union preserves palette validity, including one-use edge
incidence on each side. -/
theorem RawCode.disjointUnion_wellFormed {K : Type} {d : ℕ}
    (palette : Palette K d) (first second : RawCode)
    (hfirst : first.WellFormed palette)
    (hsecond : second.WellFormed palette) :
    (first.disjointUnion second).WellFormed palette := by
  obtain ⟨hleft, hright⟩ :=
    RawCode.disjointUnion_rows_valid palette first second hfirst hsecond
  refine ⟨hleft, hright, ?_, ?_⟩
  · exact RawCode.disjointUnion_side_count first second first.left second.left
      hfirst.2.2.1 hsecond.2.2.1
  · exact RawCode.disjointUnion_side_count first second first.right second.right
      hfirst.2.2.2 hsecond.2.2.2

/-- A union has the active vertices of both components. -/
theorem activeRows_mapEdges {e f : ℕ}
    (rows : List (Row e)) (rename : Fin e → Fin f) :
    ((rows.map (Row.mapEdges rename)).filter
      (fun row => !row.ports.isEmpty)).length =
      (rows.filter (fun row => !row.ports.isEmpty)).length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      cases hports : row.ports with
      | nil => simpa [Row.mapEdges, hports] using ih
      | cons edge ports => simpa [Row.mapEdges, hports] using congrArg Nat.succ ih

/-- Renaming edges is equivalent to precomposing the assignment. -/
theorem rowValue_mapEdges {K : Type} [Zero K] {d e f : ℕ}
    (side : List (Signature K d)) (rename : Fin e → Fin f)
    (assignment : Fin f → Fin d) (row : Row e) :
    rowValue side assignment (row.mapEdges rename) =
      rowValue side (assignment ∘ rename) row := by
  simp [rowValue, Row.mapEdges]

/-- Edge assignments on a union split into assignments on its two inputs. -/
def splitAssignments (first second d : ℕ) :
    (Fin (first + second) → Fin d) ≃
      (Fin first → Fin d) × (Fin second → Fin d) :=
  (Equiv.arrowCongr
    (finSumFinEquiv (m := first) (n := second)).symm
    (Equiv.refl (Fin d))).trans
      (Equiv.sumArrowEquivProdArrow (Fin first) (Fin second) (Fin d))

/-- The first split assignment reads the first edges. -/
@[simp] theorem splitAssignments_fst (first second d : ℕ)
    (assignment : Fin (first + second) → Fin d) :
    (splitAssignments first second d assignment).1 =
      assignment ∘ Fin.castAdd second := by
  rfl

/-- The second split assignment reads the shifted edges. -/
@[simp] theorem splitAssignments_snd (first second d : ℕ)
    (assignment : Fin (first + second) → Fin d) :
    (splitAssignments first second d assignment).2 =
      assignment ∘ Fin.natAdd first := by
  rfl

end SymPlGH.Statement
