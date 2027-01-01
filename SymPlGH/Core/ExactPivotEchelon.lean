module

public import SymPlGH.Core.ExactPivotReduction

/-!
# Echelon pivot rows and zero-remainder completeness

A row list is forward echelon when every designated pivot is nonzero
and every later row vanishes at that pivot. Reduction through such a
list kills every row in its span. Together with reconstruction, this
turns zero remainder into an exact span-membership test.

The test is a field-level algorithm. The public reduction uses an
implementation in the fixed presentation's encoded arithmetic, with
polynomial bit cost, which is a separate statement.
-/

@[expose] public section

namespace SymPlGH

variable {F I : Type} [Field F]

/-- Forward echelon invariant for a list of designated pivot rows. -/
def PivotEchelon : List (PivotRow I F) → Prop
  | [] => True
  | (pivot, basis) :: rows =>
      basis pivot ≠ 0 ∧
      (∀ row ∈ rows, row.2 pivot = 0) ∧
      PivotEchelon rows

/-- Reducing the zero vector gives zero. -/
theorem pivotReduce_zero (rows : List (PivotRow I F)) :
    (pivotReduce rows (0 : I → F)).1 = 0 := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      rcases row with ⟨pivot, basis⟩
      simpa [pivotReduce] using ih

/-- Reducing against echelon rows makes the vector vanish at all pivots. -/
theorem pivotReduce_echelon_all_pivots_zero
    (rows : List (PivotRow I F)) (vector : I → F)
    (hechelon : PivotEchelon rows) :
    ∀ row ∈ rows, (pivotReduce rows vector).1 row.1 = 0 := by
  induction rows generalizing vector with
  | nil => simp
  | cons row rows ih =>
      rcases row with ⟨pivot, basis⟩
      obtain ⟨hpivot, hlater, htail⟩ := hechelon
      intro r hr
      rcases List.mem_cons.mp hr with hhead | hmem
      · subst r
        exact pivotReduce_cons_pivot_zero
          pivot basis vector rows hpivot hlater
      · exact ih
          (vector - (vector pivot / basis pivot) • basis)
          htail r hmem

/-- Reduction is additive in the input vector. -/
theorem pivotReduce_remainder_add
    (rows : List (PivotRow I F)) (x y : I → F) :
    (pivotReduce rows (x + y)).1 =
      (pivotReduce rows x).1 + (pivotReduce rows y).1 := by
  induction rows generalizing x y with
  | nil => rfl
  | cons row rows ih =>
      rcases row with ⟨pivot, basis⟩
      have hinput :
          (x + y) - ((x + y) pivot / basis pivot) • basis =
            (x - (x pivot / basis pivot) • basis) +
              (y - (y pivot / basis pivot) • basis) := by
        funext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          add_div]
        ring
      simp only [pivotReduce]
      rw [hinput]
      exact ih _ _

/-- Reduction is homogeneous in the input vector. -/
theorem pivotReduce_remainder_smul
    (rows : List (PivotRow I F)) (a : F) (x : I → F) :
    (pivotReduce rows (a • x)).1 =
      a • (pivotReduce rows x).1 := by
  induction rows generalizing x with
  | nil => rfl
  | cons row rows ih =>
      rcases row with ⟨pivot, basis⟩
      have hinput :
          (a • x) - ((a • x) pivot / basis pivot) • basis =
            a • (x - (x pivot / basis pivot) • basis) := by
        funext i
        simp only [Pi.smul_apply, Pi.sub_apply]
        ring
      simp only [pivotReduce]
      rw [hinput]
      exact ih _

/-- The remainder is a linear projection (for any row list).
Echelon hypotheses govern its kernel, not its linearity. -/
def pivotRemainderLinear (rows : List (PivotRow I F)) :
    (I → F) →ₗ[F] (I → F) where
  toFun vector := (pivotReduce rows vector).1
  map_add' := pivotReduce_remainder_add rows
  map_smul' := pivotReduce_remainder_smul rows

/-- Every echelon row reduces to zero. -/
theorem pivotReduce_echelon_row_zero
    (rows : List (PivotRow I F))
    (hechelon : PivotEchelon rows)
    (row : PivotRow I F) (hrow : row ∈ rows) :
    (pivotReduce rows row.2).1 = 0 := by
  induction rows with
  | nil => simp at hrow
  | cons head rows ih =>
      rcases head with ⟨pivot, basis⟩
      obtain ⟨hpivot, hlater, htail⟩ := hechelon
      rcases List.mem_cons.mp hrow with hhead | hmem
      · subst row
        change (pivotReduce rows
          (basis - (basis pivot / basis pivot) • basis)).1 = 0
        simp [hpivot, pivotReduce_zero]
      · have hzero : row.2 pivot = 0 := hlater row hmem
        change (pivotReduce rows
          (row.2 - (row.2 pivot / basis pivot) • basis)).1 = 0
        simpa [hzero] using ih htail hmem

/-- For echelon rows, membership in their span is equivalent to
zero remainder. This is the exact algebraic criterion used by an
incremental basis builder. -/
theorem pivotReduce_echelon_zero_iff_mem_span
    (rows : List (PivotRow I F))
    (hechelon : PivotEchelon rows) (vector : I → F) :
    (pivotReduce rows vector).1 = 0 ↔
      vector ∈ Submodule.span F
        ((fun row : PivotRow I F => row.2) ''
          {row : PivotRow I F | row ∈ rows}) := by
  constructor
  · exact pivotReduce_zero_remainder_mem_span rows vector
  · intro hspan
    change vector ∈ (pivotRemainderLinear rows).ker
    apply (Submodule.span_le.mpr ?_) hspan
    rintro basis ⟨row, hrow, rfl⟩
    exact pivotReduce_echelon_row_zero rows hechelon row hrow

/-- Appending a new nonzero pivot row preserves the echelon
invariant when it vanishes at all previous pivots. -/
theorem PivotEchelon.append_singleton
    (rows : List (PivotRow I F)) (hechelon : PivotEchelon rows)
    (pivot : I) (basis : I → F)
    (hpivot : basis pivot ≠ 0)
    (hprevious : ∀ row ∈ rows, basis row.1 = 0) :
    PivotEchelon (rows ++ [(pivot, basis)]) := by
  induction rows with
  | nil => exact ⟨hpivot, by simp, trivial⟩
  | cons row rows ih =>
      rcases row with ⟨oldPivot, oldBasis⟩
      obtain ⟨hold, hlater, htail⟩ := hechelon
      have hnew : basis oldPivot = 0 :=
        hprevious (oldPivot, oldBasis) (List.mem_cons_self)
      have hpreviousTail : ∀ r ∈ rows, basis r.1 = 0 := by
        intro r hr
        exact hprevious r (List.mem_cons_of_mem _ hr)
      refine ⟨hold, ?_, ih htail hpreviousTail⟩
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact hlater r hr
      · have hr' : r = (pivot, basis) := by simpa using hr
        subst r
        exact hnew

/-- The exact reduced vector can be appended as a new echelon row
at any nonzero coordinate. Its word feature provenance remains
outside this linear-algebra lemma. -/
theorem PivotEchelon.append_remainder
    (rows : List (PivotRow I F)) (hechelon : PivotEchelon rows)
    (vector : I → F) (pivot : I)
    (hpivot : (pivotReduce rows vector).1 pivot ≠ 0) :
    PivotEchelon
      (rows ++ [(pivot, (pivotReduce rows vector).1)]) := by
  apply PivotEchelon.append_singleton rows hechelon pivot
    (pivotReduce rows vector).1 hpivot
  exact pivotReduce_echelon_all_pivots_zero rows vector hechelon

/-- Every row in an echelon list has a nonzero designated pivot. -/
theorem PivotEchelon.row_pivot_nonzero
    (rows : List (PivotRow I F))
    (hechelon : PivotEchelon rows)
    (row : PivotRow I F) (hrow : row ∈ rows) :
    row.2 row.1 ≠ 0 := by
  induction rows with
  | nil => simp at hrow
  | cons head rows ih =>
      rcases head with ⟨pivot, basis⟩
      obtain ⟨hpivot, _, htail⟩ := hechelon
      rcases List.mem_cons.mp hrow with hhead | hmem
      · subst row
        exact hpivot
      · exact ih htail hmem

/-- Echelon pivot coordinates are pairwise distinct. -/
theorem PivotEchelon.nodup_pivots
    (rows : List (PivotRow I F))
    (hechelon : PivotEchelon rows) :
    (rows.map Prod.fst).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons head rows ih =>
      rcases head with ⟨pivot, basis⟩
      obtain ⟨_, hlater, htail⟩ := hechelon
      apply List.nodup_cons.mpr
      constructor
      · intro hpivot
        obtain ⟨row, hrow, hsame⟩ :=
          List.mem_map.mp hpivot
        have hzero := hlater row hrow
        have hnonzero :=
          PivotEchelon.row_pivot_nonzero rows htail row hrow
        rw [hsame] at hnonzero
        exact hnonzero hzero
      · exact ih htail

/-- At most one echelon row can be retained per finite coordinate. -/
theorem PivotEchelon.length_le_card
    [Fintype I]
    (rows : List (PivotRow I F))
    (hechelon : PivotEchelon rows) :
    rows.length ≤ Fintype.card I := by
  simpa using (hechelon.nodup_pivots rows).length_le_card

/-- The input vector is spanned after appending its remainder as a
new pivot row. -/
theorem pivotReduce_vector_mem_span_append_remainder
    (rows : List (PivotRow I F)) (vector : I → F)
    (pivot : I) :
    vector ∈ Submodule.span F
      ((fun row : PivotRow I F => row.2) ''
        {row : PivotRow I F |
          row ∈ rows ++ [(pivot, (pivotReduce rows vector).1)]}) := by
  let remainder := (pivotReduce rows vector).1
  let weighted := pivotWeightedRows rows (pivotReduce rows vector).2
  let T : Submodule F (I → F) := Submodule.span F
    ((fun row : PivotRow I F => row.2) ''
      {row : PivotRow I F |
        row ∈ rows ++ [(pivot, remainder)]})
  have hrem : remainder ∈ T :=
    Submodule.subset_span
      ⟨(pivot, remainder), by simp, rfl⟩
  have hweighted : weighted ∈ T := by
    apply (Submodule.span_mono ?_)
      (pivotWeightedRows_mem_span rows
        (pivotReduce rows vector).2)
    rintro basis ⟨row, hrow, rfl⟩
    exact ⟨row, List.mem_append_left _ hrow, rfl⟩
  have h := pivotReduce_reconstruct rows vector
  change vector = remainder + weighted at h
  have hmem := Submodule.add_mem _ hrem hweighted
  change vector ∈ T
  rw [h]
  exact hmem

/-- The appended remainder itself belongs to the span of the old
rows together with the input vector. Thus the update changes only
the chosen basis, not the reachable subspace. -/
theorem pivotReduce_remainder_mem_span_insert_vector
    (rows : List (PivotRow I F)) (vector : I → F) :
    (pivotReduce rows vector).1 ∈
      Submodule.span F
        (Set.insert vector
          ((fun row : PivotRow I F => row.2) ''
            {row : PivotRow I F | row ∈ rows})) := by
  let weighted := pivotWeightedRows rows (pivotReduce rows vector).2
  have hvector : vector ∈ Submodule.span F
      (Set.insert vector
        ((fun row : PivotRow I F => row.2) ''
          {row : PivotRow I F | row ∈ rows})) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hweighted : weighted ∈ Submodule.span F
      (Set.insert vector
        ((fun row : PivotRow I F => row.2) ''
          {row : PivotRow I F | row ∈ rows})) := by
    apply (Submodule.span_mono (Set.subset_insert _ _))
      (pivotWeightedRows_mem_span rows
        (pivotReduce rows vector).2)
  have h := pivotReduce_reconstruct rows vector
  have heq : (pivotReduce rows vector).1 = vector - weighted := by
    change vector = (pivotReduce rows vector).1 + weighted at h
    calc
      (pivotReduce rows vector).1 =
          ((pivotReduce rows vector).1 + weighted) - weighted := by abel
      _ = vector - weighted := by rw [← h]
  rw [heq]
  exact Submodule.sub_mem _ hvector hweighted

end SymPlGH
