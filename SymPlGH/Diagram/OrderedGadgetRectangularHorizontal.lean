module

public import SymPlGH.Diagram.OrderedGadgetHorizontal
public import SymPlGH.Diagram.OrderedGadgetRectangularOperator

/-!
# Side-by-side placement of rectangular ordered gadgets

Two rectangular gadgets are placed with their input blocks contiguous
and their output blocks contiguous. This extends the square
operator juxtaposition to the unequal widths needed for cable-copy
controls. The construction uses cyclic boundary rotations and disjoint
union, so it preserves componentwise outer-planarity.
-/

@[expose] public section

namespace SymPlGH.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The ordered boundary is `first inputs, second inputs, reversed
second outputs, reversed first outputs`. -/
def rectangularHorizontalJuxtapose {a b c d : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (c + d)) :
    OrderedGadget R domainCardinality ((a + c) + (b + d)) :=
  (((first.rotateExternalN b).juxtapose second).rotateExternalN
    (a + c + d)).castPortCount (by omega)

/-- Horizontal juxtaposition of rectangular gadgets keeps componentwise outer planarity. -/
theorem rectangularHorizontalJuxtapose_isComponentwiseOuterPlane
    {a b c d : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (c + d))
    (hfirst : first.IsComponentwiseOuterPlane)
    (hsecond : second.IsComponentwiseOuterPlane) :
    (first.rectangularHorizontalJuxtapose second).IsComponentwiseOuterPlane := by
  unfold rectangularHorizontalJuxtapose
  apply castPortCount_isComponentwiseOuterPlane
  apply rotateExternalN_isComponentwiseOuterPlane
  exact juxtapose_isComponentwiseOuterPlane _ _
    (rotateExternalN_isComponentwiseOuterPlane _ first hfirst) hsecond

/-- The item count of a horizontal juxtaposition of rectangular gadgets is the sum of their item
    counts. -/
theorem itemCount_rectangularHorizontalJuxtapose
    {a b c d : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (c + d)) :
    (first.rectangularHorizontalJuxtapose second).itemCount =
      first.itemCount + second.itemCount := by
  unfold rectangularHorizontalJuxtapose
  rw [castPortCount_itemCount, itemCount_rotateExternalN,
    itemCount_juxtapose, itemCount_rotateExternalN]

/-- A second-factor port lands at global boundary position `a + index`. -/
private theorem rectangularHorizontalSecond_value
    (a b c d : ℕ)
    (hcount : (a + b) + (c + d) = (a + c) + (b + d))
    (assignment :
      Fin ((a + c) + (b + d)) → Domain domainCardinality)
    (index : Fin (c + d)) :
    rotateAssignmentN (a + c + d)
      (assignment ∘ Fin.cast hcount)
      (Fin.natAdd (a + b) index) =
        assignment ⟨a + index.val, by have := index.isLt; omega⟩ := by
  haveI : NeZero ((a + b) + (c + d)) :=
    ⟨by have := index.isLt; omega⟩
  rw [rotateAssignmentN_apply]
  apply congrArg assignment
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_add, Fin.val_natAdd, Fin.val_ofNat]
  rw [Nat.add_mod_mod]
  have hsum : a + b + index.val + (a + c + d) =
      ((a + b) + (c + d)) + (a + index.val) := by omega
  rw [hsum, Nat.add_mod_left]
  apply Nat.mod_eq_of_lt
  have := index.isLt
  omega

/-- A first-factor input remains the same first global input. -/
private theorem rectangularHorizontalFirst_column_value
    (a b c d : ℕ)
    (hcount : (a + b) + (c + d) = (a + c) + (b + d))
    (assignment :
      Fin ((a + c) + (b + d)) → Domain domainCardinality)
    (index : Fin a) :
    rotateAssignmentN b
      ((rotateAssignmentN (a + c + d)
        (assignment ∘ Fin.cast hcount)) ∘ Fin.castAdd (c + d))
      (Fin.castAdd b index) =
        assignment (Fin.castAdd (b + d)
          (Fin.castAdd c index)) := by
  haveI : NeZero (a + b) := ⟨by have := index.isLt; omega⟩
  haveI : NeZero ((a + b) + (c + d)) :=
    ⟨by have := index.isLt; omega⟩
  rw [rotateAssignmentN_apply]
  change rotateAssignmentN (a + c + d)
      (assignment ∘ Fin.cast hcount)
      (Fin.castAdd (c + d)
        ((Fin.castAdd b index) + Fin.ofNat (a + b) b)) = _
  rw [rotateAssignmentN_apply]
  apply congrArg assignment
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_add, Fin.val_castAdd,
    Fin.val_ofNat]
  have hb : b < a + b := by have := index.isLt; omega
  rw [Nat.mod_eq_of_lt hb]
  have hinner : index.val + b < a + b := by
    have := index.isLt
    omega
  rw [Nat.mod_eq_of_lt hinner, Nat.add_mod_mod]
  have hsum : index.val + b + (a + c + d) =
      ((a + b) + (c + d)) + index.val := by omega
  rw [hsum, Nat.add_mod_left]
  apply Nat.mod_eq_of_lt
  have := index.isLt
  omega

/-- A first-factor reversed output lands after the second output block. -/
private theorem rectangularHorizontalFirst_row_value
    (a b c d : ℕ)
    (hcount : (a + b) + (c + d) = (a + c) + (b + d))
    (assignment :
      Fin ((a + c) + (b + d)) → Domain domainCardinality)
    (index : Fin b) :
    rotateAssignmentN b
      ((rotateAssignmentN (a + c + d)
        (assignment ∘ Fin.cast hcount)) ∘ Fin.castAdd (c + d))
      (Fin.natAdd a (Fin.revPerm index)) =
        assignment (Fin.natAdd (a + c)
          (Fin.revPerm (Fin.castAdd d index))) := by
  haveI : NeZero (a + b) := ⟨by have := index.isLt; omega⟩
  haveI : NeZero ((a + b) + (c + d)) :=
    ⟨by have := index.isLt; omega⟩
  rw [rotateAssignmentN_apply]
  change rotateAssignmentN (a + c + d)
      (assignment ∘ Fin.cast hcount)
      (Fin.castAdd (c + d)
        ((Fin.natAdd a (Fin.revPerm index)) +
          Fin.ofNat (a + b) b)) = _
  rw [rotateAssignmentN_apply]
  apply congrArg assignment
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_add, Fin.val_castAdd,
    Fin.val_natAdd, Fin.val_ofNat]
  have hmod :
      (a + (Fin.revPerm index).val + b % (a + b)) % (a + b) =
        (a + (Fin.revPerm index).val + b) % (a + b) := by
    exact Nat.add_mod_mod _ _ _
  rw [hmod]
  have hsum : a + (Fin.revPerm index).val + b =
      (a + b) + (Fin.revPerm index).val := by omega
  rw [hsum, Nat.add_mod_left]
  have hrevlt : (Fin.revPerm index).val < b :=
    (Fin.revPerm index).isLt
  have hrevlt2 : (Fin.revPerm index).val < a + b := by omega
  rw [Nat.mod_eq_of_lt hrevlt2, Nat.add_mod_mod]
  have hcomm : (Fin.revPerm index).val + (a + c + d) =
      a + c + d + (Fin.revPerm index).val := by omega
  rw [hcomm]
  have houter : a + c + d + (Fin.revPerm index).val <
      (a + b) + (c + d) := by omega
  rw [Nat.mod_eq_of_lt houter]
  have hrev : (Fin.revPerm index).val =
      b - (index.val + 1) := Fin.val_rev index
  have hglobal :
      (Fin.revPerm (Fin.castAdd d index)).val =
        b + d - (index.val + 1) := by
    change (Fin.castAdd d index).rev.val = _
    simpa only [Fin.val_castAdd] using
      (Fin.val_rev (Fin.castAdd d index))
  have := index.isLt
  omega

/-- The second gadget reads the middle input and output blocks. -/
theorem rectangularHorizontalSecond_assignment
    (a b c d : ℕ)
    (hcount : (a + b) + (c + d) = (a + c) + (b + d))
    (row : Fin (b + d) → Domain domainCardinality)
    (column : Fin (a + c) → Domain domainCardinality) :
    (rotateAssignmentN (a + c + d)
      (rectangularOperatorAssignment (a + c) (b + d)
        row column ∘ Fin.cast hcount)) ∘
        Fin.natAdd (a + b) =
      rectangularOperatorAssignment c d
        (row ∘ Fin.natAdd b)
        (column ∘ Fin.natAdd a) := by
  funext boundary
  refine Fin.addCases (fun index => ?_) (fun index => ?_) boundary
  · rw [Function.comp_apply,
      rectangularHorizontalSecond_value a b c d hcount]
    have htarget :
        (⟨a + (Fin.castAdd d index).val,
          by have := (Fin.castAdd d index).isLt; omega⟩ :
          Fin ((a + c) + (b + d))) =
          Fin.castAdd (b + d) (Fin.natAdd a index) := by
      apply Fin.ext
      rfl
    rw [htarget, rectangularOperatorAssignment_column,
      rectangularOperatorAssignment_column]
    rfl
  · rw [Function.comp_apply,
      rectangularHorizontalSecond_value a b c d hcount]
    have htarget :
        (⟨a + (Fin.natAdd c index).val,
          by have := (Fin.natAdd c index).isLt; omega⟩ :
          Fin ((a + c) + (b + d))) =
          Fin.natAdd (a + c)
            (Fin.revPerm
              (Fin.natAdd b (Fin.revPerm index))) := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      have hrev : (Fin.revPerm index).val =
          d - (index.val + 1) := Fin.val_rev index
      have hglobal :
          (Fin.revPerm
            (Fin.natAdd b (Fin.revPerm index))).val =
              b + d - (b + (Fin.revPerm index).val + 1) := by
        change (Fin.natAdd b (Fin.revPerm index)).rev.val = _
        simpa only [Fin.val_natAdd] using
          (Fin.val_rev (Fin.natAdd b (Fin.revPerm index)))
      have := index.isLt
      omega
    rw [htarget]
    have hrevrev : Fin.revPerm (Fin.revPerm index) = index := by
      change index.rev.rev = index
      exact Fin.rev_rev index
    simpa only [Function.comp_apply, hrevrev] using
      (rectangularOperatorAssignment_row (a + c) (b + d)
        row column
        (Fin.natAdd b (Fin.revPerm index))).trans
        (rectangularOperatorAssignment_row c d
          (row ∘ Fin.natAdd b)
          (column ∘ Fin.natAdd a)
          (Fin.revPerm index)).symm

/-- The first gadget reads the initial input and final output blocks. -/
theorem rectangularHorizontalFirst_assignment
    (a b c d : ℕ)
    (hcount : (a + b) + (c + d) = (a + c) + (b + d))
    (row : Fin (b + d) → Domain domainCardinality)
    (column : Fin (a + c) → Domain domainCardinality) :
    rotateAssignmentN b
      ((rotateAssignmentN (a + c + d)
        (rectangularOperatorAssignment (a + c) (b + d)
          row column ∘ Fin.cast hcount)) ∘
        Fin.castAdd (c + d)) =
      rectangularOperatorAssignment a b
        (row ∘ Fin.castAdd d)
        (column ∘ Fin.castAdd c) := by
  funext boundary
  refine Fin.addCases (fun index => ?_) (fun index => ?_) boundary
  · rw [rectangularHorizontalFirst_column_value a b c d hcount,
      rectangularOperatorAssignment_column,
      rectangularOperatorAssignment_column]
    rfl
  · have hrevrev : Fin.revPerm (Fin.revPerm index) = index := by
      change index.rev.rev = index
      exact Fin.rev_rev index
    have h := rectangularHorizontalFirst_row_value
      a b c d hcount
      (rectangularOperatorAssignment (a + c) (b + d) row column)
      (Fin.revPerm index)
    rw [hrevrev] at h
    rw [h]
    simpa only [Function.comp_apply, hrevrev] using
      (rectangularOperatorAssignment_row (a + c) (b + d)
        row column (Fin.castAdd d (Fin.revPerm index))).trans
        (rectangularOperatorAssignment_row a b
          (row ∘ Fin.castAdd d)
          (column ∘ Fin.castAdd c)
          (Fin.revPerm index)).symm

/-- Rectangular horizontal placement has the tensor-product matrix
entry, with the two input and output cable blocks in their actual order. -/
theorem rectangularOperatorMatrix_rectangularHorizontalJuxtapose
    [CommSemiring R] {a b c d : ℕ}
    (first : OrderedGadget R domainCardinality (a + b))
    (second : OrderedGadget R domainCardinality (c + d))
    (row : Fin (b + d) → Domain domainCardinality)
    (column : Fin (a + c) → Domain domainCardinality) :
    (first.rectangularHorizontalJuxtapose second).rectangularOperatorMatrix
        row column =
      first.rectangularOperatorMatrix
          (row ∘ Fin.castAdd d)
          (column ∘ Fin.castAdd c) *
        second.rectangularOperatorMatrix
          (row ∘ Fin.natAdd b)
          (column ∘ Fin.natAdd a) := by
  simp only [rectangularOperatorMatrix_apply]
  unfold rectangularHorizontalJuxtapose
  rw [evaluate_castPortCount, evaluate_rotateExternalN,
    evaluate_juxtapose, evaluate_rotateExternalN]
  rw [rectangularHorizontalFirst_assignment,
    rectangularHorizontalSecond_assignment]

/-- A type-level output-width cast only reindexes the matrix row. -/
theorem rectangularOperatorMatrix_outputCast
    [CommSemiring R]
    {input output output' : ℕ} (houtput : output = output')
    (gadget : OrderedGadget R domainCardinality (input + output))
    (row : Fin output' → Domain domainCardinality)
    (column : Fin input → Domain domainCardinality) :
    (gadget.castPortCount (congrArg (input + ·) houtput)).rectangularOperatorMatrix
        row column =
      gadget.rectangularOperatorMatrix
        (row ∘ Fin.cast houtput) column := by
  cases houtput
  rfl

end SymPlGH.Diagram.OrderedGadget
