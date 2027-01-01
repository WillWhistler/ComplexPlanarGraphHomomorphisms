module

public import SymPlGH.Problem.Spectator.SpectatorExpandedQueries
public import SymPlGH.Problem.TwoSorted.TwoSortedBalancedScalarProgram

/-!
# The four-spin quotient of the positive spectator

The quotient keeps every tagged mark and takes the zero-copy
representative of each physical twin pair. A private vertex sums
both copies, while an exposed vertex is pinned on that representative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

namespace SymPlGH.TwoSorted.Spectator

open SymPlGH SymPlGH.Complexity.Structured SymPlGH.Bridge SymPlGH.Reduction.Exact
open scoped Classical Matrix BigOperators

/-- The original colour and its four-state spectator spin. -/
def walshColourNumber (d : ℕ) : Fin d × Spin ≃ Fin (d*4) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by
    norm_num [Spin,Fintype.card_fun,ZMod.card]))).trans finProdFinEquiv

/-- A Walsh colour as a physical colour with twin bit zero. -/
def zeroCopy (d : ℕ) (i : Fin (d*4)) : Fin (d*8) :=
  let a := (walshColourNumber d).symm i
  physicalColourNumber d (a.1,a.2,0)

/-- A physical colour as a Walsh colour, forgetting the twin bit. -/
def forgetCopy (d : ℕ) (i : Fin (d*8)) : Fin (d*4) :=
  let a := (physicalColourNumber d).symm i
  walshColourNumber d (a.1,a.2.1)

/-- Forgetting the copy of the zero copy of a colour returns the colour. -/
@[simp] theorem forgetCopy_zeroCopy (d : ℕ) (i : Fin (d*4)) : forgetCopy d (zeroCopy d i) = i := by
  simp only [forgetCopy,zeroCopy,Equiv.symm_apply_apply,Prod.eta,Equiv.apply_symm_apply]

variable {l r period : ℕ} {P : Presentation l r} {R : ResiduePalette P} (positive : 0 < period)

local notation "Expanded" => expandedResidue R period positive
local notation "Physical" => expandedPresentation R period
local notation "K" => P.field.K

/-- Keep the original tagged placement tables on the literal
zero-copy slice. Its edges have the four-state Walsh table. -/
def walshPresentation (R : ResiduePalette P) (period : ℕ) : Presentation (l*4) (r*4) where
  field := P.field
  block i j := (expandedPresentation R period).block (zeroCopy l i) (zeroCopy r j)
  leftFields := (expandedPresentation R period).leftFields.map (· ∘ zeroCopy l)
  rightFields := (expandedPresentation R period).rightFields.map (· ∘ zeroCopy r)

/-- The left labels of the expanded and Walsh presentations correspond. -/
def walshLeftLabel : Fin (expandedPresentation R period).leftFields.length ≃
    Fin (walshPresentation R period).leftFields.length :=
  finCongr (List.length_map _).symm

/-- The right labels of the expanded and Walsh presentations correspond. -/
def walshRightLabel : Fin (expandedPresentation R period).rightFields.length ≃
    Fin (walshPresentation R period).rightFields.length :=
  finCongr (List.length_map _).symm

/-- The residue palette of the Walsh presentation, with both shore orders equal to the period. -/
def walshResidue : ResiduePalette (walshPresentation R period) where
  leftOrder := period
  rightOrder := period
  leftPositive := positive
  rightPositive := positive
  left_grade mark := (Expanded).left_grade (walshLeftLabel.symm mark)
  right_grade mark := (Expanded).right_grade (walshRightLabel.symm mark)
  leftGrade_lt mark := (Expanded).leftGrade_lt (walshLeftLabel.symm mark)
  rightGrade_lt mark := (Expanded).rightGrade_lt (walshRightLabel.symm mark)

local notation "Quotient" => walshResidue (R := R) positive
local notation "SpinTable" => walshPresentation R period

/-- The block of the Walsh spin table at the colours of `x` and `y` is the block of `P` at their
    base colours times the Walsh sign of their spins. -/
@[simp] theorem walsh_block (x : Fin l × Spin) (y : Fin r × Spin) :
    (SpinTable).block (walshColourNumber l x) (walshColourNumber r y) =
      P.block x.1 y.1 * (walsh x.2 y.2 : K) := by
  have leftRead : zeroCopy l (walshColourNumber l x) = physicalColourNumber l (x.1,x.2,0) := by
    simp only [zeroCopy,Equiv.symm_apply_apply]
  have rightRead : zeroCopy r (walshColourNumber r y) = physicalColourNumber r (y.1,y.2,0) := by
    simp only [zeroCopy,Equiv.symm_apply_apply]
  change (Physical).block (zeroCopy l _) (zeroCopy r _) = _
  rw [leftRead,rightRead,expanded_block]
  have scalar : physicalWalsh (x.2,0) (y.2,0) = walsh x.2 y.2 := by
    simp [physicalWalsh,twinPhase]
  rw [scalar]

/-- The Walsh left label of a mark reads the physical left field at the zero copy. -/
@[simp] theorem walshLeftLabel_value (mark : Fin (Physical).leftFields.length) (x : Fin (l*4)) :
    (SpinTable).leftFields.get (walshLeftLabel mark) x = (Physical).leftFields.get mark (zeroCopy l x) := by
  change (((Physical).leftFields.map (· ∘ zeroCopy l))[mark.val]'(by
    simpa only [List.length_map] using mark.isLt)) x = _
  rw [List.getElem_map]
  rfl

/-- The Walsh right label of a mark reads the physical right field at the zero copy. -/
@[simp] theorem walshRightLabel_value (mark : Fin (Physical).rightFields.length) (y : Fin (r*4)) :
    (SpinTable).rightFields.get (walshRightLabel mark) y = (Physical).rightFields.get mark (zeroCopy r y) := by
  change (((Physical).rightFields.map (· ∘ zeroCopy r))[mark.val]'(by
    simpa only [List.length_map] using mark.isLt)) y = _
  rw [List.getElem_map]
  rfl

/-- A physical fielded input with its marks relabelled for the Walsh presentation. -/
abbrev walshMarkRows (input : FieldedInput (Physical)) : FieldedInput (SpinTable) where
  graph := input.graph
  leftMarks v := (input.leftMarks v).map walshLeftLabel
  rightMarks v := (input.rightMarks v).map walshRightLabel

/-- A Walsh fielded input with its marks relabelled for the physical presentation. -/
abbrev physicalMarkRows (input : FieldedInput (SpinTable)) : FieldedInput (Physical) where
  graph := input.graph
  leftMarks v := (input.leftMarks v).map walshLeftLabel.symm
  rightMarks v := (input.rightMarks v).map walshRightLabel.symm

/-- The Walsh quotient keeps left mark grades. -/
theorem walshMarkRows_grade_left (input : FieldedInput (Physical)) (v : Fin input.graph.val.leftVertices) :
    (((walshMarkRows input).leftMarks v).map (Quotient).left_grade).sum =
      ((input.leftMarks v).map (Expanded).left_grade).sum := by
  simp only [List.map_map,Function.comp_def,walshResidue,Equiv.symm_apply_apply]

/-- The Walsh quotient keeps right mark grades. -/
theorem walshMarkRows_grade_right (input : FieldedInput (Physical)) (v : Fin input.graph.val.rightVertices) :
    (((walshMarkRows input).rightMarks v).map (Quotient).right_grade).sum =
      ((input.rightMarks v).map (Expanded).right_grade).sum := by
  simp only [List.map_map,Function.comp_def,walshResidue,Equiv.symm_apply_apply]

theorem physicalMarkRows_grade_left (input : FieldedInput (SpinTable)) (v : Fin input.graph.val.leftVertices) :
    (((physicalMarkRows input).leftMarks v).map (Expanded).left_grade).sum =
      ((input.leftMarks v).map (Quotient).left_grade).sum := by
  simp only [List.map_map,Function.comp_def,walshResidue]

theorem physicalMarkRows_grade_right (input : FieldedInput (SpinTable)) (v : Fin input.graph.val.rightVertices) :
    (((physicalMarkRows input).rightMarks v).map (Expanded).right_grade).sum =
      ((input.rightMarks v).map (Quotient).right_grade).sum := by
  simp only [List.map_map,Function.comp_def,walshResidue]

/-- The same graph and marked occurrences are legal on the
four-state quotient. All grade sums use the original full period. -/
def walshInputEquiv : ResidueInput (Expanded) ≃ ResidueInput (Quotient) where
  toFun input := ⟨walshMarkRows input.val, by
    constructor
    · intro v
      change (((walshMarkRows input.val).leftMarks v).map (Quotient).left_grade).sum % period = _
      rw [walshMarkRows_grade_left positive input.val v]
      exact input.property.1 v
    · intro v
      change (((walshMarkRows input.val).rightMarks v).map (Quotient).right_grade).sum % period = _
      rw [walshMarkRows_grade_right positive input.val v]
      exact input.property.2 v⟩
  invFun input := ⟨physicalMarkRows input.val, by
    constructor
    · intro v
      change (((physicalMarkRows input.val).leftMarks v).map (Expanded).left_grade).sum % period = _
      rw [physicalMarkRows_grade_left positive input.val v]
      exact input.property.1 v
    · intro v
      change (((physicalMarkRows input.val).rightMarks v).map (Expanded).right_grade).sum % period = _
      rw [physicalMarkRows_grade_right positive input.val v]
      exact input.property.2 v⟩
  left_inv input := by
    rcases input with ⟨⟨graph,left,right⟩,legal⟩
    apply Subtype.ext
    simp [walshMarkRows,physicalMarkRows,List.map_map,Function.comp_def]
  right_inv input := by
    rcases input with ⟨⟨graph,left,right⟩,legal⟩
    apply Subtype.ext
    simp [walshMarkRows,physicalMarkRows,List.map_map,Function.comp_def]

/-- The Walsh quotient keeps the graph. -/
@[simp] theorem walshInputEquiv_graph (input : ResidueInput (Expanded)) :
    (walshInputEquiv positive input).val.graph = input.val.graph := rfl

variable {n : ℕ} {word : Fin n → Bool}

end SymPlGH.TwoSorted.Spectator
