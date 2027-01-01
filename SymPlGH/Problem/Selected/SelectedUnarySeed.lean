module

public import SymPlGH.Problem.Placed.PlacedUnaryPalette

/-!
# Add a fixed finite family of normalized actual unaries

The original labels remain available with their original grades.
Each selected tensor is divided by one live entry. Its new label
uses the opposite compensated current of the original root.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.UnmarkedUnary (Colour)
open scoped Classical BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

/-- The fixed finite family of actual unaries selected on each shore. -/
structure SelectedUnaryBank (R : ResiduePalette P) where
  leftCount : ℕ
  rightCount : ℕ
  left : Fin leftCount → SelectedUnary R false
  right : Fin rightCount → SelectedUnary R true

namespace SelectedUnaryBank

def addLabels {X : Type*} {n : ℕ} (old : List X) (extra : Fin n → X) : List X :=
  List.ofFn (Sum.elim old.get extra ∘ finSumFinEquiv.symm)

def SelectedUnarySeed.labelEquiv {X : Type*} {n : ℕ} (old : List X) (extra : Fin n → X) :
    Fin old.length ⊕ Fin n ≃ Fin (addLabels old extra).length :=
  finSumFinEquiv.trans (finCongr (by simp [addLabels]))
open SelectedUnarySeed

theorem get_labelEquiv {X : Type*} {n : ℕ} (old : List X) (extra : Fin n → X)
    (i : Fin old.length ⊕ Fin n) :
    (addLabels old extra).get (labelEquiv old extra i) = Sum.elim old.get extra i := by
  unfold addLabels
  rw [List.get_ofFn]
  have idx : ⟨(labelEquiv old extra i).val,
      by simpa [addLabels] using (labelEquiv old extra i).isLt⟩ = finSumFinEquiv i := rfl
  change Sum.elim old.get extra (finSumFinEquiv.symm ⟨(labelEquiv old extra i).val, _⟩) = _
  rw [idx,Equiv.symm_apply_apply]

variable (B : SelectedUnaryBank R)

/-- The normalized table of the `i`-th left unary of the seed. -/
def leftTable (i : Fin B.leftCount) (x : Fin l) : P.field.K :=
  (B.left i).normalized ⟨.inl x,rfl⟩

/-- The normalized table of the `i`-th right unary of the seed. -/
def rightTable (i : Fin B.rightCount) (y : Fin r) : P.field.K :=
  (B.right i).normalized ⟨.inr y,rfl⟩

def leftGenGrade : Fin P.leftFields.length ⊕ Fin B.leftCount → Fin R.leftOrder
  | .inl i => ⟨R.left_grade i,R.leftGrade_lt i⟩
  | .inr i =>
    let _ : NeZero (R.shoreOrder false) := ⟨R.leftPositive.ne'⟩
    ⟨(B.left i).grade.val,(B.left i).grade.val_lt⟩

def rightGenGrade : Fin P.rightFields.length ⊕ Fin B.rightCount → Fin R.rightOrder
  | .inl i => ⟨R.right_grade i,R.rightGrade_lt i⟩
  | .inr i =>
    let _ : NeZero (R.shoreOrder true) := ⟨R.rightPositive.ne'⟩
    ⟨(B.right i).grade.val,(B.right i).grade.val_lt⟩

theorem left_singleton (i : Fin P.leftFields.length) :
    shoreWordValue P false [i] = P.leftFields.get i ∘ leftUnaryIndex := by
  funext x
  rcases x with ⟨c,fits⟩
  rcases c with a | b
  · exact (shoreWordValue_left [i] a).trans (by simp [gradedProductTable_apply,leftUnaryIndex])
  · cases fits

theorem right_singleton (i : Fin P.rightFields.length) :
    shoreWordValue P true [i] = P.rightFields.get i ∘ rightUnaryIndex := by
  funext x
  rcases x with ⟨c,fits⟩
  rcases c with a | b
  · cases fits
  · exact (shoreWordValue_right [i] b).trans (by simp [gradedProductTable_apply,rightUnaryIndex])

theorem left_normalized (i : Fin B.leftCount) :
    (B.left i).normalized = B.leftTable i ∘ leftUnaryIndex := by
  funext x
  rcases x with ⟨c,fits⟩
  rcases c with a | b
  · rfl
  · cases fits

theorem right_normalized (i : Fin B.rightCount) :
    (B.right i).normalized = B.rightTable i ∘ rightUnaryIndex := by
  funext x
  rcases x with ⟨c,fits⟩
  rcases c with a | b
  · cases fits
  · rfl

def leftGenPlacement (i : Fin P.leftFields.length ⊕ Fin B.leftCount) :
    PlacedUnaryField R false (B.leftGenGrade i).val
      (Sum.elim P.leftFields.get B.leftTable i ∘ leftUnaryIndex) := by
  cases i with
  | inl j =>
    exact left_singleton j ▸ PlacedUnaryField.ofWord R false [j]
  | inr j =>
    let _ : NeZero (R.shoreOrder false) := ⟨R.leftPositive.ne'⟩
    exact (ZMod.natCast_zmod_val (B.left j).grade).symm ▸
      B.left_normalized j ▸ (B.left j).placement

def rightGenPlacement (i : Fin P.rightFields.length ⊕ Fin B.rightCount) :
    PlacedUnaryField R true (B.rightGenGrade i).val
      (Sum.elim P.rightFields.get B.rightTable i ∘ rightUnaryIndex) := by
  cases i with
  | inl j =>
    exact right_singleton j ▸ PlacedUnaryField.ofWord R true [j]
  | inr j =>
    let _ : NeZero (R.shoreOrder true) := ⟨R.rightPositive.ne'⟩
    exact (ZMod.natCast_zmod_val (B.right j).grade).symm ▸
      B.right_normalized j ▸ (B.right j).placement

/-- The generator palette is the old alphabet with one extra
normalized field for every selected literal unary. -/
def seed : PlacedUnaryPalette R where
  leftFields := addLabels P.leftFields B.leftTable
  rightFields := addLabels P.rightFields B.rightTable
  left_grade j := B.leftGenGrade ((labelEquiv P.leftFields B.leftTable).symm j)
  right_grade j := B.rightGenGrade ((labelEquiv P.rightFields B.rightTable).symm j)
  leftPlacement j := by
    let number := labelEquiv P.leftFields B.leftTable
    let i := number.symm j
    have read : (addLabels P.leftFields B.leftTable).get j = Sum.elim P.leftFields.get B.leftTable i :=
      (congrArg (addLabels P.leftFields B.leftTable).get (number.apply_symm_apply j).symm).trans
        (get_labelEquiv _ _ i)
    exact (congrArg (· ∘ leftUnaryIndex) read.symm) ▸ B.leftGenPlacement i
  rightPlacement j := by
    let number := labelEquiv P.rightFields B.rightTable
    let i := number.symm j
    have read : (addLabels P.rightFields B.rightTable).get j = Sum.elim P.rightFields.get B.rightTable i :=
      (congrArg (addLabels P.rightFields B.rightTable).get (number.apply_symm_apply j).symm).trans
        (get_labelEquiv _ _ i)
    exact (congrArg (· ∘ rightUnaryIndex) read.symm) ▸ B.rightGenPlacement i

/-- An old left field label as a label of the seeded presentation. -/
def oldLeftLabel (i : Fin P.leftFields.length) : Fin B.seed.leftFields.length :=
  labelEquiv P.leftFields B.leftTable (.inl i)

/-- An old right field label as a label of the seeded presentation. -/
def oldRightLabel (i : Fin P.rightFields.length) : Fin B.seed.rightFields.length :=
  labelEquiv P.rightFields B.rightTable (.inl i)

/-- An old left label of the seed has its original table. -/
theorem oldLeftLabel_table (i : Fin P.leftFields.length) :
    B.seed.leftFields.get (B.oldLeftLabel i) = P.leftFields.get i :=
  get_labelEquiv _ _ (.inl i)

/-- An old right label of the seed has its original table. -/
theorem oldRightLabel_table (i : Fin P.rightFields.length) :
    B.seed.rightFields.get (B.oldRightLabel i) = P.rightFields.get i :=
  get_labelEquiv _ _ (.inl i)

/-- An old left label of the seed has its original grade. -/
theorem oldLeftLabel_grade (i : Fin P.leftFields.length) :
    (B.seed.left_grade (B.oldLeftLabel i)).val = R.left_grade i := by
  change (B.leftGenGrade ((labelEquiv _ _).symm (labelEquiv P.leftFields B.leftTable (Sum.inl i)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- An old right label of the seed has its original grade. -/
theorem oldRightLabel_grade (i : Fin P.rightFields.length) :
    (B.seed.right_grade (B.oldRightLabel i)).val = R.right_grade i := by
  change (B.rightGenGrade ((labelEquiv _ _).symm (labelEquiv P.rightFields B.rightTable (Sum.inl i)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end SelectedUnaryBank
end SymPlGH.TwoSorted
