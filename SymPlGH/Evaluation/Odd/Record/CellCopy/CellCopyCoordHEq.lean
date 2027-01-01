module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPinCell
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyList
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellPin.Notation

/-!
# The coordinates of the copy words do not depend on the position pairs (Section 15)

See Section 15.

The base word of a word over the alphabet of all the shores depends only on its realization word, and the
identifications of the coordinates of the copy words are casts and the splittings of the realization words. So they
agree, through the casts of the coordinates, at any two lists of codes at position pairs with the same codes:

* `copyWireAppend_heq`, `copyCellWord_rword_fst`: the splitting of a realization word read through equalities of the two
  two parts; the realization word of a copy word depends only on its codes;
* `pairsEquiv_heq`, `cellCopyEquiv_heq`, `cellPinEquiv_heq`: **the identifications `pairsEquiv`, `cellCopyEquiv`
  and `cellPinEquiv` at two lists (two position pairs `c`, `c'`) with the same codes agree on heterogeneously equal
  coordinates**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.FExtY Notation.FRngY Notation.FAlphY Notation.FBWY Notation.FWAY Notation.FBaseY
  Notation.FCTY Notation.PPY_cellPin

/-- The splitting of a realization word read through equalities of the two parts. -/
theorem copyWireAppend_heq {T₁ T₂ T₁' T₂' : List Bool} (e₁ : T₁ = T₁') (e₂ : T₂ = T₂')
    {z : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (T₁ ++ T₂)))}
    {z' : Fine.wordTy (YB) ((FBWY) ((FExtY).wordObj (T₁' ++ T₂')))} (hz : HEq z z') :
    HEq ((FWAY) T₁ T₂ z).1 ((FWAY) T₁' T₂' z').1 ∧ HEq ((FWAY) T₁ T₂ z).2 ((FWAY) T₁' T₂' z').2 := by
  subst e₁ e₂
  cases hz
  exact ⟨HEq.rfl, HEq.rfl⟩

open scoped Notation.AlphY

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))

/-- **The realization word of the copy word of a list of codes does not depend on their position pairs.** -/
theorem copyCellWord_rword_codes (ts : List N.τ) :
    ∀ cs cs' : Fin ts.length → PositionPair S.outer Y.O,
      (FAlphY).rword (copyCellWord Y Sw (codesAtPairs Y N ts cs)) =
        (FAlphY).rword (copyCellWord Y Sw (codesAtPairs Y N ts cs')) := by
  induction ts with
  | nil => exact fun _ _ => rfl
  | cons t ts ih =>
    intro cs cs'
    have e₁ := (copy_rword_atPair Y (cs 0) (Sw t)).trans (copy_rword_atPair Y (cs' 0) (Sw t)).symm
    have e₂ := ih (fun i => cs i.succ) (fun i => cs' i.succ)
    exact congrArg₂ (· ++ ·) e₁ e₂

/-- **The coordinates `pairsEquiv` of the copy words of a list of codes at two families of position pairs agree on
heterogeneously equal coordinates.** -/
theorem pairsEquiv_heq (ts : List N.τ) :
    ∀ (cs cs' : Fin ts.length → PositionPair S.outer Y.O)
      (y : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (codesAtPairs Y N ts cs))))
      (y' : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (codesAtPairs Y N ts cs')))), HEq y y' →
        pairsEquiv Y N Sw ts cs y = pairsEquiv Y N Sw ts cs' y' := by
  induction ts with
  | nil =>
    intro _ _ _ _ _
    rfl
  | cons t ts ih =>
    intro cs cs' y y' hy
    have e₁ := (copy_rword_atPair Y (cs 0) (Sw t)).trans (copy_rword_atPair Y (cs' 0) (Sw t)).symm
    have k := copyWireAppend_heq Y e₁ (copyCellWord_rword_codes Y N Sw ts (fun i => cs i.succ) (fun i => cs' i.succ)) hy
    exact Prod.ext (eq_of_heq ((cast_heq _ _).trans (k.1.trans (cast_heq _ _).symm)))
      (ih (fun i => cs i.succ) (fun i => cs' i.succ) _ _ k.2)

/-- The realization word of the copy word at `c` does not depend on `c`. -/
theorem copyCellWord_rword_pairs (c c' : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c)) = (FAlphY).rword (copyCellWord Y Sw (newPairs Y N c')) := by
  have e₁ := congrArg (fun l : List (N.τ × PositionPair S.outer Y.O) => (FAlphY).rword (copyCellWord Y Sw l))
    (newPairs_eq_codesAtPairs Y N c)
  have e₂ := congrArg (fun l : List (N.τ × PositionPair S.outer Y.O) => (FAlphY).rword (copyCellWord Y Sw l))
    (newPairs_eq_codesAtPairs Y N c')
  exact e₁.trans ((copyCellWord_rword_codes Y N Sw _ _ _).trans e₂.symm)

/-- **The coordinates of the copy words at two position pairs `c`, `c'` agree through the cast.** -/
theorem cellCopyEquiv_heq (c c' : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (y : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c))))
    (y' : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c')))) (hy : HEq y y') :
    cellCopyEquiv Y N Sw c y = cellCopyEquiv Y N Sw c' y' := by
  have h₁ := cellCopyEquiv_eq_pairsEquiv Y N Sw c y _ (cast_heq (congrArg (fun l => Fine.wordTy (YB)
    (copyBase Y (copyCellWord Y Sw l))) (newPairs_eq_codesAtPairs Y N c)) y).symm
  have h₂ := cellCopyEquiv_eq_pairsEquiv Y N Sw c' y' _ (cast_heq (congrArg (fun l => Fine.wordTy (YB)
    (copyBase Y (copyCellWord Y Sw l))) (newPairs_eq_codesAtPairs Y N c')) y').symm
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  exact pairsEquiv_heq Y N Sw _ _ _ _ _ ((cast_heq _ _).trans (hy.trans (cast_heq _ _).symm))

/-- **The coordinates of the copy words beside a carried word at two position pairs agree through the cast.** -/
theorem cellPinEquiv_heq (c c' : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (V : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool)))
    (y : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c) ⊗ cellWordAtPair Y.M Y.O (cellPair₀ Y) V)))
    (y' : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw (newPairs Y N c') ⊗
      cellWordAtPair Y.M Y.O (cellPair₀ Y) V))) (hy : HEq y y') :
    cellPinEquiv Y N Sw c V y = cellPinEquiv Y N Sw c' V y' := by
  have k := copyWireAppend_heq Y (copyCellWord_rword_pairs Y N Sw c c') rfl hy
  exact Prod.ext (cellCopyEquiv_heq Y N Sw c c' _ _ k.1) (eq_of_heq ((cast_heq _ _).trans (k.2.trans (cast_heq _ _).symm)))

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
