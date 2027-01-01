module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandFalse
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandTrue
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCarriedTensor
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The passage of the strand of the lift of the cell, carried to the pair of the cell (Lemmas 15.17 and 15.16)

Lemma 15.17 (the transported `X^c`; at the pair of the cell it is `X`), Lemma 15.16 (the strand of a
lift passes a word as the cable of its passages through the letters), Lemma 13.19.

At the pair of the cell the letters of all the shores at the slots of the cell are realized as the letters of the
cell, so the passage of the strand of the lift of the cell through a letter of the wire, or through the empty word,
transports to the passage of the strand of the cell. The passage through a word of the wire is the cable of its
passages through the letters, and the carried relation is closed under composition, tensor products and the
associators, so the passage through every word of the wire is carried:

* `carriedAt_pair₀_id_unit`, `carriedAt_pair₀_id_tensor`, `carriedAt_pair₀_id_word`: the identity of every word
  is carried to the pair of the cell;
* `carriedAt_pair₀_associator_inv`: the inverse associator of words with carried identities is carried;
* `carriedAt_pair₀_strandPass_wireLetter`, `carriedAt_pair₀_strandPass_nil`: the passages through a letter of the
  wire and through the empty word are carried;
* `carriedAt_pair₀_strandPass`: the passage of the strand through every word of the wire is carried to the pair
  of the cell (by `carriedAt_pair₀_iff`, the equality of the transports on the coordinates of the base words at the
  cell).
-/

@[expose] public section



noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker



namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.AlphY Notation.ExtCY_2
  Notation.RngY Notation.CBaseY Notation.LObjY Notation.CTY Notation.FBWY Notation.BWY Notation.FWAY Notation.WAY
  Notation.UcY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.AW_2

/-- **The identity of the empty word is carried to the pair of the cell.** -/
theorem carriedAt_pair₀_id_unit :
    CarriedAt Y (cellPair₀ Y) (@CategoryStruct.id AW _ FreeMonoidalCategory.unit)
      (𝟙 (copyWordAt Y (cellPair₀ Y) FreeMonoidalCategory.unit)) :=
  (carriedAt_pair₀_iff Y _ _).mpr ((submatrix_cast_self _ _).trans rfl)

/-- **The identity of a tensor product of words with carried identities is carried to the pair of the cell.** -/
theorem carriedAt_pair₀_id_tensor {U V : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))}
    (hU : CarriedAt Y (cellPair₀ Y) (@CategoryStruct.id AW _ U) (𝟙 (copyWordAt Y (cellPair₀ Y) U)))
    (hV : CarriedAt Y (cellPair₀ Y) (@CategoryStruct.id AW _ V) (𝟙 (copyWordAt Y (cellPair₀ Y) V))) :
    CarriedAt Y (cellPair₀ Y) (@CategoryStruct.id AW _ (U ⊗ V))
      (𝟙 (copyWordAt Y (cellPair₀ Y) U ⊗ copyWordAt Y (cellPair₀ Y) V)) :=
  (congrArg₂ (fun g h => CarriedAt Y (cellPair₀ Y) (U := U ⊗ V) (W := U ⊗ V) g h)
    (MonoidalCategory.id_tensorHom_id (C := AW) U V)
    (MonoidalCategory.id_tensorHom_id (copyWordAt Y (cellPair₀ Y) U) (copyWordAt Y (cellPair₀ Y) V))).mp
    (carriedAt_pair₀_tensor Y hU hV)

/-- **The identity of every word of the cell is carried to the pair of the cell**: the identities of the letters and
of the empty word are carried, and carried maps tensor. -/
theorem carriedAt_pair₀_id_word (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    CarriedAt Y (cellPair₀ Y) (@CategoryStruct.id AW _ U) (𝟙 (copyWordAt Y (cellPair₀ Y) U)) := by
  induction U with
  | of l => exact carriedAt_id_pair₀ Y l
  | unit => exact carriedAt_pair₀_id_unit Y
  | tensor U V hU hV => exact carriedAt_pair₀_id_tensor Y hU hV

/-- **The inverse associator of words with carried identities is carried to the pair of the cell.** -/
theorem carriedAt_pair₀_associator_inv {U V W : AW}
    (h : CarriedAt Y (cellPair₀ Y) (𝟙 ((U ⊗ V) ⊗ W))
      (𝟙 ((UcY[cellPair₀ Y, U] ⊗ UcY[cellPair₀ Y, V]) ⊗ UcY[cellPair₀ Y, W]))) :
    CarriedAt Y (cellPair₀ Y) (α_ U V W).inv (α_ UcY[cellPair₀ Y, U] UcY[cellPair₀ Y, V] UcY[cellPair₀ Y, W]).inv :=
  (congrArg₂ (fun g h => CarriedAt Y (cellPair₀ Y) (U := U ⊗ (V ⊗ W)) (W := (U ⊗ V) ⊗ W) g h)
    (Category.comp_id (α_ U V W).inv)
    (Category.comp_id (α_ UcY[cellPair₀ Y, U] UcY[cellPair₀ Y, V] UcY[cellPair₀ Y, W]).inv)).mp
    (carriedAt_pair₀_associator_inv_comp Y (U := U) (V := V) (W := W) (Z := (U ⊗ V) ⊗ W) h)

/-- **The passage of the strand of the lift through a letter of the wire is carried to the pair of the cell**
(Lemmas 15.17 and 15.16): the letters of all the shores at the slots of the cell are realized as the letters of the
cell. -/
theorem carriedAt_pair₀_strandPass_wireLetter (x b : Bool) :
    CarriedAt Y (cellPair₀ Y) ((StrandY x).pass (wireLetterWord Y b))
      (copyStrandPassF Y x UcY[cellPair₀ Y, wireLetterWord Y b]) := by
  cases x
  · exact carriedAt_pair₀_strandPass_false_wire Y b
  · exact carriedAt_pair₀_strandPass_true_wire Y b

/-- **The passage of the strand of the lift through the empty word is carried to the pair of the cell.** -/
theorem carriedAt_pair₀_strandPass_nil (x : Bool) :
    CarriedAt Y (cellPair₀ Y) ((StrandY x).pass (wireListWord Y []))
      (copyStrandPassF Y x UcY[cellPair₀ Y, wireListWord Y []]) := by
  cases x
  · exact carriedAt_pair₀_strandPass_false_nil Y
  · exact carriedAt_pair₀_strandPass_true_nil Y

/-- **The passage of the strand of the lift through a word of the wire is carried to the pair of the cell**
(Lemmas 15.17, 15.16 and 13.19): by induction on the word, the passage through `W_b ⊗ V` is the cable
`α⁻¹ (p W_b ▷ V) α (W_b ◁ p V) α⁻¹` on both sides, and the carried relation is closed under composition, whiskering
by carried identities and the associators. -/
theorem carriedAt_pair₀_strandPass (x : Bool) (l : List Bool) :
    CarriedAt Y (cellPair₀ Y) ((StrandY x).pass (wireListWord Y l))
      (copyStrandPassF Y x UcY[cellPair₀ Y, wireListWord Y l]) := by
  induction l with
  | nil => exact carriedAt_pair₀_strandPass_nil Y x
  | cons b l ih =>
    have c5 := carriedAt_pair₀_associator_inv Y (U := wireLetterWord Y b) (V := wireListWord Y l)
      (W := (StrandY x).obj)
      (carriedAt_pair₀_id_word Y ((wireLetterWord Y b ⊗ wireListWord Y l) ⊗ (StrandY x).obj))
    have c4 := carriedAt_pair₀_whiskerLeft Y (X := wireLetterWord Y b)
      (carriedAt_pair₀_id_word Y (wireLetterWord Y b)) ih
    have c3 := carriedAt_pair₀_associator_hom_comp Y (U := wireLetterWord Y b) (V := (StrandY x).obj)
      (W := wireListWord Y l) (Z := (wireLetterWord Y b ⊗ wireListWord Y l) ⊗ (StrandY x).obj)
      (CarriedAt.comp Y (cellPair₀ Y) c4 c5)
    have c2 := carriedAt_pair₀_whiskerRight Y (X := wireListWord Y l) (carriedAt_pair₀_id_word Y (wireListWord Y l))
      (carriedAt_pair₀_strandPass_wireLetter Y x b)
    have c1 := carriedAt_pair₀_associator_inv_comp Y (U := (StrandY x).obj) (V := wireLetterWord Y b)
      (W := wireListWord Y l) (Z := (wireLetterWord Y b ⊗ wireListWord Y l) ⊗ (StrandY x).obj)
      (CarriedAt.comp Y (cellPair₀ Y) c2 c3)
    have e₁ := (StrandY x).tensor (wireLetterWord Y b) (wireListWord Y l)
    have e₂ := copyStrandPassF_tensor Y x UcY[cellPair₀ Y, wireLetterWord Y b] UcY[cellPair₀ Y, wireListWord Y l]
    exact (congrArg₂ (fun g h => CarriedAt Y (cellPair₀ Y)
      (U := (StrandY x).obj ⊗ (wireLetterWord Y b ⊗ wireListWord Y l))
      (W := (wireLetterWord Y b ⊗ wireListWord Y l) ⊗ (StrandY x).obj) g h) e₁ e₂).mpr c1

end RNatCell

end SymPlGH.Evaluation.Odd.Record
