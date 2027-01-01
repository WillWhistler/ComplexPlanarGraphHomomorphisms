module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCarriedTensorAt
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyCarriedAll
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBaseNat
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyIds
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The identity of every word of the cell is carried to every position pair (Lemma 15.17)

See Lemma 15.17.

* `carriedAt_id_unit`: the identity of the empty word is carried to every position pair (both transports are `1`);
* `carriedAt_id_tensor`: the identity of a tensor product of words with carried identities is carried;
* `carriedAt_id_word`: **the identity of every word of the cell is carried to every position pair**, from the letters
  (`carriedAt_id_letter_exch`), the empty word and the tensor products (`carriedAt_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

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

open scoped Notation.LObjY Notation.FAlphY Notation.AW_2

/-- **The identity of the empty word is carried to every position pair**: both transports are `1`. -/
theorem carriedAt_id_unit (c : PositionPair S.outer Y.O) :
    CarriedAt Y c (@CategoryStruct.id AW _ FreeMonoidalCategory.unit)
      (𝟙 (copyWordAt Y c FreeMonoidalCategory.unit)) := by
  have hc : copyTransport Y (𝟙 (copyWordAt Y c FreeMonoidalCategory.unit)) = 1 :=
    (congrArg (copyTransportE Y) (((FAlphY).realize_id _).trans
      ((FAlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _)
        (copyWordAt Y c FreeMonoidalCategory.unit) (by exact trivial)))).trans
      (copyTransportE_id_of_coiso Y (copy_wordObj_coiso Y _))
  unfold CarriedAt
  exact ((congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (copyBaseEquiv Y c FreeMonoidalCategory.unit).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (copyBaseEquiv Y c FreeMonoidalCategory.unit).symm)) hc).trans
      (Matrix.submatrix_one_equiv _)).trans
      ((kronConj_one (Y.O.res.α_unitary (cellExch Y c))).symm.trans
        (congrArg (kronConj (Y.O.res.α (cellExch Y c)))
          (cellTransport_id_wire Y (V := FreeMonoidalCategory.unit) (by exact trivial)).symm))

/-- **The identity of a tensor product of words with carried identities is carried to the pair.** -/
theorem carriedAt_id_tensor (c : PositionPair S.outer Y.O) {U V : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))}
    (hU : CarriedAt Y c (@CategoryStruct.id AW _ U) (𝟙 (copyWordAt Y c U)))
    (hV : CarriedAt Y c (@CategoryStruct.id AW _ V) (𝟙 (copyWordAt Y c V))) :
    CarriedAt Y c (@CategoryStruct.id AW _ (U ⊗ V)) (𝟙 (copyWordAt Y c U ⊗ copyWordAt Y c V)) :=
  (congrArg₂ (fun g h => CarriedAt Y c (U := U ⊗ V) (W := U ⊗ V) g h)
    (MonoidalCategory.id_tensorHom_id (C := AW) U V)
    (MonoidalCategory.id_tensorHom_id (copyWordAt Y c U) (copyWordAt Y c V))).mp
    (carriedAt_tensor Y hU hV)

/-- **The identity of every word of the cell is carried to every position pair** (Lemma 15.17). -/
theorem carriedAt_id_word (c : PositionPair S.outer Y.O) (U : FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) :
    CarriedAt Y c (@CategoryStruct.id AW _ U) (𝟙 (copyWordAt Y c U)) := by
  induction U with
  | of l => exact carriedAt_id_letter_exch Y c l
  | unit => exact carriedAt_id_unit Y c
  | tensor U V hU hV => exact carriedAt_id_tensor Y c hU hV

end RNatCell

end SymPlGH.Evaluation.Odd.Record
