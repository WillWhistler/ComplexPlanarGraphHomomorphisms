module

public import SymPlGH.Evaluation.Odd.Record.CompositeCarriedCancel
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The product of the two carried old head fibres on the second letter (Lemmas 15.17 and 15.18)

Lemmas 15.17 and 15.18.

The carried fibre of an old head action at the copied point is the mate of its slice, `1 ⊗ B_(r x')ᵀ ⊗ 1`
(`headAction_carriedFibre_mate`). The blocks of the COPY passage are self-adjoint, so `Bᵀ = conj B`, and the product of
the two carried head fibres is the conjugate joint head block on the second letter, `1 ⊗ conj(B_(r hL) B_(r hR)) ⊗ 1`
(`carriedHeads_eq_onLetterTwo`), with no commutation of the two heads. This is the premise `hF` of
`compositeCarried_traces_cancel_row`, which therefore holds with the row forms, `Q = Q P` and the centre's middle
actions on the first letter alone (`compositeCarried_traces_cancel_heads`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open ResolvedChargedData
open ComplexRecordData (codeBlock carriedFibre)
open scoped Kronecker

/-- The transpose of a self-adjoint matrix is its conjugate. -/
theorem transpose_eq_map_star_of_herm {B : Type} {M : Matrix B B ℂ} (hM : Mᴴ = M) : Mᵀ = M.map star := by
  ext a b
  have e := congrFun (congrFun hM b) a
  rw [Matrix.conjTranspose_apply] at e
  rw [Matrix.transpose_apply, Matrix.map_apply, ← e]

/-- Entrywise conjugation is multiplicative. -/
theorem matrixMapStar_mul {B : Type} [Fintype B] (X Y : Matrix B B ℂ) : (X * Y).map star = X.map star * Y.map star := by
  ext a b
  simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul']

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

open scoped Notation.JI Notation.PW Notation.HJ Notation.HZ Notation.A1 Notation.PassJ_Fh Notation.PassF_Dh
  Notation.HL_HR

/-- **The product of the two carried old head fibres is the conjugate joint head block on the second letter**
(Lemmas 15.17 and 15.18). -/
theorem carriedHeads_eq_onLetterTwo (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType)
    (j : Fin 2) (hL : HL) (hR : HR) : Fh j hL hR = onLetterTwo (A := Fin q) ((Dh j hL hR).map star) := by
  have hm : ∀ (o : Bool) (x' : ((openedNewCodes Dt L).family.code (Sum.inl o)).H),
      carriedFibre (PassJ j (Sum.inl o)) (fun g => (placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) o j) g)ᴴ)
        x' = onLetterTwo (A := Fin q) ((passageBlock (PassF j (Sum.inl o)) (copiedPt S o) x').map star) := by
    intro o x'
    have hA : CheckerboardBlockProjections (PassF j (Sum.inl o)) :=
      FrobPassLaws.magic_of_isCopy ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        j).laws (Sum.inl o)) (FrobCode.copy_isCopy _)
    have hs : placeSlice (headAction (Dt := Dt) (L := L) (copiedPt S) o j) x' =
        passageBlock (PassF j (Sum.inl o)) (copiedPt S o) x' ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) :=
      placeSlice_copyRowAction _ _ _
    rw [headAction_carriedFibre_mate o j
      (fun x' => openedNewCodes_pair_oldMate C finite o j x' (copiedPt S o)) x', hs, pairMate_kron_one]
    have hH : (passageBlock (PassF j (Sum.inl o)) (copiedPt S o) x')ᴴ =
        passageBlock (PassF j (Sum.inl o)) (copiedPt S o) x' :=
      (hA.hermitian (show ((openedNewCodes Dt L).family.code (Sum.inl o)).H from copiedPt S o) x').eq
    rw [transpose_eq_map_star_of_herm hH]
  rw [hm false hL, hm true hR, onLetterTwo_mul, matrixMapStar_mul]

end SymPlGH.Evaluation.Odd.Record
