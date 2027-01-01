module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeOwnPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortsRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireRelPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The codes of the cell with the comparison codes on their sub-codes passing the record word of a vacuum lift

See Lemmas 15.17 and 13.19.

At the codes of the cell at the sorts with the comparison codes on their sub-codes (`sortsLeftD`):

* `passNatural_cabCompress`: an isometry natural for a passage keeping `v vᴴ` is natural, read through `v`, for the
  compressed passage;
* `RNatCell.sortsLetterTqD`: the half-passages of the words of the codes through the letters, on their opened
  coordinates;
* `RNatCell.sortsLeftD_passW_emb`: the isometry of each code is natural for its half-passages through the letters;
* `RNatCell.sortsOwnPassD`: the passage of the carrier of the base word of a word of the cell back through the opened
  coordinates of a code, by the half-passages of its word through the letters of the realization;
* `RNatCell.sortsLeftD_codes_natural`: each code is natural for its passage through the record word of a vacuum lift
  and `sortsOwnPassD`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open scoped Kronecker

section Compress

variable {X H K I : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]
  [Fintype I] [DecidableEq I]

/-- **An isometry natural for a passage keeping `v vᴴ` is natural, read through `v`, for the compressed passage**:
from `T (E ⊗ 1) = (1 ⊗ E) P` and `P` keeping `v vᴴ`, `T (E v ⊗ 1) = (1 ⊗ E v) (1 ⊗ vᴴ) P (v ⊗ 1)`. -/
theorem passNatural_cabCompress (P : Matrix (X × H) (H × X) ℂ) (T : Matrix (X × I) (I × X) ℂ) (E : Matrix I H ℂ)
    (v : Matrix H K ℂ) (hv : vᴴ * v = 1) (hkeep : MatrixPassNatural P P (v * vᴴ)) (h : MatrixPassNatural P T E) :
    MatrixPassNatural (cabCompress v P) T (E * v) := by
  unfold MatrixPassNatural at hkeep h ⊢
  rw [cabCompress_eq]
  have a : (E * v) ⊗ₖ (1 : Matrix X X ℂ) = (E ⊗ₖ (1 : Matrix X X ℂ)) * (v ⊗ₖ (1 : Matrix X X ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have b : ((1 : Matrix X X ℂ) ⊗ₖ (E * v)) * ((1 : Matrix X X ℂ) ⊗ₖ vᴴ) =
      ((1 : Matrix X X ℂ) ⊗ₖ E) * ((1 : Matrix X X ℂ) ⊗ₖ (v * vᴴ)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc]
  have c : ((v * vᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * (v ⊗ₖ (1 : Matrix X X ℂ)) = v ⊗ₖ (1 : Matrix X X ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_assoc, hv, Matrix.mul_one]
  calc T * ((E * v) ⊗ₖ (1 : Matrix X X ℂ))
      = T * (E ⊗ₖ (1 : Matrix X X ℂ)) * (v ⊗ₖ (1 : Matrix X X ℂ)) := by rw [a, Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ E) * P * (((v * vᴴ) ⊗ₖ (1 : Matrix X X ℂ)) * (v ⊗ₖ (1 : Matrix X X ℂ))) := by
        rw [h, c]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ E) * (P * ((v * vᴴ) ⊗ₖ (1 : Matrix X X ℂ))) * (v ⊗ₖ (1 : Matrix X X ℂ)) := by
        simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ E) * ((1 : Matrix X X ℂ) ⊗ₖ (v * vᴴ)) * P * (v ⊗ₖ (1 : Matrix X X ℂ)) := by
        rw [hkeep]; simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix X X ℂ) ⊗ₖ (E * v)) * (((1 : Matrix X X ℂ) ⊗ₖ vᴴ) * P * (v ⊗ₖ (1 : Matrix X X ℂ))) := by
        rw [← b]; simp only [Matrix.mul_assoc]

end Compress

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.YB Notation.CBaseY Notation.AlphY Notation.NYD

/-- **The half-passage of the word of a code of the cell with the comparison codes on their sub-codes through a
letter**, on the opened coordinates of the code (`letterTq` read through `keptIdxEquiv`). -/
def sortsLetterTqD (b : Bool) : ∀ t, Matrix (Fin q × openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
    (openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word × Fin q) ℂ
  | .grade => reindexMatrixPassage (keptIdxEquiv Y (sc .grade).U) (letterTq Y (sc .grade).Pw b)
  | .centre => reindexMatrixPassage (keptIdxEquiv Y (sc .centre).U) (letterTq Y (sc .centre).Pw b)
  | .comp j => reindexMatrixPassage (keptIdxEquiv Y (sc (.comp j)).U) (letterTq Y (sc (.comp j)).Pw b)

/-- **The isometry of each code of the cell with the comparison codes on their sub-codes is natural for its
half-passage through a letter** and the half-passage of the word of the code through the letter (Lemma 15.17): at
the grade and the centre `cellLeftOpenedCode_passW_embR`; at a comparison sort the half-passage of the sub-code is the
compressed half-passage of the code, which keeps the range of the sub-code (`passNatural_cabCompress`). -/
theorem sortsLeftD_passW_emb (b : Bool) (t : RNatSort) :
    MatrixPassNatural (((NYD).passW (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))).pass t)
      (Y.sortsLetterTqD hper sc kc Dd b t) (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb := by
  cases t with
  | grade => exact cellLeftOpenedCode_passW_embR Y (sc .grade).K (sc .grade).Pw hper (sc .grade).Hd b
  | centre => exact cellLeftOpenedCode_passW_embR Y (sc .centre).K (sc .centre).Pw hper (sc .centre).Hd b
  | comp j =>
    have h := cellLeftOpenedCode_passW_embR Y (sc (.comp j)).K (sc (.comp j)).Pw hper (sc (.comp j)).Hd b
    have k := toOpened_passW_keep ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j)
      (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))
    have r := passNatural_cabCompress _ _ _ (Y.diagDg hper sc kc Dd j).v (Y.diagDg hper sc kc Dd j).v_iso k h
    have e := subCode_passW ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep Y.xfer
      (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))
    show MatrixPassNatural ((cellCodes Y (Y.sortsLeftD hper sc kc Dd) (.comp j)).passW
      (cond b (Charged.KeptGrade.last period) (Charged.KeptGrade.one period))) _ _
    erw [e]
    exact r

/-- **The passage of the carrier of the base word of a word `V` of the cell back through the opened coordinates of a
code of the cell with the comparison codes on their sub-codes**: the half-passages of the word of the code through
the letters of the realization of `V`, successively, on the coordinates of the base word of `V`. -/
def sortsOwnPassD (V : Detectors.Alpha.AWords (cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw)) (t : RNatSort) :
    Matrix (Fine.wordTy (YB) ((CBaseY) V) × openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
      (openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word × Fine.wordTy (YB) ((CBaseY) V)) ℂ :=
  reindexCarrierPassage (Equiv.cast (congrArg (Fine.wordTy (YB)) (wireBase_eq Y ((AlphY).rword V)).symm)).symm
    (ownWireCable Y (NYD) (I := fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
      (Y.sortsLetterTqD hper sc kc Dd) ((AlphY).rword V) t)

/-- **The codes of the cell with the comparison codes on their sub-codes are natural for their passages through the
record word of a vacuum lift** (Lemmas 15.17 and 13.19): each code is natural for its passage through the record word
of the lift and the successive half-passages of its word through the letters of the realization of the lift
(`sortsOwnPassD`). -/
theorem sortsLeftD_codes_natural {Cd : (NYD).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    {pts : ∀ c, SortPoints R'.toSlotFrame ((NYD).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NYD).charged) (NYD).letterSort
      (pointReaders R'.toSlotFrame pts rdr))
    (E : X.ExtendedReaders) (x : Bool) (t : RNatSort) :
    MatrixPassNatural ((cellLiftRecordCar Y (NYD) R' X E x).pass (Sum.inr t))
      (Y.sortsOwnPassD hper sc kc Dd L (cellLiftLetter Y x) t)
      (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb :=
  ownWire_natural_of_passW Y (NYD) R' X E (I := fun t => openedIdx S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).word)
    (fun t => (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).emb) (Y.sortsLetterTqD hper sc kc Dd)
    (fun b t => Y.sortsLeftD_passW_emb hper sc kc Dd L b t) ((AlphY).rword (cellLiftLetter Y x)) t

end RNatCell

end SymPlGH.Evaluation.Odd.Record
