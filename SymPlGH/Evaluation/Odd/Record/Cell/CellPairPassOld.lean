module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleOpened
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the pair of points past the base word of a word of the cell (Lemmas 15.17 and 13.19)

Lemma 15.17 (in its proof, the base change: the passage of the one-slot algebra past the base word),
Lemma 13.19.

The passage of the pair of points of the cell past the base word of a word `U` (`cellPairPassMat`), on the coordinates
of the letters of charge `±1` of its realization list, is the passage of the one-slot algebra through the carrier of
that word of charged letters (`cellPairPass_old`, the field `hpass` of `CellLetterData`), for every word: by induction
on the realization list, from the letters `W`, `Wᵛ` (`cellPairPassMat_letter`) and the successive passage through a
concatenation (`pairPassage_wireAppend`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- **Successive passages read along maps of the coordinates of the two words** are the successive passage read along
the product of the maps. -/
theorem successiveCarrierPassage_submatrix_words {U X X' Y Y' : Type} [Fintype U] [DecidableEq U] [Fintype X]
    [DecidableEq X] [Fintype X'] [DecidableEq X'] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    (A : Matrix (X × U) (U × X) ℂ) (B : Matrix (Y × U) (U × Y) ℂ) (f : X' → X) (g : Y' → Y) :
    successiveCarrierPassage (A.submatrix (Prod.map f id) (Prod.map id f))
        (B.submatrix (Prod.map g id) (Prod.map id g)) =
      (successiveCarrierPassage A B).submatrix (Prod.map (Prod.map f g) id) (Prod.map id (Prod.map f g)) := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u', ⟨x', y'⟩⟩
  simp only [successiveCarrierPassage_apply, Matrix.submatrix_apply, Prod.map_apply, id]

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.WI Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY
  Notation.CRY Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY


/-- The coordinates of the base word of `b :: T` split along the concatenation are those of the letter and of `T`. -/
theorem wireAppend_cons (b : Bool) (T : List Bool) (x : Fin q) (z : WI (wireKept period T)) :
    (WAY) [b] T (wireCoordEquiv Y (b :: T) (x, z)) = (wireCoordEquiv Y [b] (x, ()), wireCoordEquiv Y T z) :=
  wireCoordEquiv_append Y [b] T (x, z)

/-- **The passage of the one-slot algebra past the base word of a letter `W`, `Wᵛ`** is its passage through the
carrier of the letter of charge `±1`, on the coordinate of the letter. -/
theorem wirePairPass_letter (b : Bool) :
    (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj [b])))).submatrix
        (Prod.map (fun x : Fin q => wireCoordEquiv Y [b] (x, ())) id)
        (Prod.map id (fun x : Fin q => wireCoordEquiv Y [b] (x, ()))) =
      pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))) := by
  have e := (cellPairPassMat_eq_pairPassage Y (FreeMonoidalCategory.of (Sum.inl b))).symm.trans
    (cellPairPassMat_letter Y b)
  rw [show pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj [b]))) = _ from e]
  cases b
  · ext ⟨x, p⟩ ⟨p', x'⟩
    have hx : ∀ x : Fin q, (cellWireLetterEquiv Y false) (wireCoordEquiv Y [false] (x, ())) = x := fun x =>
      (congrArg (cellWireLetterEquiv Y false) (wireCoordEquiv_cons_false Y [] x ())).trans rfl
    change pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.one))
        ((cellWireLetterEquiv Y false) (wireCoordEquiv Y [false] (x, ())), p)
        (p', (cellWireLetterEquiv Y false) (wireCoordEquiv Y [false] (x', ()))) =
      pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.one)) (x, p) (p', x')
    exact congrArg₂ (fun r c => pairPassage (S := S) (chargedDCarrier period S.V S.W
      (Charged.dletter period false Degree.one)) (r, p) (p', c)) (hx x) (hx x')
  · ext ⟨x, p⟩ ⟨p', x'⟩
    have hx : ∀ x : Fin q, (cellWireLetterEquiv Y true) (wireCoordEquiv Y [true] (x, ())) = x := fun x =>
      (congrArg (cellWireLetterEquiv Y true) (wireCoordEquiv_cons_true Y [] x ())).trans rfl
    change pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))
        ((cellWireLetterEquiv Y true) (wireCoordEquiv Y [true] (x, ())), p)
        (p', (cellWireLetterEquiv Y true) (wireCoordEquiv Y [true] (x', ()))) =
      pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)) (x, p) (p', x')
    exact congrArg₂ (fun r c => pairPassage (S := S) (chargedDCarrier period S.V S.W
      (Charged.dletter period false Degree.negOne)) (r, p) (p', c)) (hx x) (hx x')

set_option maxHeartbeats 2000000 in
/-- **The passage of the one-slot algebra past the base word of a list of letters `W`, `Wᵛ`**, on the coordinates of
its letters of charge `±1`, is its passage through the carrier of that word of charged letters Lemma 13.19. -/
theorem wirePairPass : ∀ T : List Bool,
    (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj T)))).submatrix (Prod.map (wireCoordEquiv Y T) id)
        (Prod.map id (wireCoordEquiv Y T)) = pairPassage (oldWordCarrier S (wireKept period T))
  | [] => by
    have h0 : pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj []))) =
        coordinateCodeExchange (D := oneSlotPt S) (X := Unit) := pairPassage_unitCarrier
    rw [h0]
    show _ = pairPassage (CodeFamily.Carrier.unitC S.outer)
    rw [pairPassage_unitCarrier]
    ext ⟨⟨⟩, p⟩ ⟨p', ⟨⟩⟩
    rfl
  | b :: T => by
    have hA := pairPassage_wireAppend Y T [b]
    change (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj ([b] ++ T))))).submatrix
        (Prod.map (wireCoordEquiv Y ([b] ++ T)) id) (Prod.map id (wireCoordEquiv Y ([b] ++ T))) =
      pairPassage ((chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))).tensor
        (oldWordCarrier S (wireKept period T)))
    refine ((congrArg (fun M => M.submatrix (Prod.map (wireCoordEquiv Y ([b] ++ T)) id)
        (Prod.map id (wireCoordEquiv Y ([b] ++ T)))) hA).trans ?_).trans
      ((pairPassage_carrierTensor _ _).trans ((congrArg₂ successiveCarrierPassage (wirePairPass_letter Y b).symm
        (wirePairPass T).symm).trans (successiveCarrierPassage_submatrix_words _ _ _ _))).symm
    refine (Matrix.submatrix_submatrix _ _ _ _ _).trans ?_
    congr 1
    · funext p
      obtain ⟨⟨x, z⟩, u⟩ := p
      exact Prod.ext (wireAppend_cons Y b T x z) rfl
    · funext p
      obtain ⟨u, ⟨x, z⟩⟩ := p
      exact Prod.ext rfl (wireAppend_cons Y b T x z)

/-- **The passage of the pair of points past the base word of a word is the passage of the one-slot algebra through
the carrier of its word of charged letters** (Lemma 15.17; the field `hpass` of `CellLetterData`), for every word. -/
theorem cellPairPass_old (U : Detectors.Alpha.AWords (LObjY)) :
    (cellPairPassMat Y U).submatrix (Prod.map (cellKeptEquiv Y U) id) (Prod.map id (cellKeptEquiv Y U)) =
      pairPassage (oldWordCarrier S (keptWord Y U)) := by
  rw [cellPairPassMat_eq_pairPassage]
  exact wirePairPass Y ((AlphY).rword U)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
