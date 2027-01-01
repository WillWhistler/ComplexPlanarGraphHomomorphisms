module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPairPassSub
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActual
public import SymPlGH.Assembly.CellsReadersActFaithfulCut
public import SymPlGH.Evaluation.Odd.Codes.PassReaderCompress

/-!
# The passages of the codes of a cell with the comparison codes on sub-codes are the compressed passages
(Lemma 15.17)

Lemma 15.17.

At the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), compared with the codes at the
sorts (`sortsLeft`) along the isometries `diagV` (`1` at the grade and the centre, `v` at the comparison sorts):

* `diag_passV`, `diag_passW`, `diag_keepV`, `diag_keepW`: the half-passages are the compressed ones, kept by the
  isometries;
* `diag_pairPass`: the passage of every new code through the pair of a fused letter is the compressed one;
* `diag_newCross`: the passage of a new code through the opened word of a comparison code is the compression on both
  sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
  SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  Word
open scoped Kronecker

section Keep

variable {X Z U : Type} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] [Fintype U] [DecidableEq U]

/-- Blocks commuting with `E Q Eᴴ` give restricted blocks commuting with `Q`, for an isometry `E`. -/
theorem restrict_block_comm (E : Matrix X Z ℂ) (hE : Eᴴ * E = 1) (R : Matrix (X × U) (U × X) ℂ) (Q : Matrix Z Z ℂ)
    (h : ∀ b c, passageBlock R b c * (E * Q * Eᴴ) = (E * Q * Eᴴ) * passageBlock R b c) (b c : U) :
    passageBlock (restrictProbePassage E R) b c * Q = Q * passageBlock (restrictProbePassage E R) b c := by
  rw [restrictProbePassage_block]
  have k : E * Q * Eᴴ * E = E * Q := by rw [Matrix.mul_assoc, hE, Matrix.mul_one]
  calc Eᴴ * passageBlock R b c * E * Q = Eᴴ * (passageBlock R b c * (E * Q * Eᴴ)) * E := by
        rw [← Matrix.mul_assoc Eᴴ (passageBlock R b c), Matrix.mul_assoc (Eᴴ * passageBlock R b c) (E * Q * Eᴴ) E, k,
          ← Matrix.mul_assoc]
    _ = Eᴴ * (E * Q * Eᴴ * passageBlock R b c) * E := by rw [h]
    _ = Q * (Eᴴ * passageBlock R b c * E) := by
        simp only [← Matrix.mul_assoc]
        rw [hE, Matrix.one_mul]

/-- A self-adjoint `Q` kept by the adjoint of a passage in its code slot commutes with the blocks of the passage. -/
theorem block_comm_of_adj_keep (M : Matrix (Z × U) (U × Z) ℂ) (Q : Matrix Z Z ℂ) (hQ : Qᴴ = Q)
    (h : MatrixPassNatural Mᴴ Mᴴ Q) (b c : U) : passageBlock M b c * Q = Q * passageBlock M b c := by
  rw [matrixPassNatural_iff_block] at h
  ext u v
  have e := congrFun (congrFun (h v u) c) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, passageBlock, Matrix.conjTranspose_apply] at e
  have e' := congrArg star e
  simp only [star_sum, star_mul', star_star] at e'
  have hQ' : ∀ x y, star (Q x y) = Q y x := fun x y => by
    have := congrFun (congrFun hQ y) x
    rw [Matrix.conjTranspose_apply] at this
    exact this
  simp only [hQ'] at e'
  simp only [Matrix.mul_apply, passageBlock]
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans e'.symm

/-- `M Mᴴ` is self-adjoint. -/
private theorem mul_adj_self_herm (M : Matrix Z X ℂ) : (M * Mᴴ)ᴴ = M * Mᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose]

end Keep

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))

open SymPlGH.Evaluation.Odd.Opened in
/-- An old code passes the carrier of the pair word of a fused letter over the family of the old and the new codes
as the old carrier of the pair word, whatever the new codes. -/
private theorem pairCarrier_pass_inl_old {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S)
    (L : CrossLaws Dt) (j : Fin 2) (o : Bool) :
    (frobPairCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o) =
      listCable (fun a => (chargedDCarrier period S.V S.W a).pass o) (chargedPair period j) := by
  have h₁ := ((openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_pairDeg period (decide (j = 1))) o).trans
    (chargedSel_toFrob_pass period S.V S.W _ o)
  have h₂ := ((openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_pairDegV period (decide (j = 1))) o).trans
    (chargedSel_toFrob_pass period S.V S.W _ o)
  rw [FrobCodeFamily.Carrier.tensor_pass, FrobCodeFamily.Carrier.tensor_pass, h₁, h₂]
  rfl

/-- The passage of a new code through the first letter of the pair of a fused letter is its half-passage there. -/
theorem pairFirst_pass_inr_keptSel {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
    (j : Fin 2) (t : τ) :
    (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inr t) =
      Charged.keptSel period (Dt t).passV (Dt t).passW (Charged.chargeOf period (pairLetterE period j))
        (Charged.isKeptD_pairDeg period _) :=
  ((openedNewCodes Dt L).chargedSel_pass_inr (pairLetterE period j) (Charged.isKeptD_pairDeg period _) t).trans
    (openedNewCodes_passSel Dt L _ (Charged.isKeptD_pairDeg period _) t)

/-- The diagonal sub-code inclusions are isometries. -/
theorem diagV_iso : ∀ t, (Y.diagV hper sc kc Dd t)ᴴ * Y.diagV hper sc kc Dd t = 1
  | .grade => subOne_iso
  | .centre => subOne_iso
  | .comp j => (Dd j).v_iso

/-- The passage of the diagonal sub-code through `W` is the compressed passage. -/
theorem diag_passW (t : RNatSort) (m : Charged.KeptGrade period) :
    (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).passW m =
      cabCompress (Y.diagV hper sc kc Dd t) ((cellCodes Y (Y.sortsLeft hper sc) t).passW m) := by
  rcases t with _ | _ | j
  · exact (cabCompress_one _).symm
  · exact (cabCompress_one _).symm
  · exact subCode_passW _ (Y.diagDg hper sc kc Dd j) _ _ _ _ m

/-- The passage of the diagonal sub-code through `Wᵛ` is the compressed passage. -/
theorem diag_passV (t : RNatSort) (m : Charged.KeptGrade period) :
    (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).passV m =
      cabCompress (Y.diagV hper sc kc Dd t) ((cellCodes Y (Y.sortsLeft hper sc) t).passV m) := by
  rcases t with _ | _ | j
  · exact (cabCompress_one _).symm
  · exact (cabCompress_one _).symm
  · exact subCode_passV _ (Y.diagDg hper sc kc Dd j) _ _ _ _ m

/-- The diagonal sub-code inclusion is natural for the passages through `W`. -/
theorem diag_keepW (t : RNatSort) (m : Charged.KeptGrade period) :
    MatrixPassNatural ((cellCodes Y (Y.sortsLeft hper sc) t).passW m)
      ((cellCodes Y (Y.sortsLeft hper sc) t).passW m) (Y.diagV hper sc kc Dd t * (Y.diagV hper sc kc Dd t)ᴴ) := by
  rcases t with _ | _ | j
  · exact passNatural_one_one _
  · exact passNatural_one_one _
  · exact toOpened_passW_keep _ (Y.diagDg hper sc kc Dd j) m

/-- The diagonal sub-code inclusion is natural for the passages through `Wᵛ`. -/
theorem diag_keepV (t : RNatSort) (m : Charged.KeptGrade period) :
    MatrixPassNatural ((cellCodes Y (Y.sortsLeft hper sc) t).passV m)
      ((cellCodes Y (Y.sortsLeft hper sc) t).passV m) (Y.diagV hper sc kc Dd t * (Y.diagV hper sc kc Dd t)ᴴ) := by
  rcases t with _ | _ | j
  · exact passNatural_one_one _
  · exact passNatural_one_one _
  · exact toOpened_passV_keep _ (Y.diagDg hper sc kc Dd j) m

/-- The cable of the diagonal sub-code is the compressed cable. -/
theorem diag_cable (t : RNatSort) (w : List (Fin (Charged.dLetters period))) :
    (cellCodes Y (Y.sortsLeftD hper sc kc Dd) t).cable w =
      cabCompress (Y.diagV hper sc kc Dd t) ((cellCodes Y (Y.sortsLeft hper sc) t).cable w) := by
  rcases t with _ | _ | j
  · exact (cabCompress_one _).symm
  · exact (cabCompress_one _).symm
  · exact subCode_cable _ (Y.diagDg hper sc kc Dd j) _ _ _ _ w

/-- **The passage of a new code through the pair of a fused letter is the compressed one.** -/
theorem diag_pairPass (Lb : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
    (L' : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (j : Fin 2) (t : RNatSort) :
    (frobPairCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').V'
        (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').W' j).pass (Sum.inr t) =
      cabCompress (Y.diagV hper sc kc Dd t)
        ((frobPairCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).V'
          (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).W' j).pass (Sum.inr t)) :=
  openedNewCodes_pairPass_inr_compress _ _ Lb L' j t _ (Y.diagV_iso hper sc kc Dd t)
    (Y.diag_passV hper sc kc Dd t) (Y.diag_passW hper sc kc Dd t) (Y.diag_keepV hper sc kc Dd t)
    (Y.diag_keepW hper sc kc Dd t)

/-- **The passage of a new code through the opened word of a comparison code is compressed on both sides.** -/
theorem diag_newCross (s : RNatSort) (j : Fin 2) :
    newCross (cellCodes Y (Y.sortsLeftD hper sc kc Dd) s) (cellCodes Y (Y.sortsLeftD hper sc kc Dd) (.comp j)) =
      cabCompress₂ (Dd j).v (Y.diagV hper sc kc Dd s)
        (newCross (cellCodes Y (Y.sortsLeft hper sc) s) (cellCodes Y (Y.sortsLeft hper sc) (.comp j))) := by
  have e := restrictProbePassage_cabCompress (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb (Dd j).v
    (Y.diagV hper sc kc Dd s)
    ((cellCodes Y (Y.sortsLeft hper sc) s).cable (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word)
  rw [← Y.diag_cable hper sc kc Dd s] at e
  exact e

/-- The first pair law of the diagonal sub-codes. -/
theorem diag_pairFirst (Lb : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
    (L' : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (j : Fin 2) (t : RNatSort) :
    (pairFirstCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').V'
        (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').W' j).pass (Sum.inr t) =
      cabCompress (Y.diagV hper sc kc Dd t)
        ((pairFirstCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).V'
          (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).W' j).pass (Sum.inr t)) := by
  rw [pairFirst_pass_inr_keptSel, pairFirst_pass_inr_keptSel]
  unfold Charged.keptSel
  split
  · exact Y.diag_passV hper sc kc Dd t _
  · exact Y.diag_passW hper sc kc Dd t _

/-- The diagonal sub-code inclusion keeps the first pair law. -/
theorem diag_pairFirst_keep (Lb : CrossLaws (cellCodes Y (Y.sortsLeft hper sc))) (j : Fin 2) (t : RNatSort) :
    MatrixPassNatural
      ((pairFirstCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).V'
        (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).W' j).pass (Sum.inr t))
      ((pairFirstCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).V'
        (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).W' j).pass (Sum.inr t))
      (Y.diagV hper sc kc Dd t * (Y.diagV hper sc kc Dd t)ᴴ) := by
  rw [pairFirst_pass_inr_keptSel]
  unfold Charged.keptSel
  split
  · exact Y.diag_keepV hper sc kc Dd t _
  · exact Y.diag_keepW hper sc kc Dd t _

/-- **The slices of the action of a comparison code on its sub-code are the compressed slices** (Lemma 15.17). -/
theorem diag_slice (Lb : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
    (L' : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (j : Fin 2)
    (Act : openedIdx S (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word →
      Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (x' : (cellCodes Y (Y.sortsLeftD hper sc kc Dd) (.comp j)).code.H) :
    (openedCodeOpening (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L' (.comp j)).pointTheta j Act x' =
      ∑ x, (Dd j).v x x' • (openedCodeOpening (cellCodes Y (Y.sortsLeft hper sc)) Lb (.comp j)).pointTheta j Act x := by
  have hk := (matrixPassNatural_iff_block _ _ _).1 (Y.diag_pairFirst_keep hper sc kc Dd Lb j (.comp j))
  have e := refPassedPartition_compress
    ((pairFirstCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).V'
      (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).W' j).pass (Sum.inr (.comp j)))
    (Dd j).v (Dd j).v_iso (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb Act (fun b c => hk b c) x'
  show refPassedPartition _ id _ x' = _
  rw [Y.diag_pairFirst hper sc kc Dd Lb L' j (.comp j)]
  exact e

/-- The diagonal sub-code inclusion is natural for the cables. -/
theorem diag_cableKeep (t : RNatSort) (w : List (Fin (Charged.dLetters period))) :
    MatrixPassNatural ((cellCodes Y (Y.sortsLeft hper sc) t).cable w) ((cellCodes Y (Y.sortsLeft hper sc) t).cable w)
      (Y.diagV hper sc kc Dd t * (Y.diagV hper sc kc Dd t)ᴴ) := by
  rcases t with _ | _ | j
  · exact passNatural_one_one _
  · exact passNatural_one_one _
  · exact toOpened_cable_keep _ (Y.diagDg hper sc kc Dd j) _ _ _ _ w

/-- The old mixing law of the diagonal sub-codes. -/
theorem diag_oldMix (o : Bool) (j : Fin 2) :
    oldMix S (cellCodes Y (Y.sortsLeftD hper sc kc Dd) (.comp j)).code
        (cellCodes Y (Y.sortsLeftD hper sc kc Dd) (.comp j)).word
        (cellCodes Y (Y.sortsLeftD hper sc kc Dd) (.comp j)).emb o =
      cabCompress₂ (Dd j).v (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)
        (oldMix S (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).code (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word
          (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb o) := by
  have e := (Y.diagDg hper sc kc Dd j).oldMix_eq o
  unfold cabCompress₂
  rw [conjTranspose_kronecker, conjTranspose_one]
  exact e

/-- **The scaled slices on the sub-codes are natural for the passages** (Lemma 15.17): from their
naturality at the codes of the cell at the sorts, the passages of the codes through the opened words of the comparison
codes keeping the opened ranges of the sub-codes (`natQ`, the premise of `cellCrossLaws_diag`). -/
theorem diag_scaledNatural (Lb : CrossLaws (cellCodes Y (Y.sortsLeft hper sc)))
    (L' : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (hwB : Y.JLegsWords (cellCodes Y (Y.sortsLeft hper sc)))
    (hwD : Y.JLegsWords (cellCodes Y (Y.sortsLeftD hper sc kc Dd))) (c : ℂ)
    (hnatB : Y.JScaledNaturalAt (cellCodes Y (Y.sortsLeft hper sc)) Lb hwB c)
    (natQ : ∀ s j (b b' : (cellCodes Y (Y.sortsLeft hper sc) s).code.H),
      passageBlock ((cellCodes Y (Y.sortsLeft hper sc) s).cable
          (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word) b b' *
        ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb *
          (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) *
          ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb)ᴴ) =
      ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb *
          (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) *
          ((cellCodes Y (Y.sortsLeft hper sc) (.comp j)).emb)ᴴ) *
        passageBlock ((cellCodes Y (Y.sortsLeft hper sc) s).cable
          (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).word) b b') :
    Y.JScaledNaturalAt (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L' hwD c := by
  intro j t
  have hρ : placeSlice (openedPointAction (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L'
      (fun j x => c • Y.cellLegsAct _ Y.jHostChartW hwD j x) j) = fun x' => ∑ x, (Dd j).v x x' •
        placeSlice (openedPointAction (cellCodes Y (Y.sortsLeft hper sc)) Lb
          (fun j x => c • Y.cellLegsAct _ Y.jHostChartW hwB j x) j) x := by
    funext x'
    have eD := CodeOpening.pointAction_slice (openedCodeOpening (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L' (.comp j))
      j (fun x => c • Y.cellLegsAct _ Y.jHostChartW hwD j x) x'
    have e := Y.diag_slice hper sc kc Dd Lb L' j (fun x => c • Y.cellLegsAct _ Y.jHostChartW hwB j x) x'
    exact eD.trans (e.trans (Finset.sum_congr rfl fun x _ => congrArg ((Dd j).v x x' • ·)
      (CodeOpening.pointAction_slice (openedCodeOpening (cellCodes Y (Y.sortsLeft hper sc)) Lb (.comp j))
        j (fun x => c • Y.cellLegsAct _ Y.jHostChartW hwB j x) x).symm))
  have hZr : ∀ s b c', passageBlock (newCross (cellCodes Y (Y.sortsLeft hper sc) s)
      (cellCodes Y (Y.sortsLeft hper sc) (.comp j))) b c' *
        (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) =
      (Y.diagV hper sc kc Dd (.comp j) * (Y.diagV hper sc kc Dd (.comp j))ᴴ) *
        passageBlock (newCross (cellCodes Y (Y.sortsLeft hper sc) s)
          (cellCodes Y (Y.sortsLeft hper sc) (.comp j))) b c' := fun s b c' =>
    restrict_block_comm _ (cellCodes Y (Y.sortsLeft hper sc) (.comp j)).embIso _ _ (natQ s j) b c'
  rcases t with o | s
  · have hp : (frobPairCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').V'
        (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').W' j).pass (Sum.inl o) =
        cabCompress (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)
          ((frobPairCarrier period (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).V'
            (openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).W' j).pass (Sum.inl o)) :=
      (pairCarrier_pass_inl_old (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L' j o).trans
        ((pairCarrier_pass_inl_old (cellCodes Y (Y.sortsLeft hper sc)) Lb j o).symm.trans (cabCompress_one _).symm)
    have hT : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').family.T (Sum.inl o)
        (Sum.inr (RNatSort.comp j)) = cabCompress₂ (Dd j).v (1 : Matrix (S.outer.X o) (S.outer.X o) ℂ)
          ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).family.T (Sum.inl o)
            (Sum.inr (RNatSort.comp j))) :=
      Y.diag_oldMix hper sc kc Dd o j
    rw [hp, hT]
    refine (congrArg (SymPlGH.Even.Record.PassReaderNatural _ _) hρ).mpr ?_
    refine passReaderNatural_compress _ subOne_iso _ (Dd j).v_iso _ _ _ (fun b c' => ?_) (fun b c' => ?_)
      (hnatB j (Sum.inl o))
    · exact block_comm_of_adj_keep _ _ (mul_adj_self_herm _)
        (toOpened_mixAdj_keep _ (Y.diagDg hper sc kc Dd j) _ _ _ _ o) b c'
    · exact (matrixPassNatural_iff_block _ _ _).1 (passNatural_one_one _) b c'
  · rw [Y.diag_pairPass hper sc kc Dd Lb L' j s]
    have hT : (openedNewCodes (cellCodes Y (Y.sortsLeftD hper sc kc Dd)) L').family.T (Sum.inr s)
        (Sum.inr (RNatSort.comp j)) = cabCompress₂ (Dd j).v (Y.diagV hper sc kc Dd s)
          ((openedNewCodes (cellCodes Y (Y.sortsLeft hper sc)) Lb).family.T (Sum.inr s)
            (Sum.inr (RNatSort.comp j))) :=
      Y.diag_newCross hper sc kc Dd s j
    rw [hT]
    refine (congrArg (SymPlGH.Even.Record.PassReaderNatural _ _) hρ).mpr ?_
    refine passReaderNatural_compress _ (Y.diagV_iso hper sc kc Dd s) _ (Dd j).v_iso _ _ _ (fun b c' => hZr s b c')
      (fun b c' => ?_) (hnatB j (Sum.inr s))
    exact (matrixPassNatural_iff_block _ _ _).1 ((Y.diag_cableKeep hper sc kc Dd s _).restrictProbe _) b c'

end RNatCell

end SymPlGH.Evaluation.Odd.Record
