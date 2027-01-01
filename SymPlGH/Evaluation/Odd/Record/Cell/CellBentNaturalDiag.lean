module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHostRel
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossDiag
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartConjLift
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the uncut host at the codes of the cell with the comparison codes on their sub-codes
(Lemmas 15.16 and 15.17)

Lemmas 15.16 and 15.17.

At the codes of the cell with the comparison codes on their sub-codes (`sortsLeftD`), every code keeps the realization
of its full code on the word of its realization list: the word, the passages at the letters and the cut crossing are
those of the full code, and only the range is cut further, to `emb Q embᴴ`, which the passage of the points of the
pair keeps (the old naturality of the sub-code). So the squares of the realizations of the full codes with the cut
crossing give the cut intertwinings of the sub-codes (`cutInter_diag`), and an actual map is natural for the passages
of the extra words of every frame of the new codes (`cellNatural_diag_of_squares`). In particular B2 with the bridges
of the full codes gives the checking rule at every actual map with B2 (`cellNatural_diag_conjLift`),
at the projection of a code
(`cellNatural_diag_e`), and so at the projection, the product, the unit and the passages of the uncut host and at the
charts of its blocks (`cellNatural_diagE`, `cellNatural_diagMul`, `cellNatural_diagUnit`, `cellNatural_diagPass`,
`cellNatural_cellChart_diag`).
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section SubCode

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

variable (L : LeftOpenedCode S) {k : ℕ} (Dg : SubCodeData L k)
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType} [Nonempty pair.rightSupport]
  (M : pair.ShoreMatrices C finite S.charts) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ X.palette.leftOrder} {hr : (Lp).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)

/-- **The half-passages of the opened word of a sub-code at the letters are those of the code.** -/
theorem subCode_letterPassA :
    ((L.subCode Dg).toOpenedCode M conj keep xfer).letterPassA = (L.toOpenedCode M conj keep xfer).letterPassA := by
  funext a
  unfold OpenedCode.letterPassA
  split
  · rename_i ha
    by_cases h : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = false
    · rw [LeftOpenedCode.toOpenedCode_passA_left _ _ _ _ _ a ha h,
        LeftOpenedCode.toOpenedCode_passA_left _ _ _ _ _ a ha h]
      rfl
    · have h' : (Charged.letterEquiv period (Charged.chargeOf period a)).1 = true := by simpa using h
      rw [LeftOpenedCode.toOpenedCode_passA_right _ _ _ _ _ a ha h',
        LeftOpenedCode.toOpenedCode_passA_right _ _ _ _ _ a ha h']
      rfl
  · rfl

end SubCode

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.AlphY Notation.EDagY Notation.EActY

/-- **The passage of the points of the pair back across an old carrier keeps a self-adjoint map of the carrier.** -/
theorem pairPassage_adj_keep {Xc : Type} [Fintype Xc] [DecidableEq Xc] {Cc : S.outer.Carrier Xc} {Zm : Matrix Xc Xc ℂ}
    (hZ : Zmᴴ = Zm) (h : CodeFamily.Carrier.Hom Cc Cc Zm) :
    MatrixPassNatural (pairPassage Cc)ᴴ (pairPassage Cc)ᴴ Zm := by
  have e := congrArg conjTranspose (pairPassage_natural h)
  unfold MatrixPassNatural
  simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, hZ] using e.symm

variable (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))

open scoped Notation.DtD

/-- **The cut intertwining of the codes with the comparison codes on their sub-codes** from the squares of the
realizations of the full codes: at the grade and the centre the intertwining of the realization, at the comparison
sorts its restriction to the opened range of the sub-code, which the old codes keep. -/
theorem cutInter_diag {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (sq : ∀ t, (kPairRead Y).beside ((onePairRead Y).wire (Y.sortRealized (sc t) hper).l) (Y.realizeWire g) ≫
        (kPairRead Y).place ((Y.sortRealized (sc t) hper).cutCab (WireTree.ofList ((AlphY).rword W))) =
      (kPairRead Y).place ((Y.sortRealized (sc t) hper).cutCab (WireTree.ofList ((AlphY).rword U))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire (Y.sortRealized (sc t) hper).l) (Y.realizeWire g))
    (t : RNatSort) :
    CutInter ((DtD) t).letterPassA (((DtD) t).emb * ((DtD) t).embᴴ) ((AlphY).rword U) ((AlphY).rword W)
      ((pairReadAll Y g).submatrix (Prod.map id (cellKeptEquiv Y W)) (Prod.map id (cellKeptEquiv Y U))) := by
  have full := fun t => cutInter_of_square (kPairRead Y) (Y.sortRealized (sc t) hper) ((AlphY).rword U)
    ((AlphY).rword W) (Y.realizeWire_act hg) (Y.realizeWire_oldNatural hg) (sq t) _ (Y.realizeWire_read g)
  rcases t with _ | _ | j
  · exact full .grade
  · exact full .centre
  · have hHom : CodeFamily.Carrier.Hom (oldCarrier S ((sc (.comp j)).leftCode hper).word)
        (oldCarrier S ((sc (.comp j)).leftCode hper).word)
        ((((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v) *
          (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v)ᴴ) := by
      rw [(Y.diagDg hper sc kc Dd j).emb_ee]; exact (Y.diagDg hper sc kc Dd j).oldQ
    have hadj : ((((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v) *
      (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v)ᴴ)ᴴ =
        (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v) *
          (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
    have hZ : (((sc (.comp j)).leftCode hper).emb * ((sc (.comp j)).leftCode hper).embᴴ) *
        ((((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v) *
          (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v)ᴴ) =
        (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v) *
          (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((sc (.comp j)).leftCode hper).embᴴ ((sc (.comp j)).leftCode hper).emb,
        ((sc (.comp j)).leftCode hper).embIso, Matrix.one_mul]
    have hpa : ((DtD) (.comp j)).letterPassA = (Y.sortOpened (sc (.comp j)) hper).letterPassA :=
      subCode_letterPassA ((sc (.comp j)).leftCode hper) (Y.diagDg hper sc kc Dd j) Y.M Y.conj Y.keep Y.xfer
    rw [hpa]
    exact (full (.comp j)).sub (Zm := (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v) *
      (((sc (.comp j)).leftCode hper).emb * (Y.diagDg hper sc kc Dd j).v)ᴴ) hZ (pairPassage_adj_keep hadj hHom)

variable (L : CrossLaws (DtD)) {Cd : (openedNewCodes (DtD) L).family.Coords} {k' : ℕ}
  (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes (DtD) L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes (DtD) L).charged)
    (openedNewCodes (DtD) L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

/-- **The naturality at the codes with the comparison codes on their sub-codes from the squares of the full
realizations** (Lemmas 15.16 and 15.17). -/
theorem cellNatural_diag_of_squares {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual)
    (sq : ∀ t, (kPairRead Y).beside ((onePairRead Y).wire (Y.sortRealized (sc t) hper).l) (Y.realizeWire g) ≫
        (kPairRead Y).place ((Y.sortRealized (sc t) hper).cutCab (WireTree.ofList ((AlphY).rword W))) =
      (kPairRead Y).place ((Y.sortRealized (sc t) hper).cutCab (WireTree.ofList ((AlphY).rword U))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire (Y.sortRealized (sc t) hper).l) (Y.realizeWire g)) :
    CellNatural Y (openedNewCodes (DtD) L) R' X E g :=
  cellNatural_of_cutInter Y (DtD) L R' X E hg (Y.cutInter_diag hper sc kc Dd hg sq)

variable (hbr : ∀ t, RealizedBridge Y (Y.sortRealized (sc t) hper))

include hbr

/-- **The checking rule at an actual map from B2 and the bridges of the full codes**, at the codes
with the comparison codes on
their sub-codes. -/
theorem cellNatural_diag_conjLift {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hC : ConjLiftForm (Y := Y) (Y.realizeWire g)) :
    CellNatural Y (openedNewCodes (DtD) L) R' X E g :=
  Y.cellNatural_diag_of_squares hper sc kc Dd L R' X E hg fun t =>
    kPair_cutCab_square_of_lifts Y (Y.sortRealized (sc t) hper) (listPassive S ((AlphY).rword V))
      (listPassive S ((AlphY).rword W))
      (Y.realizeWire_act hg) _ _ (listCable_hom_wire _ _) (listCable_hom_wire _ _)
      (treeCable_word _ _ (fun _ => rfl) _ rfl) (treeCable_word _ _ (fun _ => rfl) _ rfl)
      (hbr t _ _) hC.1 hC.2.2 hC.2.1

/-- **The checking rule at the projection of a code from the bridges of the full codes**, by the projection rule. -/
theorem cellNatural_diag_e {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
    {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u) :
    CellNatural Y (openedNewCodes (DtD) L) R' X E e :=
  Y.cellNatural_diag_of_squares hper sc kc Dd L R' X E K.he fun t =>
    kPair_cutCab_square_idem Y (Y.sortRealized (sc t) hper) (listPassive S ((AlphY).rword U))
      (Y.realizeWire_act K.he) (realizeWire_idem Y K.e_idem) (realize_wholeBank_of_act Y (Y.realizeWire_act K.he)) _
      (listCable_hom_wire _ _) (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr t _ _)

/-- **The checking rule at the projection of the uncut host**, at the codes with the comparison
codes on their sub-codes. -/
theorem cellNatural_diagE : CellNatural Y (openedNewCodes (DtD) L) R' X E (CellWordCode.eOf (wholeHostCode Y)) :=
  Y.cellNatural_diag_e hper sc kc Dd L R' X E hbr (wholeHostCode Y)

set_option maxHeartbeats 300000 in
/-- **The checking rule at the product of the uncut host**, at the codes with the comparison codes
on their sub-codes. -/
theorem cellNatural_diagMul :
    CellNatural Y (openedNewCodes (DtD) L) R' X E (CellWordCode.muOf (wholeHostCode Y)) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (g := CellWordCode.muOf (wholeHostCode Y))
    (wholeHostCode Y).hmu (conjLift_wholeMul Y)

/-- **The checking rule at the unit of the uncut host**, at the codes with the comparison codes on their sub-codes. -/
theorem cellNatural_diagUnit :
    CellNatural Y (openedNewCodes (DtD) L) R' X E (CellWordCode.uOf (wholeHostCode Y)) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (wholeHostCode Y).hu (conjLift_wholeUnit Y)

/-- **The checking rule at the passages of the twisted host through the letters**, at the codes with
the comparison codes on their
sub-codes. -/
theorem cellNatural_diagPass (b : Bool) :
    CellNatural Y (openedNewCodes (DtD) L) R' X E (cellPassMap Y (hostLetterPassesWhole Y) b) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (cellPassMap_actual Y (wholeHostCode Y)
    (hostLetterPassesWhole Y) b)
    (conjLift_codePass (wholeHostCode Y) cutState_hostUnit₀ hostUnit₀_gram_ne hostUnit₀_gram
      (hostLetterPassesWhole Y) b)

/-- **The checking rule at the charts of the blocks into the middle pair**, at the codes with the
comparison codes on their
sub-codes. -/
theorem cellNatural_cellChart_diag (b : Bool) :
    CellNatural Y (openedNewCodes (DtD) L) R' X E (cellChart Y b) :=
  Y.cellNatural_diag_conjLift hper sc kc Dd L R' X E hbr (cellChart_actual Y b) (conjLift_cellChart Y b)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
