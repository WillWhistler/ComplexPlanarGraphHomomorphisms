module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLetterPassW
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellCodes
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passage of the code of the centre through the record letter of the wire (Lemma 15.17)

Lemma 15.17 (the half-passages of the bundles through `V` and `Vᵛ`), Section 15 (the physical
legs are words on `W_1` and `W_{N−1}`), Lemma 13.19.

* `wireCarrierOf_pass_apply`: the carrier of the record word of a letter of the wire passes a code as the carrier of
  the letter of the cell;
* `centreWirePass_apply`: so the passage of the code of the centre through the record letter is the passage of the new
  code through the left carrier of the grade of the letter, read on the coordinates of the range;
* `chargedSel_cellCodes_wire`: for the codes of the cell given at the left letters this is the compressed half-passage
  of the code through the letter.
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.BWY

without_info_trees
open scoped Notation.WTY

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.lU

without_info_trees
open scoped Notation.lb

without_info_trees
open scoped Notation.Wb_3

without_info_trees
open scoped Notation.WU

without_info_trees
open scoped Notation.W0_4

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (b : Bool)

/-- The coordinates of a letter of the wire at the cell are those of its carrier. -/
def wireLetterCoord : ∀ b : Bool, Fine.wordTy (YB) (wireBase Y ((AlphY).rword (wireLetterWord Y b))) ≃ Fin q × Unit
  | false => Equiv.refl _
  | true => Equiv.refl _

/-- The passages of the wire carrier at `false` are the passages of the cell wire carrier,
    reindexed along the wire letter coordinates. -/
theorem wireCarrierOf_pass_false (t : Bool ⊕ N.τ) :
    (wireCarrierOf Y N R' X E false).pass t =
      reindexCarrierPassage (wireLetterCoord Y false |>.trans (Equiv.prodPUnit (Fin q)))
        ((X.cellWireCarrier R' E false).pass t) := by
  unfold wireCarrierOf
  rw [FrobCodeFamily.Carrier.ofEquiv_pass]
  show reindexCarrierPassage (wireEquiv Y N R' X E [false]).symm (successiveCarrierPassage
      ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E false)).pass t)
      ((FrobCodeFamily.Carrier.unitC N.family).pass t)) = _
  rw [FrobCodeFamily.Carrier.unitC_pass, successiveCarrierPassage_literal_right]
  ext ⟨⟨y, ⟨⟩⟩, h⟩ ⟨h', ⟨y', ⟨⟩⟩⟩
  rfl

/-- The passages of the wire carrier at `true` are the passages of the cell wire carrier, reindexed
    along the wire letter coordinates. -/
theorem wireCarrierOf_pass_true (t : Bool ⊕ N.τ) :
    (wireCarrierOf Y N R' X E true).pass t =
      reindexCarrierPassage (wireLetterCoord Y true |>.trans (Equiv.prodPUnit (Fin q)))
        ((X.cellWireCarrier R' E true).pass t) := by
  unfold wireCarrierOf
  rw [FrobCodeFamily.Carrier.ofEquiv_pass]
  show reindexCarrierPassage (wireEquiv Y N R' X E [true]).symm (successiveCarrierPassage
      ((X.adjoinWireLetterCarrier R' E false (X.cellWireLetter R' E true)).pass t)
      ((FrobCodeFamily.Carrier.unitC N.family).pass t)) = _
  rw [FrobCodeFamily.Carrier.unitC_pass, successiveCarrierPassage_literal_right]
  ext ⟨⟨y, ⟨⟩⟩, h⟩ ⟨h', ⟨y', ⟨⟩⟩⟩
  rfl

/-- **The carrier of the record word of a letter of the wire passes a code as the carrier of the letter of the cell**,
on the coordinates of the letter. -/
theorem wireCarrierOf_pass (t : Bool ⊕ N.τ) :
    (wireCarrierOf Y N R' X E b).pass t =
      reindexCarrierPassage (wireLetterCoord Y b |>.trans (Equiv.prodPUnit (Fin q)))
        ((X.cellWireCarrier R' E b).pass t) := by
  cases b
  · exact wireCarrierOf_pass_false Y N R' X E t
  · exact wireCarrierOf_pass_true Y N R' X E t

/-- **The passage of the code of the centre through the record letter of the wire is its passage through the left
carrier of the grade of the letter** (Lemma 15.17), on the coordinates of the letter and of the range. -/
theorem centreWirePass_eq_W' :
    centreWirePass Y N R' K zs hZ X E b =
      (reindexCarrierPassage (wireLetterCoord Y b |>.trans (Equiv.prodPUnit (Fin q)))
        ((N.W' (cond b (-1 : ZMod period) 1).val).pass (Sum.inr zs))).submatrix
        (Prod.map id (cast (centreH_eq Y N K zs hZ).symm)) (Prod.map (cast (centreH_eq Y N K zs hZ).symm) id) := by
  have e1 := wireCarrierOf_pass Y N R' X E b (Sum.inr zs)
  have e2 := X.cellWireCarrier_pass_eq R' E b (Sum.inr zs)
  unfold centreWirePass
  exact congrArg (fun M => Matrix.submatrix M (Prod.map id (cast (centreH_eq Y N K zs hZ).symm))
    (Prod.map (cast (centreH_eq Y N K zs hZ).symm) id))
    (e1.trans (congrArg (reindexCarrierPassage (wireLetterCoord Y b |>.trans (Equiv.prodPUnit (Fin q)))) e2))

set_option maxHeartbeats 230000 in
/-- **The passage of the code of the centre through the record letter of the wire is the compressed half-passage of
the code through the letter** (Lemma 15.17), when the new code of the centre passes the left carrier of
the grade of the letter by it. -/
theorem centreWirePass_apply
    (hW : ∀ (y'' y : Fin q) (h' h : (N.family.code (Sum.inr zs)).H),
      (N.W' (cond b (-1 : ZMod period) 1).val).pass (Sum.inr zs) (y'', h') (h, y) =
        K.code.compressPass K.rangeIso (letterTq Y Pp b) (y'', cast (centreH_eq Y N K zs hZ) h')
          (cast (centreH_eq Y N K zs hZ) h, y))
    (y'' y : WTY ((ExtCY).letter b)) (a' a : Fin K.code.P.rank) :
    centreWirePass Y N R' K zs hZ X E b ((y'', ()), a') (a, (y, ())) =
      K.code.compressPass K.rangeIso (letterT Y Pp b) (y'', a') (a, y) := by
  have hc : ∀ x : Fin K.code.P.rank,
      cast (centreH_eq Y N K zs hZ) (cast (centreH_eq Y N K zs hZ).symm x) = x :=
    fun x => (cast_cast _ _ x).trans (cast_eq _ x)
  have e := centreWirePass_eq_W' Y N R' K zs hZ X E b
  rw [e]
  cases b
  · exact (hW y'' y _ _).trans (congrArg₂ (fun u w => K.code.compressPass K.rangeIso (letterTq Y Pp false)
      (y'', u) (w, y)) (hc a') (hc a))
  · exact (hW y'' y _ _).trans (congrArg₂ (fun u w => K.code.compressPass K.rangeIso (letterTq Y Pp true)
      (y'', u) (w, y)) (hc a') (hc a))

section Cell

without_info_trees
variable (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes Y Lc))

/-- The compressed half-passage of a code of the cell given at its left letters, at any code equal to it. -/
theorem letterPass_wire_of_eq (hper : 2 < period) (Hd : CellLetterData Y K Pp) {O : LeftOpenedCode S}
    (hO : O = cellLeftOpenedCode Y K Pp hper Hd)
    (hH : (O.toOpenedCode Y.M Y.conj Y.keep Y.xfer).code.H = Fin K.code.P.rank) (y'' y : Fin q)
    (h' h : (O.toOpenedCode Y.M Y.conj Y.keep Y.xfer).code.H) :
    (O.toOpenedCode Y.M Y.conj Y.keep Y.xfer).letterPass
        (shoreDLetter period (SymPlGH.Evaluation.Odd.Record.wireLetter b)) (y'', h') (h, y) =
      K.code.compressPass K.rangeIso (letterTq Y Pp b) (y'', cast hH h') (cast hH h, y) := by
  subst hO
  rw [cellLeftOpenedCode_letterPass_wire Y K Pp hper Hd b]
  rfl

/-- **The codes of the cell given at the left letters pass the left carrier of the grade of a letter of the wire by
their compressed half-passage through the letter** (Lemma 15.17), at the sort of a code given at its left
letters. -/
theorem cellCodes_W'_pass_wire (hper : 2 < period) (Hd : CellLetterData Y K Pp) (zs : RNatSort)
    (hLc : Lc zs = cellLeftOpenedCode Y K Pp hper Hd)
    (hH : ((openedNewCodes (cellCodes Y Lc) L).family.code (Sum.inr zs)).H = Fin K.code.P.rank) (y'' y : Fin q)
    (h' h : ((openedNewCodes (cellCodes Y Lc) L).family.code (Sum.inr zs)).H) :
    ((openedNewCodes (cellCodes Y Lc) L).W' (cond b (-1 : ZMod period) 1).val).pass (Sum.inr zs) (y'', h') (h, y) =
      K.code.compressPass K.rangeIso (letterTq Y Pp b) (y'', cast hH h') (cast hH h, y) := by
  have hm := keptGrade_wire_val (period := period) b
  have e1 : ((openedNewCodes (cellCodes Y Lc) L).W' (cond b (-1 : ZMod period) 1).val).pass (Sum.inr zs) =
      (chargedSel period (openedNewCodes (cellCodes Y Lc) L).passV' (openedNewCodes (cellCodes Y Lc) L).passW'
        (Charged.chargeOf period (shoreDLetter period (SymPlGH.Evaluation.Odd.Record.wireLetter b)))).pass zs :=
    (congrArg (fun n => ((openedNewCodes (cellCodes Y Lc) L).W' n).pass (Sum.inr zs)) hm.symm).trans
      (((openedNewCodes (cellCodes Y Lc) L).W'_pass_inr _ zs).trans
        ((congrArg (fun P => FrobCodeFamily.Carrier.pass P zs)
          ((openedNewCodes (cellCodes Y Lc) L).passW'_kept _).symm).trans
          ((congrArg (fun n => ((openedNewCodes (cellCodes Y Lc) L).passW' n).pass zs) hm).trans
            (congrArg (fun P => FrobCodeFamily.Carrier.pass P zs)
              (chargedSel_wire (openedNewCodes (cellCodes Y Lc) L).passV'
                (openedNewCodes (cellCodes Y Lc) L).passW' b).symm))))
  rw [e1, openedNewCodes_passSel _ L _ (isKeptD_shoreDLetter_wire b) zs,
    ← OpenedCode.letterPass_kept _ _ (isKeptD_shoreDLetter_wire b)]
  exact letterPass_wire_of_eq Y K Pp b hper Hd hLc hH y'' y h' h

end Cell

end RNatCell

end SymPlGH.Evaluation.Odd.Record
