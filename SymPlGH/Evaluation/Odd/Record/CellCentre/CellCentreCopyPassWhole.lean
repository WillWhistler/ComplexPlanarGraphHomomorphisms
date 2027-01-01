module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPassBend
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyPassBridge
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyFix
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the whole host of the cell through the wire letters pass the copies of the centre

Lemma 15.17 (`U_H = √d_B U_Z`, the copies of the centre lie on its projection), Lemma 15.17.

The whole host of the cell and the code of the centre live on the same word with the same passages through the wire
letters, and the projection of the centre lies below the identity projection of the whole host. On a copy of the
centre, which lies on the projection of the centre (`centreCopy_e_of`), the realized passages of the two codes through
a wire letter agree (`cellHostWirePass_otensor_of_proj`), and the passage of the centre code passes the copy at the
cell's own codes (`cellHostWirePass_centreCopy_cell`). Hence the passages of the whole host through the wire letters of
the bent datum pass the copies of the centre (`cellWirePass₀_whole_centreCopy`).
-/

@[expose] public section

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

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.NC

variable
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes Y Lc))
  {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (zs : (NC).τ) (hZ : (NC).G.code zs = (zWordCode Y).codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NC).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.RLaws Notation.lawsb_3

include hK hO in
/-- **The passages of the whole host of the cell through the wire letters of the bent datum pass the copies of the
centre** (Lemma 15.17), at the cell's own codes, the code of the centre given at its left
letters. -/
theorem cellWirePass₀_whole_centreCopy (hper : 2 < period) (Hd : CellLetterData Y (zWordCode Y) (centreLetterPasses Y))
    (hLc : Lc zs = cellLeftOpenedCode Y (zWordCode Y) (centreLetterPasses Y) hper Hd)
    (hF : CentreCopyField Y (NC) R' (zWordCode Y) zs hZ X) (root : X.L.K)
    (hc : ∀ i, (X.adjoinWireDatum E false).OBimod (RLaws) (centreCopy E hK hO hF root i)) :
    ∀ c, CellWireLetters (NC) R' X E c → ∀ i, RecordDatum.ocomp (lawsb)
      (cellWirePass₀ Y (NC) R' X E hK hO (wholeHostCode Y) (hostLetterPassesWhole Y) UL c)
        (RecordDatum.otensor (lawsb) (centreCopy E hK hO hF root i) (RecordDatum.oid (lawsb) [c])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [c]) (centreCopy E hK hO hF root i) := by
  have key : ∀ (b : Bool) i, RecordDatum.ocomp (lawsb) (cellWirePass₀ Y (NC) R' X E hK hO (wholeHostCode Y)
      (hostLetterPassesWhole Y) UL (X.cellWireLetter R' E b)) (RecordDatum.otensor (lawsb)
        (centreCopy E hK hO hF root i) (RecordDatum.oid (lawsb) [X.cellWireLetter R' E b])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [X.cellWireLetter R' E b])
        (centreCopy E hK hO hF root i) := fun b i => by
    have hce := centreCopy_e_of Y (NC) R' (zWordCode Y) zs hZ X E hK hO hF root i (CellWordCode.he (zWordCode Y))
      (CellWordCode.e_idem (zWordCode Y))
    have h2 := cellHostWirePass_otensor_of_proj Y (NC) R' X E hK hO (wholeHostCode Y) (zWordCode Y)
      (hostLetterPassesWhole Y) (centreLetterPasses Y) (fun _ => rfl) (Category.comp_id _) b (hc i) hce
    have h1 := cellHostWirePass_centreCopy_cell Y Lc L R' (zWordCode Y) zs hZ X E hK hO (centreLetterPasses Y) b hper
      Hd hLc hF root i
    exact (congrArg (fun p => RecordDatum.ocomp (lawsb) p (RecordDatum.otensor (lawsb)
        (centreCopy E hK hO hF root i) (RecordDatum.oid (lawsb) [X.cellWireLetter R' E b])) =
      RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [X.cellWireLetter R' E b])
        (centreCopy E hK hO hF root i))
      (cellWirePass₀_cellWireLetter Y (NC) R' X E hK hO (wholeHostCode Y) (hostLetterPassesWhole Y) UL b)).mpr
      (X.bend_passState E false _ _ (h2.trans h1))
  intro c hc' i
  rcases hc' with rfl | rfl
  · exact key false i
  · exact key true i

end RNatCell

end SymPlGH.Evaluation.Odd.Record
