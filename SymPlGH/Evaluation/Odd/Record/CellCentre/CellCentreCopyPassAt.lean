module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreWirePass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassMovesColumns
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the host of the cell through the wire letters pass the copies of the centre, at the cell's codes

Lemma 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre), Lemma 15.17.

With the new codes of the cell given at their left letters (`openedNewCodes (cellCodes Y Lc) L`), and the code of the
centre among them, the passage of the realized host through each letter of the wire passes every copy of the centre:
`P_c (c_i ⊗ 1_c) = 1_c ⊗ c_i` (`cellHostWirePass_centreCopy_cell`).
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
open scoped Notation.NC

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
set_option quotPrecheck false in
set_option hygiene false in
local notation "Cfc" => FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd Y.O R'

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

variable
  (Lc : RNatSort → LeftOpenedCode S) (L : CrossLaws (cellCodes Y Lc))
  {Cd : (NC).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

without_info_trees
variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : (NC).τ) (hZ : (NC).G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NC).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (b : Bool)

include hK hO in
/-- **The passage of the host of the cell through a letter of the wire passes the copies of the centre** (Lemma 15.17),
at the cell's own codes, the code of the centre given at its left letters. -/
theorem cellHostWirePass_centreCopy_cell (hper : 2 < period) (Hd : CellLetterData Y K Pp)
    (hLc : Lc zs = cellLeftOpenedCode Y K Pp hper Hd) (hF : CentreCopyField Y (NC) R' K zs hZ X) (root : X.L.K)
    (i : Fin (Fintype.card (Cd.X (Sum.inr zs)))) :
    RecordDatum.ocomp (RLaws) (cellHostWirePass Y (NC) R' X E hK hO K Pp b)
        (RecordDatum.otensor (RLaws) (centreCopy E hK hO hF root i)
          (RecordDatum.oid (RLaws) [X.cellWireLetter R' E b])) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) [X.cellWireLetter R' E b])
        (centreCopy E hK hO hF root i) :=
  cellHostWirePass_centreCopy Y (NC) R' K zs hZ X E hK hO Pp b
    (passMovesColumns_of_read Y (NC) R' K zs hZ X E Pp b
      (centreWirePass_apply Y (NC) R' K zs hZ X E Pp b
        (cellCodes_W'_pass_wire Y K Pp b Lc L hper Hd zs hLc (centreH_eq Y (NC) K zs hZ))))
    hF root i

end RNatCell

end SymPlGH.Evaluation.Odd.Record
