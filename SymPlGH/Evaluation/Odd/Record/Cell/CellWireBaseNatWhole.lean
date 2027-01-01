module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBaseNatSort
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The base naturality of the host cable of the whole host for the slot twists (Section 15)

Lemmas 15.16 and 15.17.

The host cable of the whole host of the cell is bridged to the lifts (`wholeHostCab_bridge`), and the lifts carry the
slot conjugates of the realizations of its product and its cut passages (B2 at the uncut host code, `conjLift_wholeMul`,
`conjLift_codePass`). With the old slot moves (`exists_oldSlotMove`) and the slot conjugates of the realized maps
(`exists_conj_treeSquare_idem`, `exists_conj_treeSquare`), the base cable at the datum with the wire is natural for the
slot twists of the projection, the product and the passages through the wire letters of the whole host
(`cellWire_hbE_whole`, `cellWire_hbM_whole`, `cellWire_hbW_whole`).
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
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.LObjY Notation.AlphY Notation.FullCY Notation.RY Notation.HostY
  Notation.KW Notation.PW

variable (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.p₀_NatW

variable (hN : ∀ b, CellNatural Y N R' X E (cellPassMap Y (PW) b)) (hper : 1 < period)
  {Uc : Matrix (Fin q) (Fin q) ℂ} (h₁ : FrobCodeFamily.Carrier.Hom (N.V' 1) (N.W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom (N.V' (period - 1)) (N.W' (period - 1)) (Uc.map star))
  (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j) (hNe : CellNatural Y N R' X E (CellWordCode.eOf (KW)))

include hN hper h₁ h₂ hUL hNe in
/-- **The base cable at the datum with the wire is natural for the slot twists of the projection of the whole host**
(Section 15). -/
theorem cellWire_hbE_whole (k : (Rn).Perms) : NatW (RecordDatum.otwist (RLaws) k (cellHostE Y N R' X E hK hO (KW))) :=
  (exists_oldSlotMove Y N R' X E k).elim fun g₀ hg₀ =>
    (Y.exists_conj_treeSquare_idem (PW) (wholeHostCab_bridge Y) (CellWordCode.he (KW))
      (CellWordCode.e_idem (KW)) g₀).elim fun ψ hψ =>
      baseNat_otwist_cellHostE Y N R' X E hK hO (KW) (PW) (p₀)
        (fun b => cellWirePass₀_cellWireLetter Y N R' X E hK hO (KW) (PW) UL b)
        (obimod_cellHostE Y N R' X E hK hO (KW) hNe)
        (fun d => X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL d))
        k g₀ hg₀ ψ hψ.1 hψ.2

include hN hper h₁ h₂ hUL hNe in
/-- **The base cable at the datum with the wire is natural for the slot twists of the product of the whole host**
(Section 15), from B2 at the product of the uncut host code. -/
theorem cellWire_hbM_whole (hNm : CellNatural Y N R' X E (CellWordCode.muOf (KW))) (k : (Rn).Perms) :
    NatW (RecordDatum.otwist (RLaws) k (cellHostMul Y N R' X E hK hO (KW))) :=
  (exists_oldSlotMove Y N R' X E k).elim fun g₀ hg₀ =>
    (Y.exists_conj_treeSquare (PW) (wholeHostCab_bridge Y) (CellWordCode.hmu (KW)) g₀
      ((conjLift_wholeMul Y).2.1 g₀)).elim fun ψ hψ =>
      baseNat_otwist_cellHostMul Y N R' X E hK hO (KW) (PW) (p₀)
        (fun b => cellWirePass₀_cellWireLetter Y N R' X E hK hO (KW) (PW) UL b)
        (obimod_cellHostE Y N R' X E hK hO (KW) hNe)
        (fun d => X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL d))
        k g₀ hg₀ ψ hψ.1 hψ.2 hNm

/-- **B2 at the cut passages of the uncut host code** (Section 15). -/
theorem conjLift_wholePass (b : Bool) : ConjLiftForm (Y := Y) (Y.realizeWire (cellPassMap Y (PW) b)) :=
  conjLift_codePass (KW) cutState_hostUnit₀ hostUnit₀_gram_ne hostUnit₀_gram (PW) b

set_option maxHeartbeats 11500000 in
include hN hper h₁ h₂ hUL hNe in
/-- **The base cable at the datum with the wire is natural for the slot twists of the passages of the whole host
through the letters of the wire** (Section 15), from B2 at the cut passages of the uncut host code. -/
theorem cellWire_hbW_whole (k : (Rn).Perms) (d : Fin (Rn).letters) (hd : CellWireLetters N R' X E d) :
    NatW (RecordDatum.otwist (RLaws) k ((p₀) d)) := by
  obtain ⟨g₀, hg₀⟩ := exists_oldSlotMove Y N R' X E k
  have key : ∀ b : Bool, NatW (RecordDatum.otwist (RLaws) k ((p₀) (X.cellWireLetter R' E b))) := fun b =>
    (Y.exists_conj_treeSquare (PW) (wholeHostCab_bridge Y) (cellPassMap_actual Y (KW) (PW) b) g₀
      ((Y.conjLift_wholePass b).2.1 g₀)).elim
      fun ψ hψ =>
      baseNat_otwist_cellHostWirePass Y N R' X E hK hO (KW) (PW) (p₀)
        (fun b => cellWirePass₀_cellWireLetter Y N R' X E hK hO (KW) (PW) UL b)
        (obimod_cellHostE Y N R' X E hK hO (KW) hNe)
        (fun d => X.unbend_obimod E false (obimod_cellWirePass₀ Y N R' X E hK hO (KW) (PW) UL hN hper h₁ h₂ hUL d))
        k g₀ hg₀ b ψ hψ.1 hψ.2
  rcases hd with rfl | rfl
  · exact key false
  · exact key true

end RNatCell

end SymPlGH.Evaluation.Odd.Record
