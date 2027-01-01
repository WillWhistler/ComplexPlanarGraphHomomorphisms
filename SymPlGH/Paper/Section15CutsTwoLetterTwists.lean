module

public import SymPlGH.Paper.Section15CutsIdempotentTwists
public import SymPlGH.Paper.Section15CutsTwoLetterTestsCell

/-!
# Section 15.12, step 15.p.9.cuts at the cell: the slot twists of the lifts of the two-letter parts

The lift of the part of grade zero of the two-letter string of a side at the cell is the realization of the
total-zero pair `P_DD` on the square of the probe (`twoLetterPartHom`, `twoLetterPartReal`), an actual idempotent. So
for every slot permutation `k` of the record (the identity included):

* `RNatCell.twoLetterPart_otwist_square`, `RNatCell.twoLetterPart_otwist_square_whole`: the slot permutation `g₀` of
  the opening moving the old slots as `k` does, the slot conjugate `ψ` of `P_DD` on the word of the realization list
  of the square of the probe, with transport the slot conjugate of the transport of `P_DD`, and its square with the
  host cable (a host cable bridged to the lifts; the whole host);
* `RNatCell.baseNat_otwist_twoLetterPartReal`, `RNatCell.baseNat_otwist_twoLetterPartReal_whole`: **the base cable
  of the realized host is natural for the slot twist by `k` of the lift of the two-letter part**.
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

set_option hygiene false in
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

set_option hygiene false in
local notation "LObjY" => cellLObj Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "AlphY" => cellLastAlphabet Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "EActY" => cellEAct Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "CTY" => cellTransport Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

set_option hygiene false in
local notation "HostY" => cellLastHostN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

set_option hygiene false in
local notation "RY" => onePairRead Y

set_option hygiene false in
local notation "TPk" => typedSlotPerm Cd.X (fun s => Fintype.equivFin (Cd.X s))

set_option hygiene false in
local notation "cw" => X.cellWireLetter R' E

set_option hygiene false in
local notation "KW" => wholeHostCode Y

set_option hygiene false in
local notation "PW" => hostLetterPassesWhole Y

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

section Host

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **The slot twist data of the total-zero pair on the square of the probe** (step 15.p.9.cuts), for a host cable
bridged to the lifts. -/
theorem twoLetterPart_otwist_square
    (hbr : ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        (U ◁ ψ.hom) ≫ treeHostCab Y Pp x' = treeHostCab Y Pp x ≫ (ψ.hom ▷ U))
    (b : Bool) (k : (Rn).Perms) :
    ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ∃ ψ : wireListWord Y ((AlphY).rword (Y.twoLetterWord b)) ⟶ wireListWord Y ((AlphY).rword (Y.twoLetterWord b)),
        (CTY) ψ = reix (rwordCast Y (Y.twoLetterWord b)).symm (rwordCast Y (Y.twoLetterWord b)).symm
          (kronConj (Y.O.res.α g₀) ((CTY) (Y.twoLetterPartHom b))) ∧
        (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b))) =
          treeHostCab Y Pp (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b))) ≫ (ψ ▷ U) :=
  exists_otwist_square_idem Y N R' X E Pp hbr (Y.twoLetterPartHom_actual b) (Y.twoLetterPartHom_idem b) k

variable {Pp} in
variable (K : CellWordCode Y U e mu u) in
include K in
/-- **The base cable of the realized host is natural for every slot twist of the lift of the two-letter part of a
side** (step 15.p.9.cuts), for a host cable bridged to the lifts, when the lift is an opened
bimodule map. -/
theorem baseNat_otwist_twoLetterPartReal
    (hbr : ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        (U ◁ ψ.hom) ≫ treeHostCab Y Pp x' = treeHostCab Y Pp x ≫ (ψ.hom ▷ U))
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (b : Bool) (hφ : (Rn).OBimod (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)) (k : (Rn).Perms) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO K)) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (Y.twoLetterPartReal N R' X E hK hO b))) :=
  baseNat_otwist_realNat_idem Y N R' X E hK hO K hbr pass hpass he₀ hp (Y.twoLetterPartHom_actual b)
    (Y.twoLetterPartHom_idem b) hφ k

end Host

/-! ### At the whole host -/

/-- **The slot twist data of the total-zero pair on the square of the probe at the whole host** (step
15.p.9.cuts). -/
theorem twoLetterPart_otwist_square_whole (b : Bool) (k : (Rn).Perms) :
    ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ∃ ψ : wireListWord Y ((AlphY).rword (Y.twoLetterWord b)) ⟶ wireListWord Y ((AlphY).rword (Y.twoLetterWord b)),
        (CTY) ψ = reix (rwordCast Y (Y.twoLetterWord b)).symm (rwordCast Y (Y.twoLetterWord b)).symm
          (kronConj (Y.O.res.α g₀) ((CTY) (Y.twoLetterPartHom b))) ∧
        ((HostY).obj ◁ ψ) ≫ treeHostCab Y (PW) (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b))) =
          treeHostCab Y (PW) (WireTree.ofList ((AlphY).rword (Y.twoLetterWord b))) ≫ (ψ ▷ (HostY).obj) :=
  exists_otwist_square_idem_whole Y N R' X E (Y.twoLetterPartHom_actual b) (Y.twoLetterPartHom_idem b) k

/-- **The base cable of the realized whole host is natural for every slot twist of the lift of the two-letter part
of a side** (step 15.p.9.cuts), when the lift is an opened bimodule map. -/
theorem baseNat_otwist_twoLetterPartReal_whole
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E (HostY).obj ++ [c]) ([c] ++ cellHostWord Y N R' X E (HostY).obj))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO (KW) (PW) b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO (KW))) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (b : Bool) (hφ : (Rn).OBimod (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)) (k : (Rn).Perms) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E (HostY).obj⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO (KW))) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (Y.twoLetterPartReal N R' X E hK hO b))) :=
  baseNat_otwist_realNat_idem_whole Y N R' X E hK hO pass hpass he₀ hp (Y.twoLetterPartHom_actual b)
    (Y.twoLetterPartHom_idem b) hφ k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
