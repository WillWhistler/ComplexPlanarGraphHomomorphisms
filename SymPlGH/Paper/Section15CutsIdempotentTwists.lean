module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostSquare

/-!
# Section 15.12, step 15.p.9.cuts at the cell: the base cable is natural for the slot twists of realized idempotents

At the cell of a support pair, every slot permutation `k` of the record moves the old slots by a slot permutation
`g₀` of the opening (`exists_oldSlotMove`). For an actual idempotent `g` of a word `V` over the alphabet of the cell
and a host whose cable through the words of trees of letters is bridged to the lifts (forms a square with every map
whose realization the word passages of the lifts carry), the slot conjugate of `g` by `g₀` is the opened transport of
an idempotent map `ψ` of the word of the realization list of `V`, supported over the whole bank, so natural for the
lifts (the projection rule), and `ψ` forms a square with the host cable:

* `RNatCell.exists_otwist_square_idem`: the slot permutation `g₀` of the opening for `k`, the map `ψ` with transport
  the slot conjugate of the transport of `g`, and the square of `ψ` with the host cable;
* `RNatCell.baseNat_otwist_realNat_idem`: **the base cable of the realized host is natural for every slot twist of
  the realization of an actual idempotent** that is an opened bimodule map;
* `RNatCell.exists_otwist_square_idem_whole`, `RNatCell.baseNat_otwist_realNat_idem_whole`: the same at the whole
  host, whose cable is bridged to the lifts.

The slot permutation `k = 1` is included.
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

/-- **The slot twist data of an actual idempotent** (step 15.p.9.cuts): for every slot permutation `k` of the record,
a slot permutation `g₀` of the opening moving the old slots as `k` does, and a map `ψ` of the word of the realization
list of `V` whose transport is the slot conjugate by `g₀` of the transport of `g` and which forms a square with the
host cable, for a host cable bridged to the lifts. -/
theorem exists_otwist_square_idem
    (hbr : ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        (U ◁ ψ.hom) ≫ treeHostCab Y Pp x' = treeHostCab Y Pp x ≫ (ψ.hom ▷ U))
    {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V} (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g)
    (k : (Rn).Perms) :
    ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ∃ ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword V),
        (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y V).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) ∧
        (U ◁ ψ) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword V)) =
          treeHostCab Y Pp (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ U) :=
  (exists_oldSlotMove Y N R' X E k).elim fun g₀ hg₀ =>
    ⟨g₀, hg₀, Y.exists_conj_treeSquare_idem Pp hbr hg hidem g₀⟩

variable {Pp} in
variable (K : CellWordCode Y U e mu u) in
include K in
/-- **The base cable of the realized host is natural for every slot twist of the realization of an actual
idempotent** (step 15.p.9.cuts), for a host cable bridged to the lifts, when the realization
is an opened bimodule map. -/
theorem baseNat_otwist_realNat_idem
    (hbr : ∀ (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x'),
      (∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) →
        (U ◁ ψ.hom) ≫ treeHostCab Y Pp x' = treeHostCab Y Pp x ≫ (ψ.hom ▷ U))
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO K)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V} (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g)
    (hφ : (Rn).OBimod (RLaws) (realNat Y N R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E U⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO K)) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (realNat Y N R' X E hK hO g hg))) := by
  obtain ⟨g₀, hg₀, ψ, hψ, hS⟩ := exists_otwist_square_idem Y N R' X E Pp hbr hg hidem k
  exact baseNat_otwist_realNatAt Y N R' X E hK hO K Pp pass hpass he₀ hp k g₀ hg₀ hg
    (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E V) (cellWord_wireListWord_rword Y N R' X E V)
    (cellWord_wireListWord_rword Y N R' X E V) (cellWordEquiv_wireListWord_rword Y N R' X E V)
    (cellWordEquiv_wireListWord_rword Y N R' X E V) hφ ψ hψ hS

end Host

/-! ### At the whole host -/

/-- **The slot twist data of an actual idempotent at the whole host** (step 15.p.9.cuts): the host cable of the
whole host is bridged to the lifts. -/
theorem exists_otwist_square_idem_whole {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V}
    (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g) (k : (Rn).Perms) :
    ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ∃ ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword V),
        (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y V).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) ∧
        ((HostY).obj ◁ ψ) ≫ treeHostCab Y (PW) (WireTree.ofList ((AlphY).rword V)) =
          treeHostCab Y (PW) (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ (HostY).obj) :=
  exists_otwist_square_idem Y N R' X E (PW) (wholeHostCab_bridge Y) hg hidem k

/-- **The base cable of the realized whole host is natural for every slot twist of the realization of an actual
idempotent** (step 15.p.9.cuts), when the realization is an opened bimodule map. -/
theorem baseNat_otwist_realNat_idem_whole
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E (HostY).obj ++ [c]) ([c] ++ cellHostWord Y N R' X E (HostY).obj))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO (KW) (PW) b)
    (he₀ : (Rn).OBimod (RLaws) (cellHostE Y N R' X E hK hO (KW))) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V} (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g)
    (hφ : (Rn).OBimod (RLaws) (realNat Y N R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.CabNat (h := (⟨cellHostWord Y N R' X E (HostY).obj⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (cellHostE Y N R' X E hK hO (KW))) (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (realNat Y N R' X E hK hO g hg))) :=
  baseNat_otwist_realNat_idem Y N R' X E hK hO (KW) (wholeHostCab_bridge Y) pass hpass he₀ hp hg hidem hφ k

end RNatCell

end SymPlGH.Evaluation.Odd.Record
