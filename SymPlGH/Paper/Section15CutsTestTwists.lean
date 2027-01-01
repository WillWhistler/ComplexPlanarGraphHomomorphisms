module

public import SymPlGH.Paper.Section15CutsTestCutStrand
public import SymPlGH.Paper.Section15CutsTestStrandCellTest
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWholeHostSquare
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRule
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentStab
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Record.VacuaCrossOfTwists
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# Section 15.12, clause (T0) at the cell: the tests pass the slot twists of the realized maps

The strand of the test of a side `b` through a word over the alphabet of the cell is the passage of the range of the
total-zero lift `P_DD` through the word, conjugated by the inclusion of the range into the square of the probe; so it
is natural for every map whose realization the word passages of the lift carry (Lemma 15.16), and the cable of the
cut passages of the square of the probe through the words of the trees of letters is bridged to the lifts.

* `Detectors.Alpha.conjPass_natural`: a conjugated passage is natural for a map passed by the passage of the range;
* `RNatCell.testStrandPass_natural`, `RNatCell.testCab_bridge`: **the strand of the test is natural for the maps
  whose realization the word passages of `P_DD` carry**, and the cell cable of the test is bridged to the lifts;
* `RNatCell.baseNat_otwist_testPart`: **the record cable of the realized test at the base is natural for the slot
  twist of a realized map** with a square of the slot-conjugated map with the cell cable of the test;
* `RNatCell.testLetterCable_nat_otwist`: the record cable of the realized test is natural for every slot twist of the
  realization of an actual map with B2 (the lifts carry the slot conjugates of its realization);
* `Paper.Section15Steps.TestStrand.nat_of_cabEq`: a test passes a bimodule map when its strand is natural for it;
* `RNatCell.testStrand_cabEq_otwist_realNat`, `RNatCell.testStrand_cableNat_otwist_realNat`: the strand of every test
  at every position is natural for these maps;
* `RNatCell.testStrand_nat_otwist_realNat`: **every test of the cuts at every position passes every slot twist of the
  realization of an actual map with B2** that is an opened bimodule map (`TestStrand.Nat`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

variable {L : Type} {f : L → C} {R : C} (p : ALetters d f R) {w : AWords f} (j : R ⟶ aread f w)

/-- **A conjugated passage is natural for a map passed by the passage of the range**: if
`(R ◁ g) r_{V'} = r_V (g ▷ R)`, then `(w ◁ g) p_{V'} = p_V (g ▷ w)` for `p = (j^* ▷ ·) r (· ◁ j)`. -/
theorem conjPass_natural {V V' : AWords f} (g : V ⟶ V')
    (h : (R ◁ g.hom) ≫ (p.word V').map = (p.word V).map ≫ (g.hom ▷ R)) :
    (w ◁ g) ≫ conjPass p j V' = conjPass p j V ≫ (g ▷ w) := by
  apply InducedCategory.hom_ext
  change (aread f w ◁ g.hom) ≫ ((d.adjoint j ▷ aread f V') ≫ (p.word V').map ≫ (aread f V' ◁ j)) =
    ((d.adjoint j ▷ aread f V) ≫ (p.word V).map ≫ (aread f V ◁ j)) ≫ (g.hom ▷ aread f w)
  rw [← Category.assoc, whisker_exchange, Category.assoc, ← Category.assoc (R ◁ g.hom), h]
  simp only [Category.assoc]
  rw [← whisker_exchange]

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace TestStrand

variable {T : LiftTests R laws} {Q : TestStrand T} (i : T.ι)

/-- **A test passes a bimodule map when its strand is natural for it**: `π_v (1 ⊗ g) = (g ⊗ 1) π_u` gives
`π_v (P ⊗ g) = (g ⊗ P) π_u`, the test being inserted on both sides by the ranges of the strand. -/
theorem nat_of_cabEq {u v : List (Fin R.letters)} {g : R.OMap u v} (hg : R.OBimod laws g)
    (h : ocomp laws (Q.pass i v) (otensor laws (oid laws (T.word i)) g) =
      ocomp laws (otensor laws g (oid laws (T.word i))) (Q.pass i u)) : Q.Nat i g := by
  unfold TestStrand.Nat
  have hP := T.obimod i
  have e1 : otensor laws (T.proj i) g =
      ocomp laws (otensor laws (oid laws (T.word i)) g) (otensor laws (T.proj i) (oid laws u)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hg, ocomp_oid_left laws _ hP.1, ocomp_oid_right]
  have e2 : otensor laws g (T.proj i) =
      ocomp laws (otensor laws (oid laws v) (T.proj i)) (otensor laws g (oid laws (T.word i))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg hP, ocomp_oid_left laws _ hg.1, ocomp_oid_right]
  have e3 : ocomp laws (otensor laws (oid laws v) (T.proj i)) (otensor laws g (oid laws (T.word i))) =
      ocomp laws (otensor laws g (oid laws (T.word i))) (otensor laws (oid laws u) (T.proj i)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hg hP, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _)
      (obimod_oid laws _), ocomp_oid_left laws _ hg.1, ocomp_oid_right, ocomp_oid_right,
      ocomp_oid_left laws _ hP.1]
  rw [e1, ocomp_assoc, h, ← ocomp_assoc, Q.in_proj i, e2, e3, ← ocomp_assoc, Q.out_proj i]

end TestStrand

end SymPlGH.Paper.Section15Steps

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RNatCell

open SymPlGH.Even.Record

without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.TPk

without_info_trees
open scoped Notation.FullCY

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-! ### The strand of the test is natural for the maps passed by `P_DD` -/

/-- **The strand of the test of a side is natural for every map whose realization the word passages of the
total-zero lift `P_DD` of the side carry** (Lemma 15.16, the transfer of naturality along the realization). -/
theorem testStrandPass_natural (b : Bool) {V V' : Detectors.Alpha.AWords (LObjY)} (f : V ⟶ V')
    (hf : WordNatural (Y.codeLifts (.inr b)).wordPassage ((AlphY).realize f.hom)) :
    (Y.twoLetterWord b ◁ f) ≫ Y.testStrandPass b V' = Y.testStrandPass b V ≫ (f ▷ Y.twoLetterWord b) :=
  Detectors.Alpha.conjPass_natural (Y.testStrandLetters b) (Y.testIncl b) f
    ((AlphY).relates_of_realize _ f.hom hf)

/-- **The cell cable of the test of a side is bridged to the lifts** (Lemmas 15.16 and 15.17): it forms a square with
every map of the words of two trees of letters whose realization the word passages of the lifts carry. -/
theorem testCab_bridge (b : Bool) (x x' : WireTree) (ψ : (RY).evalTree x ⟶ (RY).evalTree x')
    (h : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom)) :
    (Y.twoLetterWord b ◁ ψ.hom) ≫ Y.testCab b x' = Y.testCab b x ≫ (ψ.hom ▷ Y.twoLetterWord b) := by
  have e := Y.testStrandPass_natural b ψ.hom (h (.inr b))
  rw [Y.testStrandPass_tree b x, Y.testStrandPass_tree b x'] at e
  exact e

/-- **The slot conjugate of the realization of an actual map with B2 forms a square with the cell cable of the
test** (Section 15). -/
theorem exists_conj_testSquare (b : Bool) {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hC : ConjLiftForm (Y := Y) (Y.realizeWire g))
    (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    ∃ ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword W),
      (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y W).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) ∧
      (Y.twoLetterWord b ◁ ψ) ≫ Y.testCab b (WireTree.ofList ((AlphY).rword W)) =
        Y.testCab b (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ Y.twoLetterWord b) :=
  Y.exists_conj_cabSquare (Y.testCab b) (Y.testCab_bridge b) hg g₀ (hC.2.1 g₀)

/-! ### The record cable of the realized test at the base -/

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The record cable of the realized test of a side at the base is natural for the slot twist of a realized map**
(clause (T0), Lemma 15.17): for passages of the realized test through the letters that are the realized cut passages
through the letters of the wire, an actual map `g : V → W` realized in coordinates compatible with those of the record
words of the words of the realization lists, and a map `ψ` of these words whose transport is the slot conjugate of the
transport of `g` and which forms a square with the cell cables of the test. -/
theorem baseNat_otwist_testPart (b : Bool)
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E (Y.twoLetterWord b) ++ [c])
      ([c] ++ cellWord Y N R' X E (Y.twoLetterWord b)))
    (hpass : ∀ c, pass (cw c) = Y.testWirePass N R' X E hK hO b c)
    (he₀ : (Rn).OBimod (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    (k : (Rn).Perms) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort))
    (hg₀ : slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    {x y : List (Fin (Rn).letters)} (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W))
    (hx : cellWord Y N R' X E (wireListWord Y ((AlphY).rword V)) = x)
    (hy : cellWord Y N R' X E (wireListWord Y ((AlphY).rword W)) = y)
    (cx : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hx.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword V))) = ex.trans (rwordCast Y V))
    (cy : (Equiv.cast (congrArg (WordIdx (Rn).letterDim) hy.symm)).trans
      (cellWordEquiv Y N R' X E (wireListWord Y ((AlphY).rword W))) = ey.trans (rwordCast Y W))
    (hφ : (Rn).OBimod (RLaws) (realNatAt Y N R' X E hK hO g hg ex ey))
    (ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword W))
    (hψ : (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y W).symm (kronConj (Y.O.res.α g₀) ((CTY) g)))
    (hS : (Y.twoLetterWord b ◁ ψ) ≫ Y.testCab b (WireTree.ofList ((AlphY).rword W)) =
      Y.testCab b (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ Y.twoLetterWord b)) :
    RecordDatum.CabNat (h := (⟨cellWord Y N R' X E (Y.twoLetterWord b)⟩ : RecordDatum.WordCat (RLaws)))
      (RecordDatum.wordRd (RLaws) (Y.twoLetterPartReal N R' X E hK hO b))
      (fun c => RecordDatum.wordRd (RLaws) (pass c))
      (RecordDatum.wordRd (RLaws) (RecordDatum.otwist (RLaws) k (realNatAt Y N R' X E hK hO g hg ex ey))) :=
  baseNat_otwist_realNatAt_of_cab Y N R' X E hK hO (Y.twoLetterPartReal N R' X E hK hO b) pass
    (fun l => Y.testCab b (WireTree.ofList l))
    (cutCab_actual Y (Y.twoLetterPartHom b) (Y.twoLetterPartHom_actual b) (Y.testPassMap b) (Y.testPassMap_actual b))
    (Y.letterCable_testCab N R' X E hK hO b pass hpass) he₀ hp k g₀ hg₀ hg ex ey hx hy cx cy hφ ψ hψ hS

/-- **The record cable of the realized test of a side at the base is natural for every slot twist of the
realization of an actual map with B2** (clause (T0), Lemmas 15.16 and 15.17), as an equation of opened maps, when the
realization is an opened bimodule map. -/
theorem testLetterCable_nat_otwist (b : Bool)
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E (Y.twoLetterWord b) ++ [c])
      ([c] ++ cellWord Y N R' X E (Y.twoLetterWord b)))
    (hpass : ∀ c, pass (cw c) = Y.testWirePass N R' X E hK hO b c)
    (he₀ : (Rn).OBimod (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hC : ConjLiftForm (Y := Y) (Y.realizeWire g)) (hφ : (Rn).OBimod (RLaws) (realNat Y N R' X E hK hO g hg))
    (k : (Rn).Perms) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) pass
        (cellWord Y N R' X E W))
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (Y.twoLetterWord b)))
        (RecordDatum.otwist (RLaws) k (realNat Y N R' X E hK hO g hg))) =
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k
        (realNat Y N R' X E hK hO g hg)) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (Y.twoLetterWord b))))
      (RecordDatum.letterCable (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) pass (cellWord Y N R' X E V)) := by
  obtain ⟨g₀, hg₀⟩ := exists_oldSlotMove Y N R' X E k
  obtain ⟨ψ, hψ, hS⟩ := Y.exists_conj_testSquare b hg hC g₀
  have hn := Y.baseNat_otwist_testPart N R' X E hK hO b pass hpass he₀ hp k g₀ hg₀ hg
    (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E W) (cellWord_wireListWord_rword Y N R' X E V)
    (cellWord_wireListWord_rword Y N R' X E W) (cellWordEquiv_wireListWord_rword Y N R' X E V)
    (cellWordEquiv_wireListWord_rword Y N R' X E W) hφ ψ hψ hS
  exact (RecordDatum.cabNat_iff_omap he₀ hp (RecordDatum.obimod_otwist (RLaws) k hφ)).1 hn

end Frame

/-! ### The tests of the cuts pass the slot twists of the realized maps -/

section Bridges

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame ((openedNewCodes Dt L).letterSort c)}
  {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "TP" => Y.testLetterPass₀ (openedNewCodes Dt L) R' X E hK hO UL

variable (UL : Matrix (Fin q) (Fin q) X.L.K) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' 1) ((openedNewCodes Dt L).W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' (period - 1)) ((openedNewCodes Dt L).W' (period - 1))
    (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hbr : ∀ t, RealizedBridge Y (Xr t))

/-- The passage of the realized test through a record letter of the wire is the realized cut passage. -/
theorem testLetterPass₀_cw (b c : Bool) :
    (TP) b (cw c) = Y.testWirePass (openedNewCodes Dt L) R' X E hK hO b c := by
  cases c
  · exact X.bendWirePass_wire R' E UL
  · exact X.bendWirePass_wireDual R' E UL

include hper h₁ h₂ hUL hbr in
/-- **The record cable of the passages of the realized test through the letters of the bent datum is natural for
every slot twist of the realization of an actual map with B2** (clause (T0)), at the bent datum. -/
theorem testLetterCable_nat_otwist_bend (b : Bool) {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (hC : ConjLiftForm (Y := Y) (Y.realizeWire g))
    (hφ : (Rn).OBimod (RLaws) (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.ocomp (lawsb) (RecordDatum.letterCable (lawsb)
        (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO b) ((TP) b)
        (cellWord Y (openedNewCodes Dt L) R' X E W))
      (RecordDatum.otensor (lawsb)
        (RecordDatum.oid (lawsb) (cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b)))
        (RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg))) =
    RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.otwist (lawsb) k
        (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg))
        (RecordDatum.oid (lawsb) (cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b))))
      (RecordDatum.letterCable (lawsb) (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO b) ((TP) b)
        (cellWord Y (openedNewCodes Dt L) R' X E V)) := by
  have e := Y.testLetterCable_nat_otwist (openedNewCodes Dt L) R' X E hK hO b ((TP) b)
    (Y.testLetterPass₀_cw Dt L R' X E hK hO UL b) (Y.obimod_twoLetterPartReal Dt L R' X E Xr hK hO hbr b)
    (fun d => X.unbend_obimod E false (Y.obimod_testLetterPass₀ Dt L R' X E Xr hK hO UL hper h₁ h₂ hUL hbr b d))
    hg hC hφ k
  rw [X.bend_otwist E false k, letterCable_bendDatum_eq, letterCable_bendDatum_eq]
  exact e

include hper h₁ h₂ hU hUL hbr in
/-- **The strand of every test of the cuts at every position is natural for every slot twist of the realization of an
actual map with B2** (clause (T0), Lemmas 15.16 and 15.17): `π_W (1 ⊗ otwist k (realNat g)) =
(otwist k (realNat g) ⊗ 1) π_V`, when the realization is an opened bimodule map. -/
theorem testStrand_cabEq_otwist_realNat (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool)
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hC : ConjLiftForm (Y := Y) (Y.realizeWire g))
    (hφ : (Rn).OBimod (RLaws) (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.ocomp (lawsb)
        ((Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).pass i
          (cellWord Y (openedNewCodes Dt L) R' X E W))
        (RecordDatum.otensor (lawsb)
          (RecordDatum.oid (lawsb) (cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord i.2)))
          (RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg))) =
      RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb)
          (RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg))
          (RecordDatum.oid (lawsb) (cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord i.2))))
        ((Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).pass i
          (cellWord Y (openedNewCodes Dt L) R' X E V)) := by
  have hPR : (Rb).LeftLinear (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) :=
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartReal Dt L R' X E Xr hK hO hbr i.2)).1
  have hk : RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg) =
      RecordDatum.otwist (lawsb) (O.shift i.1) (RecordDatum.otwist (lawsb) ((O.shift i.1)⁻¹ * k)
        (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) := by
    rw [← RecordDatum.otwist_mul, mul_inv_cancel_left]
  have base := Y.testLetterCable_nat_otwist_bend Dt L R' X E Xr hK hO UL hper h₁ h₂ hUL hbr i.2 hg hC hφ
    ((O.shift i.1)⁻¹ * k)
  have key := congrArg (RecordDatum.otwist (lawsb) (O.shift i.1)) base
  rw [RecordDatum.otwist_ocomp (lawsb) _ (RecordDatum.leftLinear_letterCable (lawsb) hPR _ _),
    RecordDatum.otwist_ocomp (lawsb) _ (RecordDatum.leftLinear_otensor (lawsb) _ _),
    RecordDatum.otwist_otensor, RecordDatum.otwist_otensor, RecordDatum.otwist_oid,
    RecordDatum.otwist_letterCable, RecordDatum.otwist_letterCable, ← hk] at key
  exact key

include hper h₁ h₂ hU hUL hbr in
/-- **Every test of the cuts at every position passes every slot twist of the realization of an actual map with B2**
(clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17): for an actual map `g : V → W` over the alphabet of the cell
whose realization and its slot conjugates the lifts carry, and whose realization is an opened bimodule map, the strand
of the test at the position `v` of the slot orbit passes `otwist k (realNat g)`, for every slot permutation `k`. -/
theorem testStrand_nat_otwist_realNat (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool)
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hC : ConjLiftForm (Y := Y) (Y.realizeWire g))
    (hφ : (Rn).OBimod (RLaws) (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) (k : (Rn).Perms) :
    (Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).Nat i
      (RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) :=
  Paper.Section15Steps.TestStrand.nat_of_cabEq (Q := (Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O)) i
    (RecordDatum.obimod_otwist (lawsb) k (obimod_bendDatum (openedNewCodes Dt L) R' X E hφ))
    (Y.testStrand_cabEq_otwist_realNat Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O i hg hC hφ k)

include hper h₁ h₂ hU hUL hbr in
/-- **The strand of every test of the cuts is natural for every slot twist of the realization of an actual
endomorphism with B2** (clause (T0); `CableNat` form). -/
theorem testStrand_cableNat_otwist_realNat (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool)
    {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V} (hg : g.hom ∈ (EActY).actual)
    (hC : ConjLiftForm (Y := Y) (Y.realizeWire g))
    (hφ : (Rn).OBimod (RLaws) (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.CableNat (lawsb)
      ((Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).pass i
        (cellWord Y (openedNewCodes Dt L) R' X E V))
      (RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) :=
  Y.testStrand_cabEq_otwist_realNat Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O i hg hC hφ k

end Bridges

end RNatCell

end SymPlGH.Evaluation.Odd.Record
