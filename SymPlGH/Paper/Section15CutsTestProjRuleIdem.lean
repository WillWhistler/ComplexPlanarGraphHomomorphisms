module

public import SymPlGH.Paper.Section15CutsTestTwists
public import SymPlGH.Paper.Section15CutsTestsProjRule

/-!
# Section 15.12, clause (T0) at the cell: the projection rule of the tests for the slot twists of realized idempotents

The slot conjugate of the realization of an actual idempotent over the alphabet of the cell is an idempotent map
supported over the whole bank, so the lifts carry it (the projection rule) and it forms a square with the cell cable
of the test of a side, which is bridged to the lifts (`testCab_bridge`). As for the maps with B2, the record cable of
the realized test is then natural for every slot twist of the realization:

* `RNatCell.exists_conj_testSquare_idem`: **the slot conjugate of the realization of an actual idempotent forms a
  square with the cell cable of the test**;
* `RNatCell.testLetterCable_nat_otwist_idem`, `RNatCell.testLetterCable_nat_otwist_idem_bend`: the record cable of
  the realized test is natural for every slot twist of the realization of an actual idempotent;
* `RNatCell.testStrand_cableNat_otwist_realNat_idem`: **the strand of every test of the cuts at every position is
  natural for every slot twist of the realization of an actual idempotent** that is an opened bimodule map;
* `Paper.Section15Steps.TestLetters.ProjRuleOnWire.or`: the projection rule on the words of wire letters for the union
  of two classes;
* `RNatCell.testLetters_projRuleOnWire_idemTwist`: **the projection rule of the tests of the cuts on the words of wire
  letters for the slot twists of the realized idempotents** (`IdemTwist`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace TestLetters

variable {T : LiftTests R laws} {P : TestLetters T} {X : RecordVacua laws} {F : X.FusedLetters}

/-- **The projection rule on the words of wire letters for the union of two classes.** -/
theorem ProjRuleOnWire.or {Act₁ Act₂ : ∀ {u : List (Fin R.letters)}, R.OMap u u → Prop}
    (h₁ : P.ProjRuleOnWire F Act₁) (h₂ : P.ProjRuleOnWire F Act₂) :
    P.ProjRuleOnWire F (fun {_} J => Act₁ J ∨ Act₂ J) :=
  fun i u hu J hJ hb c hc idem =>
    hJ.elim (fun h => h₁ i u hu J h hb c hc idem) (fun h => h₂ i u hu J h hb c hc idem)

end TestLetters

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
open scoped Notation.YB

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
open scoped Notation.cw

without_info_trees
open scoped Notation.RY

without_info_trees
open scoped Notation.TPk

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-- **The slot conjugate of the realization of an actual idempotent forms a square with the cell cable of the test**
(Lemma 15.16, the projection rule; Lemma 15.17): the slot conjugate is idempotent and supported over the whole bank,
so the lifts carry it, and the cell cable of the test is bridged to the lifts. -/
theorem exists_conj_testSquare_idem (b : Bool) {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V}
    (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    ∃ ψ : wireListWord Y ((AlphY).rword V) ⟶ wireListWord Y ((AlphY).rword V),
      (CTY) ψ = reix (rwordCast Y V).symm (rwordCast Y V).symm (kronConj (Y.O.res.α g₀) ((CTY) g)) ∧
      (Y.twoLetterWord b ◁ ψ) ≫ Y.testCab b (WireTree.ofList ((AlphY).rword V)) =
        Y.testCab b (WireTree.ofList ((AlphY).rword V)) ≫ (ψ ▷ Y.twoLetterWord b) :=
  Y.exists_conj_cabSquare (Y.testCab b) (Y.testCab_bridge b) hg g₀ fun _ tψ fψ y =>
    idem_natural Y (idem_of_openedTr_conj Y (cmpFM_idem Y (realizeWire_act_cell Y hg) (realizeWire_idem Y hidem))
      (Fine.slotAct_adj_mul Y.O.res g₀) tψ) fψ y

section Frame

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

/-- **The record cable of the realized test of a side at the base is natural for every slot twist of the
realization of an actual idempotent** (clause (T0), Lemmas 15.16 and 15.17), as an equation of opened maps, when the
realization is an opened bimodule map. -/
theorem testLetterCable_nat_otwist_idem (b : Bool)
    (pass : ∀ c, (Rn).OMap (cellWord Y N R' X E (Y.twoLetterWord b) ++ [c])
      ([c] ++ cellWord Y N R' X E (Y.twoLetterWord b)))
    (hpass : ∀ c, pass (cw c) = Y.testWirePass N R' X E hK hO b c)
    (he₀ : (Rn).OBimod (RLaws) (Y.twoLetterPartReal N R' X E hK hO b)) (hp : ∀ c, (Rn).OBimod (RLaws) (pass c))
    {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V} (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g)
    (hφ : (Rn).OBimod (RLaws) (realNat Y N R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.ocomp (RLaws) (RecordDatum.letterCable (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) pass
        (cellWord Y N R' X E V))
      (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (Y.twoLetterWord b)))
        (RecordDatum.otwist (RLaws) k (realNat Y N R' X E hK hO g hg))) =
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.otwist (RLaws) k
        (realNat Y N R' X E hK hO g hg)) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (Y.twoLetterWord b))))
      (RecordDatum.letterCable (RLaws) (Y.twoLetterPartReal N R' X E hK hO b) pass (cellWord Y N R' X E V)) := by
  obtain ⟨g₀, hg₀⟩ := exists_oldSlotMove Y N R' X E k
  obtain ⟨ψ, hψ, hS⟩ := Y.exists_conj_testSquare_idem b hg hidem g₀
  have hn := Y.baseNat_otwist_testPart N R' X E hK hO b pass hpass he₀ hp k g₀ hg₀ hg
    (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E V) (cellWord_wireListWord_rword Y N R' X E V)
    (cellWord_wireListWord_rword Y N R' X E V) (cellWordEquiv_wireListWord_rword Y N R' X E V)
    (cellWordEquiv_wireListWord_rword Y N R' X E V) hφ ψ hψ hS
  exact (RecordDatum.cabNat_iff_omap he₀ hp (RecordDatum.obimod_otwist (RLaws) k hφ)).1 hn

end Frame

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

include hper h₁ h₂ hUL hbr in
/-- **The record cable of the passages of the realized test through the letters of the bent datum is natural for
every slot twist of the realization of an actual idempotent** (clause (T0)), at the bent datum. -/
theorem testLetterCable_nat_otwist_idem_bend (b : Bool) {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V}
    (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g)
    (hφ : (Rn).OBimod (RLaws) (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.ocomp (lawsb) (RecordDatum.letterCable (lawsb)
        (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO b) ((TP) b)
        (cellWord Y (openedNewCodes Dt L) R' X E V))
      (RecordDatum.otensor (lawsb)
        (RecordDatum.oid (lawsb) (cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b)))
        (RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg))) =
    RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.otwist (lawsb) k
        (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg))
        (RecordDatum.oid (lawsb) (cellWord Y (openedNewCodes Dt L) R' X E (Y.twoLetterWord b))))
      (RecordDatum.letterCable (lawsb) (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO b) ((TP) b)
        (cellWord Y (openedNewCodes Dt L) R' X E V)) := by
  have e := Y.testLetterCable_nat_otwist_idem (openedNewCodes Dt L) R' X E hK hO b ((TP) b)
    (Y.testLetterPass₀_cw Dt L R' X E hK hO UL b) (Y.obimod_twoLetterPartReal Dt L R' X E Xr hK hO hbr b)
    (fun d => X.unbend_obimod E false (Y.obimod_testLetterPass₀ Dt L R' X E Xr hK hO UL hper h₁ h₂ hUL hbr b d))
    hg hidem hφ k
  rw [X.bend_otwist E false k, letterCable_bendDatum_eq]
  exact e

include hper h₁ h₂ hU hUL hbr in
/-- **The strand of every test of the cuts at every position is natural for every slot twist of the realization of an
actual idempotent** (clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17), when the realization is an opened bimodule
map (`CableNat` form). -/
theorem testStrand_cableNat_otwist_realNat_idem (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool)
    {V : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ V} (hg : g.hom ∈ (EActY).actual) (hidem : g ≫ g = g)
    (hφ : (Rn).OBimod (RLaws) (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) (k : (Rn).Perms) :
    RecordDatum.CableNat (lawsb)
      ((Y.testStrand Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).pass i
        (cellWord Y (openedNewCodes Dt L) R' X E V))
      (RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) := by
  have hPR : (Rb).LeftLinear (Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO i.2) :=
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartReal Dt L R' X E Xr hK hO hbr i.2)).1
  have hk : RecordDatum.otwist (lawsb) k (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg) =
      RecordDatum.otwist (lawsb) (O.shift i.1) (RecordDatum.otwist (lawsb) ((O.shift i.1)⁻¹ * k)
        (realNat Y (openedNewCodes Dt L) R' X E hK hO g hg)) := by
    rw [← RecordDatum.otwist_mul, mul_inv_cancel_left]
  have base := Y.testLetterCable_nat_otwist_idem_bend Dt L R' X E Xr hK hO UL hper h₁ h₂ hUL hbr i.2 hg hidem hφ
    ((O.shift i.1)⁻¹ * k)
  have key := congrArg (RecordDatum.otwist (lawsb) (O.shift i.1)) base
  rw [RecordDatum.otwist_ocomp (lawsb) _ (RecordDatum.leftLinear_letterCable (lawsb) hPR _ _),
    RecordDatum.otwist_ocomp (lawsb) _ (RecordDatum.leftLinear_otensor (lawsb) _ _),
    RecordDatum.otwist_otensor, RecordDatum.otwist_otensor, RecordDatum.otwist_oid,
    RecordDatum.otwist_letterCable, ← hk] at key
  exact key

end Bridges

/-! ### The projection rule on the words of wire letters for the slot twists of the realized idempotents -/

section Rule

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι)
  (UL : Matrix (Fin q) (Fin q) X.L.K) (hper : 1 < period) {Uc : Matrix (Fin q) (Fin q) ℂ}
  (h₁ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' 1) ((openedNewCodes Dt L).W' 1) Uc)
  (h₂ : FrobCodeFamily.Carrier.Hom ((openedNewCodes Dt L).V' (period - 1)) ((openedNewCodes Dt L).W' (period - 1))
    (Uc.map star))
  (hU : Ucᴴ * Uc = 1 ∧ Uc * Ucᴴ = 1) (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = Uc i j)
  (hbr : ∀ t, RealizedBridge Y (Xr t))

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

/-- **The projection rule of the tests of the cuts on the words of wire letters for the slot twists of the realized
idempotents** (clause (T0) of Theorem 15.20, step 15.p.9.cuts; Lemmas 15.16 and 15.17): the strand of every test at
every position through every word is natural for every slot twist of the realization of an actual idempotent over the
alphabet of the cell that is an opened bimodule map (`IdemTwist`), for every reading of the fused letters. -/
theorem testLetters_projRuleOnWire_idemTwist (O : RecordDatum.SlotOrbit (Rb)) {Xv : RecordDatum.RecordVacua (lawsb)}
    (F : Xv.FusedLetters) :
    (Y.testLetters Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).ProjRuleOnWire F
      (fun {_} J => IdemTwist Y (openedNewCodes Dt L) R' X E hK hO J) := by
  intro i u _ J hJ _ _ _ _
  obtain ⟨k, V, g, hg, hi, hφ, rfl, hJ⟩ := hJ
  obtain rfl := eq_of_heq hJ
  exact Y.testStrand_cableNat_otwist_realNat_idem Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O i hg hi hφ k

end Rule

end RNatCell

end SymPlGH.Evaluation.Odd.Record
