module

public import SymPlGH.Paper.Section15CutsTestStrandCell
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireProjRule

/-!
# Section 15.12, clause (T0) at the cell: the projection rule of the tests on the words of wire letters from the base

The tests of the cuts at a position are the slot twists of the realized tests of their sides at the base, and every
word of wire letters is the record word of a list of the letters `W`, `Wᵛ` of the cell. So for a class of maps closed
under the slot twists, the projection rule of the tests on the words of wire letters follows from the naturality of
the record cables of the realized tests at the base through the record words of the lists of `W`, `Wᵛ`
(`testLetters_projRuleOnWire_of_base`, Lemmas 15.16 and 15.17).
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
local notation "Rn" => X.adjoinWireDatum E false

set_option hygiene false in
local notation "RLaws" => X.adjoinWireDatum_laws E false

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

set_option hygiene false in
local notation "PR" => Y.twoLetterPartReal (openedNewCodes Dt L) R' X E hK hO

set_option hygiene false in
local notation "TP" => Y.testLetterPass₀ (openedNewCodes Dt L) R' X E hK hO UL

/-- **The wire letters of the bent datum are the letters `W`, `Wᵛ` of the cell**: `wire` is the letter `false`,
`wireDual` the letter `true`. -/
theorem exists_cellWireLetter_of_wire (c : Fin (Rn).letters) (hc : X.WireLetter R' E c) :
    ∃ b, c = X.cellWireLetter R' E b := by
  rcases hc with rfl | rfl
  · exact ⟨false, rfl⟩
  · exact ⟨true, rfl⟩

set_option maxHeartbeats 1600000 in
include hper h₁ h₂ hU hUL in
/-- **The projection rule of the tests of the cuts on the words of wire letters from the rule at the base**
(clause (T0) of Theorem 15.20; Lemmas 15.16 and 15.17): for a class of maps closed under the slot twists and a reading
of the fused letters whose wire letters are `W`, `Wᵛ`, the strand of every test at every position through every word
of wire letters is natural for every bimodule map of the class with an idempotent nonzero multiple, when the record
cables of the realized tests of the two sides at the base through the record words of the lists of `W`, `Wᵛ` are. -/
theorem testLetters_projRuleOnWire_of_base (O : RecordDatum.SlotOrbit (Rb)) {Xv : RecordDatum.RecordVacua (lawsb)}
    (F : Xv.FusedLetters) (hFw : ∀ c, F.wire c → ∃ b, c = X.cellWireLetter R' E b)
    {Act : ∀ {w : List (Fin (Rb).letters)}, (Rb).OMap w w → Prop}
    (hAct : ∀ (g : (Rb).Perms) {w : List (Fin (Rb).letters)} (J : (Rb).OMap w w), Act J →
      Act (RecordDatum.otwist (lawsb) g J))
    (hbase : ∀ (b : Bool) (l : List Bool)
      (J : (Rn).OMap (cellWord Y (openedNewCodes Dt L) R' X E (wireListWord Y l))
        (cellWord Y (openedNewCodes Dt L) R' X E (wireListWord Y l))),
      Act J → (Rn).OBimod (RLaws) J → ∀ c : X.L.K, c ≠ 0 →
        RecordDatum.ocomp (RLaws) (c⁻¹ • J) (c⁻¹ • J) = c⁻¹ • J →
          RecordDatum.CableNat (RLaws) (RecordDatum.letterCable (RLaws) ((PR) b) ((TP) b)
            (cellWord Y (openedNewCodes Dt L) R' X E (wireListWord Y l))) J) :
    (Y.testLetters Dt L R' X E Xr hK hO UL hper h₁ h₂ hU hUL hbr O).ProjRuleOnWire F Act := by
  intro i u hu J hJ hb c hc idem
  have hPR : (Rb).LeftLinear ((PR) i.2) :=
    (obimod_bendDatum (openedNewCodes Dt L) R' X E (Y.obimod_twoLetterPartReal Dt L R' X E Xr hK hO hbr i.2)).1
  refine Paper.Section15Steps.TestLetters.cableNat_otwist _ i hPR ((TP) i.2) (O.shift i.1) rfl (fun _ => rfl) J hb c
    hc idem ?_
  intro J' hb' idem' hJJ
  have hA : Act J' := by
    have h := hAct (O.shift i.1)⁻¹ J hJ
    rwa [hJJ, ← RecordDatum.otwist_mul, inv_mul_cancel, RecordDatum.otwist_one (lawsb) hb'.1] at h
  obtain ⟨l, rfl⟩ := exists_eq_cellWord_wireListWord Y (openedNewCodes Dt L) R' X E hFw u hu
  have h := hbase i.2 l J' hA (X.unbend_obimod E false hb') c hc idem'
  unfold RecordDatum.CableNat at h ⊢
  simp only [ocomp_bendDatum_eq, otensor_bendDatum_eq, oid_bendDatum_eq, letterCable_bendDatum_eq]
  exact h

/-- **The wire letters of the reading of the fused letters at the bent datum are `W`, `Wᵛ`.** -/
theorem bendWireFusedLetters_wire (Xv : RecordDatum.RecordVacua (lawsb))
    (h2 : ∀ v, Xv.pass v (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (0 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedWireIso E (RLaws)))
    (h3 : ∀ v, Xv.pass v (RecordDatum.wemb (R := X.fusedSys E.srt E.rs E.readerL) (1 : Fin 2)) =
      RecordDatum.fusedPassO (lawsb) (Xv.pass v RecordDatum.wireDual) (Xv.pass v RecordDatum.wire)
        (X.fusedSourceIso R' E (RLaws) UL)) (c : Fin (Rb).letters)
    (hc : (X.bendWireFusedLetters R' E UL hper h₁ h₂ hU hUL Xv h2 h3).wire c) :
    ∃ b, c = X.cellWireLetter R' E b :=
  exists_cellWireLetter_of_wire Dt L R' X E c hc

end RNatCell

end SymPlGH.Evaluation.Odd.Record
