module

public import SymPlGH.Paper.Section15CutsTestsProjRule
public import SymPlGH.Paper.Section15CutsTwoLetterTestsCell

/-!
# Section 15.12, step 15.p.9.cuts at the cell: the projection rule for the tests of the cuts

The tests of the cuts at the positions of a slot orbit (`twoLetterTests`) are slot twists of the realizations of the
total-zero pairs, actual idempotents, so they lie in the class `IdemTwist` (`twoLetterTests_idemTwist`). A projection
rule for the maps of a class together with `IdemTwist` is therefore a projection rule for the maps of the class
together with the tests (`projRuleOn_twoLetterTests`); with the rule for the maps realized at the bend datum
(`cellWireCell_projRule_realized_or_idemTwist`) this is the projection rule of the host of the cell for the realized
maps and the tests.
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
  {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)
  {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort
    (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
  (E : X.ExtendedReaders) (Xr : ∀ t, RealizedCode (onePairRead Y) (Dt t))
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (openedNewCodes Dt L).G (openedNewCodes Dt L).mixed Cd Y.O R').K)
  (hO : MatOverL X.L Y.O.res.ι) (hbr : ∀ t, RealizedBridge Y (Xr t))

set_option hygiene false in
local notation "Rb" => X.bendWireDatum E false

set_option hygiene false in
local notation "lawsb" => X.bendWireDatum_laws E false

/-- **The tests of the cuts are slot twists of realized idempotents** (step 15.p.9.cuts). -/
theorem twoLetterTests_idemTwist (O : RecordDatum.SlotOrbit (Rb)) (i : O.V × Bool) :
    IdemTwist Y (openedNewCodes Dt L) R' X E hK hO ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).proj i) :=
  ⟨O.shift i.1, Y.twoLetterWord i.2, Y.twoLetterPartHom i.2, Y.twoLetterPartHom_actual i.2,
    Y.twoLetterPartHom_idem i.2, Y.obimod_twoLetterPartReal Dt L R' X E Xr hK hO hbr i.2, rfl, HEq.rfl⟩

/-- **A map equal to a test of the cuts on its word is a slot twist of a realized idempotent.** -/
theorem idemTwist_of_twoLetterTests (O : RecordDatum.SlotOrbit (Rb)) {u : List (Fin (Rb).letters)}
    (J : (Rb).OMap u u)
    (h : ∃ i, ∃ _ : u = (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).word i,
      HEq J ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).proj i)) :
    IdemTwist Y (openedNewCodes Dt L) R' X E hK hO J := by
  obtain ⟨i, rfl, hJ⟩ := h
  cases hJ
  exact twoLetterTests_idemTwist Y Dt L R' X E Xr hK hO hbr O i

/-- **The projection rule for a class with the tests of the cuts** (step 15.p.9.cuts): a projection rule for the
maps of a class and the slot twists of the realized idempotents is a projection rule for the maps of the class and
the tests. -/
theorem projRuleOn_twoLetterTests (O : RecordDatum.SlotOrbit (Rb)) (V : RecordDatum.RecordVacua (lawsb))
    {Aw : Fin (Rb).letters → Prop} {Act : ∀ {u : List (Fin (Rb).letters)}, (Rb).OMap u u → Prop}
    (hw : V.ProjRuleOn Aw (fun {_} J => Act J ∨ IdemTwist Y (openedNewCodes Dt L) R' X E hK hO J)) :
    V.ProjRuleOn Aw (fun {u} J => Act J ∨ ∃ i, ∃ _ : u = (Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).word i,
      HEq J ((Y.twoLetterTests Dt L R' X E Xr hK hO hbr O).proj i)) :=
  fun v u hu J hJ => hw v u hu J (hJ.imp_right (idemTwist_of_twoLetterTests Y Dt L R' X E Xr hK hO hbr O J))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
