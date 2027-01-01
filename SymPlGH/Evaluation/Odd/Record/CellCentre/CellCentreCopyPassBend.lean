module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPassAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireLaws
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The passages of the host of the cell through the wire letters of the bent datum pass the copies of the centre

Lemma 15.17 (the copy `(γ_i ⊗ 1)(m^* η)` of the centre), Lemmas 15.17 and 15.23.

A passage of a host through a letter passes a state `x` when `P (x ⊗ 1_c) = 1_c ⊗ x`. This identity is kept when
the datum takes other coupons (`RecordDatum.passState_withCoupons`), so it holds at the bent datum as soon as it holds
at the datum with the wire (`ResolvedChargedData.bend_passState`). At the cell's own codes the passages of the
realized host through the wire letters of the bent datum are the realized cut passages, which pass every copy of the
centre at the datum with the wire (`cellHostWirePass_centreCopy_cell`); hence they pass them at the bent datum
(`cellWirePass₀_centreCopy_cell`), the hypothesis on the copies of the centre of the laws of the host of the cell.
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

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) (n : ℕ)
  (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K)

/-- **A passage passing a state passes it with other coupons.** -/
theorem passState_withCoupons {h : List (Fin R.letters)} {c : Fin R.letters} (p : R.OMap (h ++ [c]) ([c] ++ h))
    (x : R.OMap [] h) (hp : ocomp laws p (otensor laws x (oid laws [c])) = otensor laws (oid laws [c]) x) :
    ocomp (withCoupons_laws R n cin cout cp laws) p
        (otensor (withCoupons_laws R n cin cout cp laws) x (oid (withCoupons_laws R n cin cout cp laws) [c])) =
      otensor (withCoupons_laws R n cin cout cp laws) (oid (withCoupons_laws R n cin cout cp laws) [c]) x := by
  rw [ocomp_withCoupons laws n cin cout cp, otensor_withCoupons laws n cin cout cp x,
    otensor_withCoupons laws n cin cout cp _ x, oid_withCoupons laws n cin cout cp]
  exact hp

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

/-- **A passage passing a state at the datum with the wire passes it at the bent datum.** -/
theorem bend_passState {h : List (Fin (X.adjoinWireDatum E s).letters)} {c : Fin (X.adjoinWireDatum E s).letters}
    (p : (X.adjoinWireDatum E s).OMap (h ++ [c]) ([c] ++ h)) (x : (X.adjoinWireDatum E s).OMap [] h)
    (hp : RecordDatum.ocomp (X.adjoinWireDatum_laws E s) p (RecordDatum.otensor (X.adjoinWireDatum_laws E s) x
        (RecordDatum.oid (X.adjoinWireDatum_laws E s) [c])) =
      RecordDatum.otensor (X.adjoinWireDatum_laws E s) (RecordDatum.oid (X.adjoinWireDatum_laws E s) [c]) x) :
    RecordDatum.ocomp (X.bendWireDatum_laws E s) p (RecordDatum.otensor (X.bendWireDatum_laws E s) x
        (RecordDatum.oid (X.bendWireDatum_laws E s) [c])) =
      RecordDatum.otensor (X.bendWireDatum_laws E s) (RecordDatum.oid (X.bendWireDatum_laws E s) [c]) x :=
  RecordDatum.passState_withCoupons (X.adjoinWireDatum_laws E s) (X.bendWireDatum E s).coupons
    (X.bendWireDatum E s).couponIn (X.bendWireDatum E s).couponOut (X.bendWireDatum E s).coupon p x hp

end ResolvedChargedData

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

open scoped Notation.LObjY Notation.AlphY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : (NC).τ) (hZ : (NC).G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame ((NC).letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (NC).charged) (NC).letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer (NC).G (NC).mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom) (UL : Matrix (Fin q) (Fin q) X.L.K)

open scoped Notation.Rb_3 Notation.lawsb_3

end RNatCell

end SymPlGH.Evaluation.Odd.Record
