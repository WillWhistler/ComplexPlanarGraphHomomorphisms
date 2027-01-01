module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreHost
public import SymPlGH.Evaluation.Odd.Record.CouponsTransfer
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The stabiliser of the cell at the bent datum (Lemmas 13.27 and 15.17)

Lemma 15.17 (the position pairs of the transported maps), Lemma 13.27 (the slot
arrows act on the maps by conjugation with `α_g` and move the copies and their supports; `α_g γ_i = γ_(g_s(i))`).

The bent datum with the wire keeps the slots, the slot actions and the slot twists of the datum with the wire
(`RecordDatum.slotAction_withCoupons`, `ResolvedChargedData.bend_slotAction`, `ResolvedChargedData.bend_otwist`).
At the bent datum:

* `RNatCell.bentCellOrbit`, `RNatCell.bentCentreLabels`: the positions of the pairs of slots of the two outer sorts,
  based at the cell, and the labels of the slots of the sort of the centre;
* `RNatCell.bentCellOrbit_fix`: a slot permutation fixing the base position fixes the frame slots of the last two
  slots of the opening;
* `RNatCell.bent_hstabm`, `RNatCell.bent_hstabc`, `RNatCell.bent_hstabs`: the stabiliser of the base position fixes
  the product of the realized host, and moves the copies of the centre and their supports with their labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (n : ℕ) (cin cout : Fin n → List (Fin R.letters))
  (cp : ∀ k, Matrix (WordIdx R.letterDim (cout k)) (WordIdx R.letterDim (cin k)) L.K)

/-- **The slot actions of a datum are those of the datum with other coupons.** -/
theorem slotAction_withCoupons (g : R.Perms) : (R.withCoupons n cin cout cp).slotAction g = R.slotAction g := rfl

end RecordDatum

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) k} {Lt : ResolvedLetters Fr (2 * period) (fun _ => qP)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin qP) (Fin k × Fin qP) ℂ}
  (X : ResolvedChargedData D period Fr Lt letterSort lrd) (E : X.ExtendedReaders) (s : Bool)

open scoped Notation.Rn_RLaws_etc Notation.lawsb

/-- **The slot actions of the bent datum are those of the datum with the wire.** -/
theorem bend_slotAction (g : (Rn).Perms) : (Rb).slotAction g = (Rn).slotAction g :=
  RecordDatum.slotAction_withCoupons (Rn) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon g

/-- **The slot twists of the bent datum are those of the datum with the wire.** -/
theorem bend_otwist (g : (Rn).Perms) {u v : List (Fin (Rn).letters)} (f : (Rn).OMap u v) :
    RecordDatum.otwist (lawsb) g f = RecordDatum.otwist (RLaws) g f :=
  RecordDatum.otwist_withCoupons (RLaws) (Rb).coupons (Rb).couponIn (Rb).couponOut (Rb).coupon g f

end ResolvedChargedData

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')

open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rb_3 Notation.lawsb_3

/-- **The positions of the pairs of slots of the two outer sorts at the bent datum, based at the cell.** -/
abbrev bentCellOrbit : RecordDatum.SlotOrbit (Rb) :=
  RecordDatum.pairOrbit (R := Rb) (Sum.inl false) (Sum.inl true)
    (fun h => Bool.false_ne_true (Sum.inl_injective h))
    (cellFrameSlot Y N Cd false Y.lastSlotL) (cellFrameSlot Y N Cd true Y.lastSlotR)

/-- **The labels of the copies at the bent datum**: the slots of the sort of the centre. -/
abbrev bentCentreLabels : RecordDatum.LabelAction (Rb) (Fin ((Rb).slots (Sum.inr zs))) :=
  RecordDatum.sortLabels (R := Rb) (Sum.inr zs)

/-- A slot permutation fixing the base position at the bent datum fixes the frame slots of the last two slots. -/
theorem bentCellOrbit_fix {k : (Rb).Perms}
    (hk : (bentCellOrbit Y N R' X E).act k (bentCellOrbit Y N R' X E).base = (bentCellOrbit Y N R' X E).base) :
    k (Sum.inl false) (cellFrameSlot Y N Cd false Y.lastSlotL) = cellFrameSlot Y N Cd false Y.lastSlotL ∧
      k (Sum.inl true) (cellFrameSlot Y N Cd true Y.lastSlotR) = cellFrameSlot Y N Cd true Y.lastSlotR :=
  Prod.ext_iff.mp hk

/-- **The stabiliser of the base position fixes the product of the realized host** at the bent datum (`hstabm`,
Lemma 13.27). -/
theorem bent_hstabm : ∀ k, (bentCellOrbit Y N R' X E).act k (bentCellOrbit Y N R' X E).base =
    (bentCellOrbit Y N R' X E).base →
    RecordDatum.otwist (lawsb) k (cellHostMul Y N R' X E hK hO K) = cellHostMul Y N R' X E hK hO K := fun k hk =>
  (X.bend_otwist E false k _).trans (otwist_cellHostMul_stab Y N R' K X E hK hO k (bentCellOrbit_fix Y N R' X E hk).1
    (bentCellOrbit_fix Y N R' X E hk).2)

/-- **The stabiliser of the base position moves the copies of the centre with their labels** at the bent datum
(`hstabc`, Lemma 13.27). -/
theorem bent_hstabc (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) :
    ∀ k, (bentCellOrbit Y N R' X E).act k (bentCellOrbit Y N R' X E).base = (bentCellOrbit Y N R' X E).base →
      ∀ j, RecordDatum.otwist (lawsb) k (centreCopy E hK hO hF root j) =
        centreCopy E hK hO hF root ((bentCentreLabels N R' zs X E).act k j) := fun k hk j =>
  (X.bend_otwist E false k _).trans (otwist_centreCopy Y N R' K zs hZ X E hK hO hF root j k
    (bentCellOrbit_fix Y N R' X E hk).1 (bentCellOrbit_fix Y N R' X E hk).2)

/-- **The stabiliser of the base position moves the supports of the copies with their labels** at the bent datum
(`hstabs`, Lemma 13.27). -/
theorem bent_hstabs (hF : CentreCopyField Y N R' K zs hZ X) (root : X.L.K) (b : ℕ) :
    ∀ k, (bentCellOrbit Y N R' X E).act k (bentCellOrbit Y N R' X E).base = (bentCellOrbit Y N R' X E).base →
      ∀ j, (Rb).slotAction k *ᵥ centreSupp E hK hO hF root j b =
        centreSupp E hK hO hF root ((bentCentreLabels N R' zs X E).act k j) b := fun k hk j => by
  rw [X.bend_slotAction E false k]
  exact slotAction_centreSupp Y N R' K zs hZ X E hK hO hF root j b k (bentCellOrbit_fix Y N R' X E hk).1
    (bentCellOrbit_fix Y N R' X E hk).2

end RNatCell

end SymPlGH.Evaluation.Odd.Record
