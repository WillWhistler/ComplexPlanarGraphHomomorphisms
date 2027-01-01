module

public import SymPlGH.Evaluation.Odd.Record.RankedCompReaders
public import SymPlGH.Evaluation.Odd.Codes.FrobPassedReader
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# Readers of the comparison codes by passed partitions (Section 15)

Lemma 15.17 (J is carried through W^v; the two C legs act at the matching cut, on S^v by the
right action and on S by the left action, and by the action squares and the braid relation this action is
natural for the code passages; the projections of the distinct points add up to I; the reader and its adjoint
are both actual), Lemma 15.17.

At the pair of a fused letter `j`, the comparison code `J = Dt (comp j)`, a COPY code, passes the first letter of the
pair, is brought to its reference points `ι l`, and is acted on there by a partition of unity `Q_l` of the pair
(`PairReaderParts`). With the braid relation at the reference points (the crossing `M t` of every code `t` through the
labels) and the naturality of the action in the middle, this is a reader of the pair carrier
(`PairReaderParts.reader`, `FrobCodeFamily.Reader.ofPassedPartition`); with algebraic and actual entries the readers
of the two fused letters are readers of the comparison codes (`CompReaders.ofParts`); ranked at the rank of their
points by `CompReaders.toRanked`.
-/

@[expose] public section

noncomputable section
open SymPlGH.Evaluation.Odd.Record.ExpansionTable (pairDeg pairDegV)
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

open scoped Notation.Lp

variable (period) in
/-- The carrier of the first letter `l(s, e)` of the pair of a fused letter. -/
abbrev pairFirstCarrier {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (V W : ℕ → F.Carrier (Fin q))
    (j : Fin 2) : F.Carrier (Fin q) :=
  chargedSel period V W
    (Charged.chargeOf period (Charged.dletter period (decide (j = 1)) (pairDeg period (decide (j = 1)))))

variable (period) in
/-- The carrier of the rest of the pair of a fused letter: its second letter `l(s, −e)` and the unit. -/
abbrev pairRestCarrier {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (V W : ℕ → F.Carrier (Fin q))
    (j : Fin 2) : F.Carrier (Fin q × Unit) :=
  (chargedSel period V W
    (Charged.chargeOf period (Charged.dletter period (decide (j = 1)) (pairDegV period (decide (j = 1)))))).tensor
    (FrobCodeFamily.Carrier.unitC F)

/-- The carrier of a pair of Frobenius codes is the tensor product. -/
theorem frobPairCarrier_eq_tensor {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    (V W : ℕ → F.Carrier (Fin q)) (j : Fin 2) :
    frobPairCarrier period V W j = (pairFirstCarrier period V W j).tensor (pairRestCarrier period V W j) :=
  rfl

section Parts

variable (N : FrobNewCodes S) (srt : Fin 2 → N.τ)

set_option genSizeOfSpec false in
set_option genInjectivity false in
/-- **The parts of a reader of the pair of a fused letter by a passed partition** (Lemma 15.17): the code
at the letter is a COPY code; reference points `ι l` of the code indexed by labels; a partition of unity `Q_l` of
self-adjoint projections of the pair, commuting with the blocks of the passage of the code through the first letter
beside the rest; for every code `t` a crossing `M t` through the labels at which the crossing of `t` through the code
keeps the reference points, and for which the action in the middle is natural; algebraic and actual entries of the
passed partition. -/
structure PairReaderParts (j : Fin 2) where
  /-- The code at the letter is a COPY code. -/
  copy : (N.family.code (Sum.inr (srt j))).IsCopy
  /-- The labels of the reference points. -/
  Λ : Type
  [Λfin : Fintype Λ]
  [Λdec : DecidableEq Λ]
  /-- The reference points. -/
  ι : Λ → (N.family.code (Sum.inr (srt j))).H
  /-- The action at the reference points on the pair. -/
  Q : Λ → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ
  herm : ∀ l, (Q l).IsHermitian
  orth : ∀ l l', Q l * Q l' = if l = l' then Q l else 0
  sum : ∑ l, Q l = 1
  comm : ∀ o i l, Q l * (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr (srt j))) o i ⊗ₖ
    (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ)) =
      (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr (srt j))) o i ⊗ₖ 1) * Q l
  /-- The crossings of the codes through the labels. -/
  M : ∀ t, Matrix (Λ × (N.family.code t).H) ((N.family.code t).H × Λ) ℂ
  /-- The crossings keep the reference points. -/
  href : ∀ t l' u i y, N.family.T t (Sum.inr (srt j)) (ι l', u) (i, y) =
    ∑ l, if y = ι l then M t (l', u) (i, l) else 0
  /-- The action in the middle is natural for every code. -/
  natural : ∀ t a c l, passageBlock ((frobPairCarrier period N.V' N.W' j).pass t) a c * Q l =
    ∑ h₁, ∑ h₂, ∑ l', M t (l', h₂) (h₁, l) •
      (Q l' * (passageBlock ((pairFirstCarrier period N.V' N.W' j).pass t) h₁ c ⊗ₖ
        passageBlock ((pairRestCarrier period N.V' N.W' j).pass t) a h₂))

attribute [instance] PairReaderParts.Λfin PairReaderParts.Λdec

variable {N srt}

/-- **The reader of the pair of a fused letter by its passed partition** (Lemma 15.17). -/
def PairReaderParts.reader {j : Fin 2} (X : PairReaderParts N srt j) :
    N.family.Reader (frobPairCarrier period N.V' N.W' j) (Sum.inr (srt j)) :=
  FrobCodeFamily.Reader.ofPassedPartition (pairFirstCarrier period N.V' N.W' j) (pairRestCarrier period N.V' N.W' j)
    (Sum.inr (srt j)) X.copy X.ι X.Q X.herm X.orth X.sum X.comm X.M X.href X.natural

/-- The projection of the reader built from its parts is the passed partition of the pair carrier
    passage by `ι` and `Q`. -/
theorem PairReaderParts.reader_proj {j : Fin 2} (X : PairReaderParts N srt j) :
    X.reader.proj = refPassedPartition ((pairFirstCarrier period N.V' N.W' j).pass (Sum.inr (srt j))) X.ι X.Q :=
  rfl

end Parts

section Comp

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt}

/-- **Readers of the comparison codes from the parts of their passed partitions** (Lemma 15.17): the readers
of the pairs of the fused letters by their passed partitions, with algebraic and actual entries. -/
def CompReaders.ofParts (X : ∀ j, PairReaderParts (openedNewCodes Dt L) RNatSort.comp j)
    (algebraic : ∀ j x u v, IsAlgebraic ℚ ((X j).reader.proj x u v))
    (actual : ∀ j, (fun (cy : (Dt (RNatSort.comp j)).code.H × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
      (chargedPair period j)) y => (X j).reader.proj cy.1 cy.2 y) ∈ (Lp).currentCodeMapBank
      (shores (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (shores (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (shores (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (Lp) period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period)
        (chargedPair period j)))
      (Fin.append (currents (openedKeptWord D period (Dt (RNatSort.comp j)).word)) (currents (chargeWord (Lp) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j)
      (orderedProductChart (openedKeptChart S (Dt (RNatSort.comp j)).word * (Dt (RNatSort.comp j)).emb)
        (pairPinChart D period j))) :
    CompReaders Dt L where
  reader j := (X j).reader
  algebraic := algebraic
  actual := actual

end Comp

end SymPlGH.Evaluation.Odd.Record
