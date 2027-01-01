module

public import SymPlGH.Evaluation.Odd.Record.PaletteRanges
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedExtended
public import SymPlGH.Evaluation.Odd.Record.OneSlotModel
public import SymPlGH.Evaluation.Odd.Codes.FrobCodeFamily
public import SymPlGH.Evaluation.Odd.Record.KeptLetters
public import SymPlGH.Problem.Paid.PaidSuccessiveCarrierPassage
public import SymPlGH.Even.Direct.Route.RouteNamesAlgebraic
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The opening over the one-slot algebra on the local palette and the placement of codes by ranges

Section 15 (the opened carrier `F(X) := K ⊗ X` and `F(f) := I_K ⊗ f` for a natural coupon `f`; the model
`A := O_L ⊗ O_R` with one slot of each sort; the bundles have actual half-passages through `V` and `V^v` and actual
mutual symmetries, including with the old codes; a supported actual map is the restriction of an actual map to the
ranges of actual orthogonal projections at its two ends), Lemma 15.16 (every structural map lifts to the transported
objects), Lemma 13.28.

At a support pair the one-slot algebra `A = O_L ⊗ O_R` is placed on the pins of the two shores at current zero
(`oneSlotWord`) by the class charts of the outer codes, on the pairs of outer points (`oneSlotChart`): an isometric
chart vanishing off the typed tuples, with algebraic entries and its identity a member. The opening of a palette word
`T` with a chart `χ` over `A` is the word `O_L ⊗ O_R ⊗ T` (`openedWord`) at the chart `oneSlotChart ⊗ χ`
(`openedChart`); it is isometric, typed and algebraic when `χ` is, with its identity a member when that of `χ` is
(`opened_wire`), and a member `f` between two words opens to the member `I_A ⊗ f` between their openings
(`opened_mem`), the opening of a natural coupon.

A family of codes of Lemma 13.28 (special dagger Frobenius codes with their own crossings, `Codes.FrobCodeFamily`)
is placed by ranges (`CodeRanges`) when every code is the range of a member projection of an ambient word (for a bundle
over `A`: the opening of its lift), with the unit, the product, the crossings of the codes and their half-passages
through the letters of charge `±1` compressions of members between the ambient words (the letters `V`, `V^v` of the
expanded datum, Section 15: the codes pass no other letter, Lemma 15.17); the carrier of a letter is selected from
those of the grades at its charged letter (`chargedSel`, for carriers of any kind). A family of COPY codes is placed by
ranges as its family of codes of Lemma 13.28 (`CodeFamily.toFrob`): the fields are then those of a COPY family with its
own crossings. For such a family the range charts, with the passages through the letters of the other charges as
members, place the family with its charged carriers (`CodeRanges.toPlacement`, with a point of every code), and with
the passages of the outer codes through the new codes as compressions of members they place the new codes of the
verification component (`NewCodes.Placement.ofRanges`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces Word
open SymPlGH.Record.Direct (emptyChart unitColumn copyProduct)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-! ## The opening over the one-slot algebra -/

section Opening

variable (D period) in
/-- **The word of the one-slot algebra `A = O_L ⊗ O_R`** (Lemma 15.17): the pins of the two shores at current zero. -/
abbrev oneSlotWord : Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  .tensor (outerCodeWord D period false) (outerCodeWord D period true)

variable (D period) in
/-- **The opening of a palette word over the one-slot algebra** (for Lemma 15.17): the word `O_L ⊗ O_R ⊗ T`. -/
abbrev openedWord (T : Word (Letter (FramedCyclicPresentation.localPalette D period))) :
    Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  .tensor (oneSlotWord D period) T

variable (S : ChargedSupportInputs D period pair)

/-- **The chart of the one-slot algebra**: the class charts of the two outer codes, on the pairs of outer points. -/
abbrev oneSlotChart : Matrix (Fin (len (oneSlotWord D period)) → Fin q ⊕ Fin q) (oneSlotPt S) ℂ :=
  orderedProductChart (outerCodeChart S.charts false) (outerCodeChart S.charts true)

/-- **The chart of the opening of a word**: the chart of the one-slot algebra and the chart of the word. -/
abbrev openedChart (T : Word (Letter (FramedCyclicPresentation.localPalette D period))) {I : Type}
    (χ : Matrix (Fin (len T) → Fin q ⊕ Fin q) I ℂ) :
    Matrix (Fin (len (openedWord D period T)) → Fin q ⊕ Fin q) (oneSlotPt S × I) ℂ :=
  orderedProductChart (oneSlotChart S) χ

/-- The one-slot chart is an isometry. -/
theorem oneSlotChart_iso : (oneSlotChart S)ᴴ * oneSlotChart S = 1 :=
  orderedProductChart_isometry _ _ (outerCodeChart_iso S.charts false) (outerCodeChart_iso S.charts true)

/-- The one-slot chart vanishes on coordinates whose shore sides do not match the one-slot word. -/
theorem oneSlotChart_typed :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (oneSlotWord D period) j) → ∀ x, oneSlotChart S z x = 0 :=
  orderedProductChart_typed (outerCodeWord D period false) (outerCodeWord D period true) _ _
    (outerCodeChart_typed S.charts false) (outerCodeChart_typed S.charts true)

/-- Every entry of the one-slot chart is algebraic over `ℚ`. -/
theorem oneSlotChart_algebraic : ∀ z x, IsAlgebraic ℚ (oneSlotChart S z x) :=
  orderedProductChart_algebraic (S.outerCodeChart_algebraic false) (S.outerCodeChart_algebraic true)

variable {S} {T T' : Word (Letter (FramedCyclicPresentation.localPalette D period))} {I I' : Type} [Fintype I]
  [DecidableEq I] [Fintype I'] [DecidableEq I'] {χ : Matrix (Fin (len T) → Fin q ⊕ Fin q) I ℂ}
  {χ' : Matrix (Fin (len T') → Fin q ⊕ Fin q) I' ℂ}

variable (S) in
/-- The opened chart of an isometric chart is an isometry. -/
theorem openedChart_iso (iso : χᴴ * χ = 1) : (openedChart S T χ)ᴴ * openedChart S T χ = 1 :=
  orderedProductChart_isometry _ _ (oneSlotChart_iso S) iso

variable (S) in
/-- The opened chart of a typed chart is typed. -/
theorem openedChart_typed (typed : ∀ z, ¬ (∀ j, shoreSide (z j) = shores T j) → ∀ x, χ z x = 0) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (openedWord D period T) j) → ∀ x, openedChart S T χ z x = 0 :=
  orderedProductChart_typed (oneSlotWord D period) T _ _ (oneSlotChart_typed S) typed

variable (S) in
/-- The opened chart of an algebraic chart is algebraic. -/
theorem openedChart_algebraic (algebraic : ∀ z x, IsAlgebraic ℚ (χ z x)) :
    ∀ z x, IsAlgebraic ℚ (openedChart S T χ z x) :=
  orderedProductChart_algebraic (oneSlotChart_algebraic S) algebraic

variable {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}
  (xfer : FineToLocal D period X hl hr)

variable (S) in
include xfer in
/-- **The identity of the one-slot algebra is a member** at its chart (for Lemma 15.17). -/
theorem oneSlot_wire : (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ∈
    (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (oneSlotWord D period))
      (shores (oneSlotWord D period)) (currents (oneSlotWord D period)) (currents (oneSlotWord D period))
      (oneSlotChart S) (oneSlotChart S) := by
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel
    (outerCode_wire xfer S.charts false) (outerCode_wire xfer S.charts true)
  rw [Matrix.one_kronecker_one] at h
  rw [shores_tensor, currents_tensor]
  exact h

include xfer in
/-- **A member between two words opens to a member between their openings** (Section 15: `F(f) := I_A ⊗ f` for a
natural coupon `f`). -/
theorem opened_mem {f : Matrix I' I ℂ} (hf : f ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores T) (shores T') (currents T) (currents T') χ χ') :
    (1 : Matrix (oneSlotPt S) (oneSlotPt S) ℂ) ⊗ₖ f ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (openedWord D period T))
        (shores (openedWord D period T')) (currents (openedWord D period T)) (currents (openedWord D period T'))
        (openedChart S T χ) (openedChart S T' χ') := by
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_parallel (oneSlot_wire S xfer) hf
  rw [shores_tensor (oneSlotWord D period) T, currents_tensor (oneSlotWord D period) T,
    shores_tensor (oneSlotWord D period) T', currents_tensor (oneSlotWord D period) T']
  exact h

include xfer in
/-- **The identity of an opening is a member** when that of the word is. -/
theorem opened_wire (wire : (1 : Matrix I I ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores T) (shores T) (currents T) (currents T) χ χ) :
    (1 : Matrix (oneSlotPt S × I) (oneSlotPt S × I) ℂ) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (openedWord D period T))
        (shores (openedWord D period T)) (currents (openedWord D period T)) (currents (openedWord D period T))
        (openedChart S T χ) (openedChart S T χ) := by
  have h := opened_mem (S := S) xfer wire
  rwa [Matrix.one_kronecker_one] at h

end Opening

/-! ## The placement of a code family by ranges of member projections -/

variable (D period) in
/-- The word of a letter. -/
abbrev chargedLetterWord (a : Fin (Charged.dLetters period)) :
    Word (Letter (FramedCyclicPresentation.localPalette D period)) :=
  .letter (chargeLetter (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
    (localPalette_rightOrder_dvd D period) a)

/-- **The carrier of a charged letter, for carriers of any kind** (`chargedCarrier`): the right carrier at grade `−u`
for the letter `l(true, u)`, the left carrier at grade `u` for `l(false, u)`. -/
def chargedSel (N : ℕ) [NeZero N] {α : Type} (V W : ℕ → α) (x : Fin (2 * N)) : α :=
  if (Charged.letterEquiv N x).1 then V (Charged.grade N (Charged.letterEquiv N x).2)
  else W (Charged.letterEquiv N x).2.val

/-- **The charged carriers of a family of COPY codes, as carriers of its family of codes of Lemma 13.28**, pass the
codes as the charged carriers of the family. -/
theorem chargedSel_toFrob_pass {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} (N : ℕ) [NeZero N]
    (V W : ℕ → F.Carrier (Fin q)) (x : Fin (2 * N)) (s : σ) :
    (chargedSel N (fun m => (V m).toFrob) (fun m => (W m).toFrob) x).pass s = (chargedCarrier N V W x).pass s := by
  unfold chargedSel chargedCarrier
  split <;> rfl

variable (D period) in
/-- **A placement of a family of codes by ranges of member projections** (for Lemma 15.17): for every code of a family
of codes of Lemma 13.28 (special dagger Frobenius codes with their own crossings) an ambient word with an isometric
chart vanishing off the typed tuples, with algebraic entries and its identity a member (for a bundle over the one-slot
algebra: the opening `openedWord` of its lift at `openedChart`); an isometry with algebraic entries of the coordinates
of the code into the ambient coordinates whose range projection on the code is a member (an actual projection with
range the code); and the unit, the product, the crossings of the codes and their half-passages through the letters of
charge `±1` (Section 15) as compressions of members between the ambient words (the lifted structure
maps, Lemma 15.16). For a family of COPY codes (`CodeFamily.toFrob`) these
are the unit, the COPY product and the crossings of the family. -/
structure CodeRanges {τ : Type} [Fintype τ] [DecidableEq τ] (F : Codes.FrobCodeFamily τ)
    (V W : ℕ → F.Carrier (Fin q)) where
  /-- The ambient word of a code. -/
  amb : τ → Word (Letter (FramedCyclicPresentation.localPalette D period))
  /-- The coordinates of the ambient chart. -/
  I : τ → Type
  [fin : ∀ t, Fintype (I t)]
  [dec : ∀ t, DecidableEq (I t)]
  /-- The ambient chart. -/
  ambChart : ∀ t, Matrix (Fin (len (amb t)) → Fin q ⊕ Fin q) (I t) ℂ
  ambIso : ∀ t, (ambChart t)ᴴ * ambChart t = 1
  ambTyped : ∀ t z, ¬ (∀ j, shoreSide (z j) = shores (amb t) j) → ∀ x, ambChart t z x = 0
  ambAlgebraic : ∀ t z x, IsAlgebraic ℚ (ambChart t z x)
  ambWire : ∀ t, (1 : Matrix (I t) (I t) ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (amb t)) (shores (amb t)) (currents (amb t)) (currents (amb t)) (ambChart t) (ambChart t)
  /-- The isometry of the coordinates of a code into the ambient coordinates. -/
  emb : ∀ t, Matrix (I t) (F.code t).H ℂ
  embIso : ∀ t, (emb t)ᴴ * emb t = 1
  embAlgebraic : ∀ t i x, IsAlgebraic ℚ (emb t i x)
  /-- **The range projection of a code is a member.** -/
  proj : ∀ t, emb t * (F.code t).P * (emb t)ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (amb t)) (shores (amb t)) (currents (amb t)) (currents (amb t)) (ambChart t) (ambChart t)
  /-- The unit of a code at its ambient word. -/
  unitW : ∀ t, Matrix (I t) Unit ℂ
  unitMem : ∀ t, unitW t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (shores (amb t))
    (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period)))) (currents (amb t))
    (emptyChart q) (ambChart t)
  unitEq : ∀ t, (emb t)ᴴ * unitW t = (F.code t).η
  /-- The product of a code at its ambient word. -/
  mulW : ∀ t, Matrix (I t) (I t × I t) ℂ
  mulMem : ∀ t, mulW t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (Fin.append (shores (amb t)) (shores (amb t))) (shores (amb t))
    (Fin.append (currents (amb t)) (currents (amb t))) (currents (amb t))
    (orderedProductChart (ambChart t) (ambChart t)) (ambChart t)
  mulEq : ∀ t, (emb t)ᴴ * mulW t * (emb t ⊗ₖ emb t) = (F.code t).m
  /-- The crossings of the codes at their ambient words. -/
  crossW : ∀ s t, Matrix (I t × I s) (I s × I t) ℂ
  crossMem : ∀ s t, crossW s t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (Fin.append (shores (amb s)) (shores (amb t))) (Fin.append (shores (amb t)) (shores (amb s)))
    (Fin.append (currents (amb s)) (currents (amb t))) (Fin.append (currents (amb t)) (currents (amb s)))
    (orderedProductChart (ambChart s) (ambChart t)) (orderedProductChart (ambChart t) (ambChart s))
  crossEq : ∀ s t, (emb t ⊗ₖ emb s)ᴴ * crossW s t * (emb s ⊗ₖ emb t) = F.T s t
  /-- The half-passages of the codes through the letters of charge `±1` at their ambient words (Lemma 15.17). -/
  passW : ∀ (a : Fin (Charged.dLetters period)), Charged.IsKeptD period a → ∀ t, Matrix (Fin q × I t) (I t × Fin q) ℂ
  passMem : ∀ a ha t, passW a ha t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (Fin.append (shores (amb t)) (shores (chargedLetterWord D period a)))
    (Fin.append (shores (chargedLetterWord D period a)) (shores (amb t)))
    (Fin.append (currents (amb t)) (currents (chargedLetterWord D period a)))
    (Fin.append (currents (chargedLetterWord D period a)) (currents (amb t)))
    (orderedProductChart (ambChart t) (wordPinChart (chargedLetterWord D period a)))
    (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (ambChart t))
  passEq : ∀ a ha t, ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ emb t)ᴴ * passW a ha t *
    (emb t ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) = (chargedSel period V W (Charged.chargeOf period a)).pass t

attribute [instance] CodeRanges.fin CodeRanges.dec

namespace CodeRanges

section General

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : Codes.FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)

/-- **The chart of a code**: the ambient chart on the range of its isometry. -/
abbrev codeChart (t : τ) : Matrix (Fin (len (Cr.amb t)) → Fin q ⊕ Fin q) (F.code t).H ℂ := Cr.ambChart t * Cr.emb t

/-- **Ranges for carriers passing the codes as others at the letters of charge `±1`**: the placement by ranges reads
the carriers only at the letters of charge `±1`. -/
def congrKept (V' W' : ℕ → F.Carrier (Fin q))
    (h : ∀ a, Charged.IsKeptD period a → ∀ t, (chargedSel period V W (Charged.chargeOf period a)).pass t =
      (chargedSel period V' W' (Charged.chargeOf period a)).pass t) : CodeRanges D period F V' W' :=
  { Cr with passEq := fun a ha t => (Cr.passEq a ha t).trans (h a ha t) }

end General

/-- **The identity of a letter is a member at its pin chart.** -/
theorem letter_wire (C : FramedCyclicPresentation D period) (positive : 0 < q) (a : Fin (Charged.dLetters period)) :
    (1 : Matrix (Fin q) (Fin q) ℂ) ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (chargedLetterWord D period a)) (shores (chargedLetterWord D period a))
      (currents (chargedLetterWord D period a)) (currents (chargedLetterWord D period a))
      (wordPinChart (chargedLetterWord D period a)) (wordPinChart (chargedLetterWord D period a)) := by
  have h := one_mem_bank_pinChart (thetaData C positive) (chargedLetterWord D period a) (Equiv.refl _)
  rwa [Equiv.coe_refl, Matrix.submatrix_id_id] at h

/-- The pin chart of the word of a charged letter is an isometry. -/
theorem letter_iso (a : Fin (Charged.dLetters period)) :
    (wordPinChart (chargedLetterWord D period a))ᴴ * wordPinChart (chargedLetterWord D period a) = 1 :=
  physicalPinChart_isometry _

/-! ### Families of COPY codes -/

section Copy

variable {τ : Type} [Fintype τ] [DecidableEq τ] {G : CodeFamily τ} {V W : ℕ → G.Carrier (Fin q)}
  (Cr : CodeRanges D period G.toFrob (fun m => (V m).toFrob) (fun m => (W m).toFrob))

/-- **The range projection of a COPY code is a member** (its projection onto the code is the identity). -/
theorem proj_copy (t : τ) : Cr.emb t * (Cr.emb t)ᴴ ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
    (shores (Cr.amb t)) (shores (Cr.amb t)) (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t)
    (Cr.ambChart t) := by
  have h := Cr.proj t
  rwa [show (G.toFrob.code t).P = 1 from rfl, Matrix.mul_one] at h

/-- **The half-passage of a COPY code through a letter of charge `±1` is a member** at the range chart of the code
and the pin chart of the letter, as the compression of a member to the range of a member projection. -/
theorem copyPass_mem (C : FramedCyclicPresentation D period) (positive : 0 < q) (a : Fin (Charged.dLetters period))
    (ha : Charged.IsKeptD period a) (t : τ) :
    (chargedDCarrier period V W a).pass t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (Cr.amb t)) (shores (chargedLetterWord D period a)))
      (Fin.append (shores (chargedLetterWord D period a)) (shores (Cr.amb t)))
      (Fin.append (currents (Cr.amb t)) (currents (chargedLetterWord D period a)))
      (Fin.append (currents (chargedLetterWord D period a)) (currents (Cr.amb t)))
      (orderedProductChart (Cr.codeChart t) (wordPinChart (chargedLetterWord D period a)))
      (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (Cr.codeChart t)) := by
  have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_compress
    (orderedProductChart_isometry _ _ (Cr.ambIso t) (letter_iso a))
    (orderedProductChart_isometry _ _ (letter_iso a) (Cr.ambIso t))
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeProj_oneRight (Cr.proj_copy t)
      (letter_wire C positive a))
    (Cr.passMem a ha t)
    ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeProj_oneLeft
      (letter_wire C positive a) (Cr.proj_copy t))
  rw [Cr.passEq a ha t, chargedSel_toFrob_pass, orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker,
    Matrix.mul_one] at h
  exact h

/-- **The placement of a family of COPY codes by ranges** (Lemma 13.28 and Section 15): every code on its ambient word
at the range chart of its isometry, with a point of every code; the identity, the unit, the COPY product, the
crossings and the half-passages through the letters of charge `±1` are members, as compressions of members to the
ranges of member projections, and the half-passages through the letters of the other charges are given members. -/
def toPlacement (pts : ∀ t, G.X t) (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (passRest : ∀ (a : Fin (Charged.dLetters period)), ¬ Charged.IsKeptD period a → ∀ t,
      (chargedDCarrier period V W a).pass t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (Cr.amb t)) (shores (chargedLetterWord D period a)))
        (Fin.append (shores (chargedLetterWord D period a)) (shores (Cr.amb t)))
        (Fin.append (currents (Cr.amb t)) (currents (chargedLetterWord D period a)))
        (Fin.append (currents (chargedLetterWord D period a)) (currents (Cr.amb t)))
        (orderedProductChart (Cr.codeChart t) (wordPinChart (chargedLetterWord D period a)))
        (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (Cr.codeChart t))) :
    ChargedCodePlacement D period G V W where
  pts := pts
  codeWord := Cr.amb
  codeChart := Cr.codeChart
  codeIso t := rangeChart_iso (Cr.ambIso t) (Cr.embIso t)
  codeTyped t := rangeChart_typed (Cr.amb t) (Cr.emb t) (Cr.ambTyped t)
  codeAlgebraic t := rangeChart_algebraic (Cr.ambAlgebraic t) (Cr.embAlgebraic t)
  codeWire t := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeWire (Cr.proj_copy t)
  unit t := by
    have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeOut (Cr.ambIso t)
      (Cr.unitMem t) (Cr.proj_copy t)
    rwa [Cr.unitEq t] at h
  mul t := by
    have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_compress
      (orderedProductChart_isometry _ _ (Cr.ambIso t) (Cr.ambIso t)) (Cr.ambIso t)
      ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeProj_parallel (Cr.proj_copy t)
        (Cr.proj_copy t))
      (Cr.mulMem t) (Cr.proj_copy t)
    rwa [Cr.mulEq t, orderedProductChart_mul_kronecker] at h
  cross s t := by
    have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_compress
      (orderedProductChart_isometry _ _ (Cr.ambIso s) (Cr.ambIso t))
      (orderedProductChart_isometry _ _ (Cr.ambIso t) (Cr.ambIso s))
      ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeProj_parallel (Cr.proj_copy s)
        (Cr.proj_copy t))
      (Cr.crossMem s t)
      ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeProj_parallel (Cr.proj_copy t)
        (Cr.proj_copy s))
    rwa [Cr.crossEq s t, orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker] at h
  pass a t := if ha : Charged.IsKeptD period a then Cr.copyPass_mem C positive a ha t else passRest a ha t

/-- **A placement is a placement by ranges**: every code on its own word, the identity as its isometry, the structure
maps and the passages as their own compressions. -/
def ofPlacement (Pc : ChargedCodePlacement D period G V W) :
    CodeRanges D period G.toFrob (fun m => (V m).toFrob) (fun m => (W m).toFrob) where
  amb := Pc.codeWord
  I := G.X
  ambChart := Pc.codeChart
  ambIso := Pc.codeIso
  ambTyped := Pc.codeTyped
  ambAlgebraic := Pc.codeAlgebraic
  ambWire := Pc.codeWire
  emb t := (1 : Matrix (G.X t) (G.X t) ℂ)
  embIso t := by
    have h : (1 : Matrix (G.X t) (G.X t) ℂ)ᴴ * (1 : Matrix (G.X t) (G.X t) ℂ) = 1 := by
      rw [Matrix.conjTranspose_one, Matrix.one_mul]
    exact h
  embAlgebraic _ := SymPlGH.AlgEntries.one
  proj t := by
    have h : (1 : Matrix (G.X t) (G.X t) ℂ) * (1 : Matrix (G.X t) (G.X t) ℂ) * (1 : Matrix (G.X t) (G.X t) ℂ)ᴴ ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank (shores (Pc.codeWord t))
          (shores (Pc.codeWord t)) (currents (Pc.codeWord t)) (currents (Pc.codeWord t)) (Pc.codeChart t)
          (Pc.codeChart t) := by
      rw [Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
      exact Pc.codeWire t
    exact h
  unitW t := unitColumn (G.X t)
  unitMem := Pc.unit
  unitEq t := by
    have h : (1 : Matrix (G.X t) (G.X t) ℂ)ᴴ * unitColumn (G.X t) = unitColumn (G.X t) := by
      rw [Matrix.conjTranspose_one, Matrix.one_mul]
    exact h
  mulW t := copyProduct (G.X t)
  mulMem := Pc.mul
  mulEq t := by
    have h : (1 : Matrix (G.X t) (G.X t) ℂ)ᴴ * copyProduct (G.X t) *
        ((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ (1 : Matrix (G.X t) (G.X t) ℂ)) = copyProduct (G.X t) := by
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.mul_one]
    exact h
  crossW := G.cross
  crossMem := Pc.cross
  crossEq s t := by
    have h : ((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ (1 : Matrix (G.X s) (G.X s) ℂ))ᴴ * G.cross s t *
        ((1 : Matrix (G.X s) (G.X s) ℂ) ⊗ₖ (1 : Matrix (G.X t) (G.X t) ℂ)) = G.cross s t := by
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
    exact h
  passW a _ t := (chargedDCarrier period V W a).pass t
  passMem a _ := Pc.pass a
  passEq a _ t := by
    have h : ((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ (1 : Matrix (G.X t) (G.X t) ℂ))ᴴ *
        (chargedDCarrier period V W a).pass t * ((1 : Matrix (G.X t) (G.X t) ℂ) ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) =
        (chargedDCarrier period V W a).pass t := by
      rw [Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
        Matrix.mul_one]
    rw [chargedSel_toFrob_pass]
    exact h

end Copy

end CodeRanges

/-! ## Words of charged letters -/

section ChargedWords

open scoped Notation.Lp Notation.cw Notation.cwi

variable (D period) in
/-- **The chart of a word of charged letters**: the pin chart of its typed word, on the coordinates of the word. -/
abbrev chargedWordChart (w : List (Fin (Charged.dLetters period))) :
    Matrix (Fin (len (cw w)) → Fin q ⊕ Fin q) (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ :=
  (wordPinChart (cw w)).submatrix id (cwi w).symm

/-- The chart of a word of charged letters is an isometry. -/
theorem chargedWordChart_iso (w : List (Fin (Charged.dLetters period))) :
    (chargedWordChart D period w)ᴴ * chargedWordChart D period w = 1 :=
  SymPlGH.Record.Direct.isometry_submatrix _ _ (wordPinChart_iso _)

/-- The chart of a word of charged letters vanishes off the typed tuples. -/
theorem chargedWordChart_typed (w : List (Fin (Charged.dLetters period))) :
    ∀ z, ¬ (∀ j, shoreSide (z j) = shores (cw w) j) → ∀ x, chargedWordChart D period w z x = 0 :=
  fun z hz _ => wordPinChart_typed _ z hz _

/-- The pin chart of a typed word has entries `0` and `1`. -/
theorem wordPinChart_algebraic {R : ResiduePalette P} :
    ∀ (W : Word (Letter R)) z x, IsAlgebraic ℚ (wordPinChart W z x)
  | .empty, _, _ => isAlgebraic_one
  | .letter a, z, x => SymPlGH.Record.Direct.physicalPinChart_algebraic (shorePinEmbedding a.1) z x
  | .tensor X Y, z, x => orderedProductChart_algebraic (wordPinChart_algebraic X) (wordPinChart_algebraic Y) z x

/-- The chart of a word of charged letters has algebraic entries. -/
theorem chargedWordChart_algebraic (w : List (Fin (Charged.dLetters period))) :
    ∀ z x, IsAlgebraic ℚ (chargedWordChart D period w z x) :=
  fun z _ => wordPinChart_algebraic _ z _

/-- **The identity of a word of charged letters is a member at its chart.** -/
theorem chargedWordChart_wire (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (w : List (Fin (Charged.dLetters period))) :
    (1 : Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
      (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ) ∈
      (Lp).currentCodeMapBank (shores (cw w)) (shores (cw w)) (currents (cw w)) (currents (cw w))
        (chargedWordChart D period w) (chargedWordChart D period w) :=
  one_mem_bank_pinChart (thetaData C positive) _ _

/-- **The passage of an object through a word of charged letters** from its passages through the letters
(Lemma 13.19: successive passages; the empty word is passed literally). -/
def listCable {K : Type} [Fintype K] [DecidableEq K]
    (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)),
      Matrix (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w × K)
        (K × WordIdx (fun _ : Fin (Charged.dLetters period) => q) w) ℂ
  | [] => coordinateCodeExchange (D := K) (X := Unit)
  | a :: w => successiveCarrierPassage (f a) (listCable f w)

/-- **The passage through a word of charged letters is a member** (Lemma 13.19), at the chart of the object and the
chart of the word, from members at its letters. -/
theorem listCable_mem {K : Type} [Fintype K] [DecidableEq K] {U : Word (Letter Lp)}
    {F : Matrix (Fin (len U) → Fin q ⊕ Fin q) K ℂ} (C : FramedCyclicPresentation D period) (positive : 0 < q)
    (fIso : Fᴴ * F = 1)
    (fWire : (1 : Matrix K K ℂ) ∈ (Lp).currentCodeMapBank (shores U) (shores U) (currents U) (currents U) F F)
    (f : Fin (Charged.dLetters period) → Matrix (Fin q × K) (K × Fin q) ℂ) :
    ∀ w : List (Fin (Charged.dLetters period)),
      (∀ a ∈ w, f a ∈ (Lp).currentCodeMapBank (Fin.append (shores U) (shores (chargedLetterWord D period a)))
        (Fin.append (shores (chargedLetterWord D period a)) (shores U))
        (Fin.append (currents U) (currents (chargedLetterWord D period a)))
        (Fin.append (currents (chargedLetterWord D period a)) (currents U))
        (orderedProductChart F (wordPinChart (chargedLetterWord D period a)))
        (orderedProductChart (wordPinChart (chargedLetterWord D period a)) F)) →
      listCable f w ∈ (Lp).currentCodeMapBank (Fin.append (shores U) (shores (cw w)))
        (Fin.append (shores (cw w)) (shores U)) (Fin.append (currents U) (currents (cw w)))
        (Fin.append (currents (cw w)) (currents U))
        (orderedProductChart F (chargedWordChart D period w)) (orderedProductChart (chargedWordChart D period w) F)
  | [], _ => by
    have e : listCable f ([] : List (Fin (Charged.dLetters period))) =
        (1 : Matrix K K ℂ).submatrix (Equiv.punitProd _) (Equiv.prodPUnit _) := by
      ext ⟨⟨⟩, x'⟩ ⟨x, ⟨⟩⟩
      change (1 : Matrix (K × Unit) (K × Unit) ℂ) (x', ()) (x, ()) = (1 : Matrix K K ℂ) x' x
      simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
    rw [e]
    refine (Lp).currentCodeMapBank_recastCuts fWire rfl (Nat.zero_add _)
      (Fin.append_right_nil _ _ rfl).symm (Fin.append_left_nil _ _ rfl).symm (Fin.append_right_nil _ _ rfl).symm
      (Fin.append_left_nil _ _ rfl).symm (Equiv.prodPUnit _) (Equiv.punitProd _) ?_ ?_
    · ext z ⟨x, ⟨⟩⟩
      change F (z ∘ Fin.cast _) x = F (fun i => z (Fin.castAdd 0 i)) x * 1
      rw [mul_one]
      rfl
    · ext z ⟨⟨⟩, x⟩
      change F (z ∘ Fin.cast _) x = 1 * F (fun i => z (Fin.natAdd 0 i)) x
      rw [one_mul]
      exact congrArg (fun z' => F z' x) (funext fun i => congrArg z (Fin.ext (Nat.zero_add _).symm))
  | a :: w, h => by
    have first := h a List.mem_cons_self
    have second := listCable_mem C positive fIso fWire f w fun b hb => h b (List.mem_cons_of_mem a hb)
    have hm := (Lp).currentCodeMapBank_successiveCarrierPassage fIso (CodeRanges.letter_iso a)
      (chargedWordChart_iso w) first second (CodeRanges.letter_wire C positive a) (chargedWordChart_wire C positive w)
    refine (Lp).currentCodeMapBank_recastCuts hm rfl rfl ?_ ?_ ?_ ?_ (Equiv.refl _) (Equiv.refl _) ?_ ?_
    · exact (congrArg (Fin.append (shores U)) (shores_tensor _ _)).symm
    · exact (congrArg (fun f => Fin.append f (shores U)) (shores_tensor _ _)).symm
    · exact (congrArg (Fin.append (currents U)) (currents_tensor _ _)).symm
    · exact (congrArg (fun f => Fin.append f (currents U)) (currents_tensor _ _)).symm
    · ext z ⟨x, ⟨y₁, y₂⟩⟩
      rfl
    · ext z ⟨⟨y₁, y₂⟩, x⟩
      rfl

end ChargedWords

/-! ## The new codes of the verification component placed by ranges -/

variable {S : ChargedSupportInputs D period pair}
  {X : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ X.palette.rightOrder}

/-- **The placement of the new codes by ranges** (Lemmas 15.16 and 15.17): the new codes placed by
ranges of member projections, with their passages through the letters of the other charges as members, the passages of
the outer codes through the new codes compressions of members between the class charts and the ambient words, the
source identification of the new codes, and the comparison code `J` of each fused letter with its actual reader. -/
def NewCodes.Placement.ofRanges {N : NewCodes S}
    (Cr : CodeRanges D period N.G.toFrob (fun m => (N.passV m).toFrob) (fun m => (N.passW m).toFrob))
    (pts : ∀ t, N.G.X t) (xfer : FineToLocal D period X hl hr) (C : FramedCyclicPresentation D period)
    (positive : 0 < q)
    (passRest : ∀ (a : Fin (Charged.dLetters period)), ¬ Charged.IsKeptD period a → ∀ t,
      (chargedDCarrier period N.passV N.passW a).pass t ∈
        (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
        (Fin.append (shores (Cr.amb t)) (shores (chargedLetterWord D period a)))
        (Fin.append (shores (chargedLetterWord D period a)) (shores (Cr.amb t)))
        (Fin.append (currents (Cr.amb t)) (currents (chargedLetterWord D period a)))
        (Fin.append (currents (chargedLetterWord D period a)) (currents (Cr.amb t)))
        (orderedProductChart (Cr.codeChart t) (wordPinChart (chargedLetterWord D period a)))
        (orderedProductChart (wordPinChart (chargedLetterWord D period a)) (Cr.codeChart t)))
    (mixW : ∀ s t, Matrix (Cr.I t × S.outer.X s) (S.outer.X s × Cr.I t) ℂ)
    (mixMem : ∀ s t, mixW s t ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (Fin.append (shores (outerCodeWord D period s)) (shores (Cr.amb t)))
      (Fin.append (shores (Cr.amb t)) (shores (outerCodeWord D period s)))
      (Fin.append (currents (outerCodeWord D period s)) (currents (Cr.amb t)))
      (Fin.append (currents (Cr.amb t)) (currents (outerCodeWord D period s)))
      (orderedProductChart (outerCodeChart S.charts s) (Cr.ambChart t))
      (orderedProductChart (Cr.ambChart t) (outerCodeChart S.charts s)))
    (mixEq : ∀ s t, (Cr.emb t ⊗ₖ (1 : Matrix (S.outer.X s) (S.outer.X s) ℂ))ᴴ * mixW s t *
      ((1 : Matrix (S.outer.X s) (S.outer.X s) ℂ) ⊗ₖ Cr.emb t) = N.mixed.mix s t)
    (source : Carrier.Hom (N.passV 1) (N.passW 1) (core D.presentation))
    (jsrt : Fin 2 → N.τ) (jreader : ∀ j, N.family.Reader (pairCarrier period N.V' N.W' j) (Sum.inr (jsrt j)))
    (jalgebraic : ∀ j x u v, IsAlgebraic ℚ ((jreader j).proj x u v))
    (jactual : ∀ j, (fun (cy : N.G.X (jsrt j) × WordIdx (fun _ : Fin (Charged.dLetters period) => q)
      (chargedPair period j)) y => (jreader j).proj cy.1 cy.2 y) ∈
      (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (chargeWord (FramedCyclicPresentation.localPalette D period) period (localPalette_leftOrder_dvd D period)
        (localPalette_rightOrder_dvd D period) (chargedPair period j)))
      (Fin.append (shores (Cr.amb (jsrt j))) (shores (chargeWord (FramedCyclicPresentation.localPalette D period)
        period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (currents (chargeWord (FramedCyclicPresentation.localPalette D period) period
        (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j)))
      (Fin.append (currents (Cr.amb (jsrt j))) (currents (chargeWord (FramedCyclicPresentation.localPalette D period)
        period (localPalette_leftOrder_dvd D period) (localPalette_rightOrder_dvd D period) (chargedPair period j))))
      (pairPinChart D period j) (orderedProductChart (Cr.codeChart (jsrt j)) (pairPinChart D period j))) :
    N.Placement where
  toChargedCodePlacement := Cr.toPlacement pts C positive passRest
  mix s t := by
    have h := (FramedCyclicPresentation.localPalette D period).currentCodeMapBank_compress
      (orderedProductChart_isometry _ _ (outerCodeChart_iso S.charts s) (Cr.ambIso t))
      (orderedProductChart_isometry _ _ (Cr.ambIso t) (outerCodeChart_iso S.charts s))
      ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeProj_oneLeft
        (outerCode_wire xfer S.charts s) (Cr.proj_copy t))
      (mixMem s t)
      ((FramedCyclicPresentation.localPalette D period).currentCodeMapBank_rangeProj_oneRight (Cr.proj_copy t)
        (outerCode_wire xfer S.charts s))
    rw [orderedProductChart_mul_kronecker, orderedProductChart_mul_kronecker, Matrix.mul_one] at h
    rw [← mixEq s t]
    exact h
  source := source
  jsrt := jsrt
  jreader := jreader
  jalgebraic := jalgebraic
  jactual := jactual

end SymPlGH.Evaluation.Odd.Record
