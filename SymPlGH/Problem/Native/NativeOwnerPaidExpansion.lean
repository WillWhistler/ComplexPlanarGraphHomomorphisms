module

public import SymPlGH.Problem.Native.NativeBankPayments
public import SymPlGH.Core.Native.NativeBankedOwner
/-!
# The marked expansion of owner slots

The recipes certify the maps already selected by the native owner
operations. The order of the four child slots, every intermediate
current label, and the original field payment are retained.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH CategoryTheory MonoidalCategory SymPlGH.TwoSorted.MarkedOwnerCut
open SymPlGH.NativeOwner

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {embed : P.field.K →+* ℂ}

local notation "E" => MarkedOwnerCut.Category R embed

namespace MarkedOwnerCut

/-- A measured object whose occupied identity has a literal payment. -/
structure PaidObject (A : E) extends MeasuredCut A where
  identity : PaidMap toMeasuredCut toMeasuredCut (𝟙 A)

namespace PaidObject

variable {A B C : MarkedOwnerCut.Category R embed}

/-- The empty paid object. -/
abbrev empty : PaidObject (𝟙_ E) := ⟨MeasuredCut.empty,PaidMap.empty⟩

/-- The tensor product of paid objects. -/
abbrev tensor (a : PaidObject (R := R) (embed := embed) A) (b : PaidObject B) : PaidObject (A ⊗ B) :=
  ⟨a.toMeasuredCut.tensor b.toMeasuredCut, by
    simpa only [id_tensorHom_id] using a.identity.tensor b.identity⟩

/-- Paid maps between paid objects. -/
abbrev Pay (a : PaidObject (R := R) (embed := embed) A) (b : PaidObject B) (f : A ⟶ B) :=
  PaidMap a.toMeasuredCut b.toMeasuredCut f

/-- The associator, as a paid map. -/
abbrev assoc (a : PaidObject (R := R) (embed := embed) A) (b : PaidObject B) (c : PaidObject C) :
    (a.tensor b |>.tensor c).Pay (a.tensor (b.tensor c)) (α_ A B C).hom :=
  PaidMap.assoc _ _ _ a.identity b.identity c.identity

/-- The inverse associator, as a paid map. -/
abbrev assocInv (a : PaidObject (R := R) (embed := embed) A) (b : PaidObject B) (c : PaidObject C) :
    (a.tensor (b.tensor c)).Pay (a.tensor b |>.tensor c) (α_ A B C).inv :=
  PaidMap.assocInv _ _ _ a.identity b.identity c.identity

/-- The left unitor, as a paid map. -/
abbrev leftUnit (a : PaidObject (R := R) (embed := embed) A) : (empty.tensor a).Pay a (λ_ A).hom :=
  PaidMap.leftUnit _ a.identity

/-- The inverse left unitor, as a paid map. -/
abbrev leftUnitInv (a : PaidObject (R := R) (embed := embed) A) : a.Pay (empty.tensor a) (λ_ A).inv :=
  PaidMap.leftUnitInv _ a.identity

/-- The right unitor, as a paid map. -/
abbrev rightUnit (a : PaidObject (R := R) (embed := embed) A) : (a.tensor empty).Pay a (ρ_ A).hom :=
  PaidMap.rightUnit _ a.identity

/-- The inverse right unitor, as a paid map. -/
abbrev rightUnitInv (a : PaidObject (R := R) (embed := embed) A) : a.Pay (a.tensor empty) (ρ_ A).inv :=
  PaidMap.rightUnitInv _ a.identity

end PaidObject
end MarkedOwnerCut

variable {host : Bool → MarkedOwnerCut.Category R embed} {Right Left : Type*}

/-- Literal payments of the three rows of one fixed two-shore bank. -/
structure PaidBankRows (B : CurrentBanks host Right Left) where
  rightObject : ∀ a, PaidObject (R := R) (embed := embed) (B.right a).carrier
  leftObject : ∀ a, PaidObject (R := R) (embed := embed) (B.left a).carrier
  rightProduct : ∀ a b, (rightObject (B.rightProduct a b).1).Pay
    ((rightObject a).tensor (rightObject b)) (B.rightProduct a b).2.hom
  leftProduct : ∀ a b, (leftObject (B.leftProduct a b).1).Pay
    ((leftObject a).tensor (leftObject b)) (B.leftProduct a b).2.hom
  interchange : ∀ a b,
    ((rightObject (B.interchange a b).1.1).tensor (leftObject (B.interchange a b).1.2)).Pay
      ((leftObject a).tensor (rightObject b)) (B.interchange a b).2.hom

namespace PaidBankRows

variable {B : CurrentBanks host Right Left} (D : PaidBankRows B)

def slotObject {Index : Type*} {bank : Index → CurrentEntry host}
    (object : ∀ a, PaidObject (bank a).carrier) : (a : Option Index) → PaidObject (currentSlot bank a).carrier
  | none => PaidObject.empty
  | some a => object a

/-- The right slot object. -/
abbrev rightSlot (a : Option Right) := slotObject D.rightObject a
/-- The left slot object. -/
abbrev leftSlot (a : Option Left) := slotObject D.leftObject a

/-- In normalized order the right slot precedes the left slot. -/
abbrev packed (a : Option Right × Option Left) : PaidObject (B.packed a).carrier :=
  (D.rightSlot a.1).tensor (D.leftSlot a.2)

def joinSlots {Index : Type*} {bank : Index → CurrentEntry host}
    (object : ∀ a, PaidObject (bank a).carrier)
    (product : ∀ a b, Σ i, CurrentEntry.Map (bank i) ((bank a).cat (bank b)))
    (pay : ∀ a b, (object (product a b).1).Pay ((object a).tensor (object b)) (product a b).2.hom)
    (a b : Option Index) :
    let j := CurrentBanks.joinSlots bank product a b
    (slotObject object j.1).Pay ((slotObject object a).tensor (slotObject object b)) j.2.hom := by
  cases a with
  | none => exact (slotObject object b).leftUnitInv
  | some a =>
    cases b with
    | none => exact (object a).rightUnitInv
    | some b => exact pay a b

def interchangeSlots (a : Option Left) (b : Option Right) :
    let j := B.interchangeSlots a b
    (D.packed j.1).Pay ((D.leftSlot a).tensor (D.rightSlot b)) j.2.hom := by
  cases a with
  | none => exact (D.rightSlot b).rightUnit.comp (D.rightSlot b).leftUnitInv
  | some a =>
    cases b with
    | none => exact (D.leftObject a).leftUnit.comp (D.leftObject a).rightUnitInv
    | some b => exact D.interchange a b

def prependRight (a : Option Right) (i : Option Right × Option Left) :
    let j := B.prependRight a i
    (D.packed j.1).Pay ((D.rightSlot a).tensor (D.packed i)) j.2.hom :=
  let product := joinSlots D.rightObject B.rightProduct D.rightProduct a i.1
  (product.tensor (D.leftSlot i.2).identity).comp
    ((D.rightSlot a).assoc (D.rightSlot i.1) (D.leftSlot i.2))

def prependLeft (a : Option Left) (i : Option Right × Option Left) :
    let j := B.prependLeft a i
    (D.packed j.1).Pay ((D.leftSlot a).tensor (D.packed i)) j.2.hom :=
  let x := B.interchangeSlots a i.1
  let product := joinSlots D.leftObject B.leftProduct D.leftProduct x.1.2 i.2
  let newRight := D.rightSlot x.1.1
  let newLeft := D.leftSlot x.1.2
  let tailLeft := D.leftSlot i.2
  (newRight.identity.tensor product).comp
    ((newRight.assocInv newLeft tailLeft).comp
      (((D.interchangeSlots a i.1).tensor tailLeft.identity).comp
        ((D.leftSlot a).assoc (D.rightSlot i.1) tailLeft)))

/-- Each output slot uses its original shore, and the order is the roster order. -/
def rosterObject : (slots : List (Option Right ⊕ Option Left)) → PaidObject (B.rosterEntry slots).carrier
  | [] => PaidObject.empty
  | .inl a :: tail => (D.rightSlot a).tensor (rosterObject tail)
  | .inr a :: tail => (D.leftSlot a).tensor (rosterObject tail)

/-- Certify the literal marked expansion to the given ordered roster. -/
def expandRoster : (slots : List (Option Right ⊕ Option Left)) →
    let e := B.expandRoster slots
    (D.packed e.1).Pay (D.rosterObject slots) e.2.hom
  | [] => PaidObject.empty.leftUnit
  | .inl a :: tail =>
    (D.prependRight a (B.expandRoster tail).1).comp
      ((D.rightSlot a).identity.tensor (expandRoster tail))
  | .inr a :: tail =>
    (D.prependLeft a (B.expandRoster tail).1).comp
      ((D.leftSlot a).identity.tensor (expandRoster tail))

/-- Certify the fixed four-slot row used by both owner operations. -/
def expandChildren (first second : Option Right × Option Left) :
    let e := B.expandChildren first second
    (D.packed e.1).Pay ((D.packed first).tensor (D.packed second)) e.2.hom :=
  let a := D.rightSlot first.1
  let b := D.leftSlot first.2
  let c := D.rightSlot second.1
  let d := D.leftSlot second.2
  let dropUnit := a.identity.tensor (b.identity.tensor (c.identity.tensor d.rightUnit))
  (D.expandRoster [.inl first.1,.inr first.2,.inl second.1,.inr second.2]).comp
    (dropUnit.comp (a.assocInv b (c.tensor d)))

end PaidBankRows

open SymPlGH.TwoSorted.NativeBankShoreData

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {leftColour rightColour : I ↪ (Fin l ⊕ Fin r)}
  {L : NativeUniformCodeModel R false leftColour embed} {N : NativeUniformCodeModel R true rightColour embed}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData N)
  (source : PlacedCheckerboardSource R false true leftColour rightColour embed)

local notation "B" => placedCurrentBanks DL DR source
local notation "sourceR" => PlacedCheckerboardSource.mirrorSource source DL.control

/-- Attach the checked original placements to the same rows selected by
the owner bank. -/
def placedPaidBankRows : PaidBankRows B where
  rightObject a := ⟨DR.labelCut a,DR.paidLabelIdentity a⟩
  leftObject a := ⟨DL.labelCut a,DL.paidLabelIdentity a⟩
  rightProduct a b :=
    let ex := right_bankProductRow DL DR source a b
    DR.paidProduct a b sourceR sourceR sourceR (Classical.choose ex)
      (Classical.choose (Classical.choose_spec ex)).hom
      (Classical.choose_spec (Classical.choose_spec ex))
  leftProduct a b :=
    let ex := left_bankProductRow DL DR source a b
    DL.paidProduct a b source source source (Classical.choose ex)
      (Classical.choose (Classical.choose_spec ex)).hom
      (Classical.choose_spec (Classical.choose_spec ex))
  interchange a b :=
    let ex := bank_interchange_row DL DR source a b
    paidBankInterchange DL DR a b source (Classical.choose ex)
      (Classical.choose (Classical.choose_spec ex)).hom
      (Classical.choose_spec (Classical.choose_spec ex))

section Owner

open PhysicalPassage

variable {U V W X Y : MarkedOwnerCut.Category R embed}
  {u : Passages (bankHost DL DR) U} {v : Passages (bankHost DL DR) V}
  {w : Passages (bankHost DL DR) W} {x : Passages (bankHost DL DR) X}
  {y : Passages (bankHost DL DR) Y}

local notation "paid" => placedPaidBankRows DL DR source

end Owner

end SymPlGH.TwoSorted
