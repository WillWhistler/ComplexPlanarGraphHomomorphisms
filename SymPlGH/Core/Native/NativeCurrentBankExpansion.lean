module

public import SymPlGH.Core.Native.NativeCurrentVacuum

/-!
# Ordered expansion of the two current banks

An adjacent interchange supplies its actual output labels. A product
entry for one shore supplies the adjoint of the current coisometry.
Insertion in the normalized suffix then gives an expansion in the
original input order.
-/

@[expose] public section

namespace SymPlGH.NativeOwner

open CategoryTheory MonoidalCategory
open CurrentEntry (Map)

variable {C : Type*} [Category* C] [MonoidalCategory C] {host : Bool → C}

/-- One shore may be empty. Its empty slot is the tensor unit. -/
def currentSlot {I : Type*} (bank : I → CurrentEntry host) : Option I → CurrentEntry host
  | none => CurrentEntry.empty host
  | some i => bank i

/-- The fixed native product and transport rows used by the bank expansion. -/
structure CurrentBanks (host : Bool → C) (R L : Type*) where
  right : R → CurrentEntry host
  left : L → CurrentEntry host
  rightProduct : ∀ a b, Σ p, Map (right p) ((right a).cat (right b))
  leftProduct : ∀ a b, Σ p, Map (left p) ((left a).cat (left b))
  interchange : ∀ a b, Σ p : R × L, Map ((right p.1).cat (left p.2)) ((left a).cat (right b))

namespace CurrentBanks

variable {R L : Type*} (B : CurrentBanks host R L)

/-- A normalized owner has its right slot before its left slot. -/
def packed (i : Option R × Option L) : CurrentEntry host :=
  (currentSlot B.right i.1).cat (currentSlot B.left i.2)

/-- A same-shore product row, with the empty slots implemented by unitors. -/
def joinSlots {I : Type*} (bank : I → CurrentEntry host)
    (product : ∀ a b, Σ c, Map (bank c) ((bank a).cat (bank b))) :
    (a b : Option I) → Σ c, Map (currentSlot bank c) ((currentSlot bank a).cat (currentSlot bank b))
  | none, b => ⟨b, Map.leftUnitInv (currentSlot bank b)⟩
  | some a, none => ⟨some a, Map.rightUnitInv (bank a)⟩
  | some a, some b => let p := product a b; ⟨some p.1, p.2⟩

/-- An opposite-shore row, preserving the occupied order when a slot is empty. -/
def interchangeSlots :
    (a : Option L) → (b : Option R) → Σ i, Map (B.packed i)
      ((currentSlot B.left a).cat (currentSlot B.right b))
  | none, b => ⟨(b, none),
      (Map.rightUnit (currentSlot B.right b)).comp (Map.leftUnitInv (currentSlot B.right b))⟩
  | some a, none => ⟨(none, some a),
      (Map.leftUnit (B.left a)).comp (Map.rightUnitInv (B.left a))⟩
  | some a, some b => let p := B.interchange a b; ⟨(some p.1.1, some p.1.2), p.2⟩

/-- Prepend a right slot, using one same-shore row. -/
def prependRight (a : Option R) (i : Option R × Option L) :
    Σ j, Map (B.packed j) ((currentSlot B.right a).cat (B.packed i)) :=
  let m := joinSlots B.right B.rightProduct a i.1
  let rightFirst := currentSlot B.right a
  let rightTail := currentSlot B.right i.1
  let leftTail := currentSlot B.left i.2
  ⟨(m.1, i.2), (m.2.tensor (Map.id leftTail)).comp (Map.assoc rightFirst rightTail leftTail)⟩

/-- Prepend a left slot, using interchange followed by a same-shore row. -/
def prependLeft (a : Option L) (i : Option R × Option L) :
    Σ j, Map (B.packed j) ((currentSlot B.left a).cat (B.packed i)) :=
  let x := B.interchangeSlots a i.1
  let m := joinSlots B.left B.leftProduct x.1.2 i.2
  let rightNew := currentSlot B.right x.1.1
  let leftNew := currentSlot B.left x.1.2
  let leftTail := currentSlot B.left i.2
  let leftFirst := currentSlot B.left a
  let rightTail := currentSlot B.right i.1
  ⟨(x.1.1, m.1), ((Map.id rightNew).tensor m.2).comp
    ((Map.assocInv rightNew leftNew leftTail).comp
      ((x.2.tensor (Map.id leftTail)).comp (Map.assoc leftFirst rightTail leftTail)))⟩

/-- The tensor word on the original slots, keeping their order. -/
def rosterEntry : List (Option R ⊕ Option L) → CurrentEntry host
  | [] => CurrentEntry.empty host
  | .inl a :: tail => (currentSlot B.right a).cat (rosterEntry tail)
  | .inr a :: tail => (currentSlot B.left a).cat (rosterEntry tail)

/-- Expand the two normalized slots back to the exact original
roster. Its certificate gives both passage equations and
the identity on the marked vacuum. -/
def expandRoster : (slots : List (Option R ⊕ Option L)) →
    Σ j, Map (B.packed j) (B.rosterEntry slots)
  | [] => ⟨(none, none), Map.leftUnit (CurrentEntry.empty host)⟩
  | .inl a :: tail =>
    let t := expandRoster tail
    let h := B.prependRight a t.1
    ⟨h.1, h.2.comp ((Map.id (currentSlot B.right a)).tensor t.2)⟩
  | .inr a :: tail =>
    let t := expandRoster tail
    let h := B.prependLeft a t.1
    ⟨h.1, h.2.comp ((Map.id (currentSlot B.left a)).tensor t.2)⟩

/-- The four-slot shape used by the tensor and composition body
constructors. The target is grouped by children. -/
def expandChildren (first second : Option R × Option L) :
    Σ j, Map (B.packed j) ((B.packed first).cat (B.packed second)) :=
  let expand := B.expandRoster [.inl first.1, .inr first.2, .inl second.1, .inr second.2]
  let a := currentSlot B.right first.1
  let b := currentSlot B.left first.2
  let c := currentSlot B.right second.1
  let d := currentSlot B.left second.2
  let dropUnit := (Map.id a).tensor ((Map.id b).tensor ((Map.id c).tensor (Map.rightUnit d)))
  ⟨expand.1, expand.2.comp (dropUnit.comp (Map.assocInv a b (c.cat d)))⟩

end CurrentBanks
end SymPlGH.NativeOwner
