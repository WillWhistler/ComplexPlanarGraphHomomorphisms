module

public import SymPlGH.Problem.Native.NativeAnchorTensorRoutes

/-!
# Compile typed anchor identifications from the native menu

An address selects an original occurrence of one sort. A whole
route reads those occurrences through the actual COPYs, counits
and adjacent exchanges. Each output keeps its requested sort
and order, including repeated variables.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.TwoSorted.MarkedAnchorChart

namespace AnchorWord

variable {LabelSort : Type}

/-- A physical label occurrence of a specified sort in a grouped
word. -/
inductive Address (sort : LabelSort) : AnchorWord LabelSort → Type where
  | here : Address sort (.atom sort)
  | left {a b} : Address sort a → Address sort (.pair a b)
  | right {a b} : Address sort b → Address sort (.pair a b)

variable {Label : LabelSort → Type}

/-- The label at an address of an anchor word. -/
def Address.label {sort : LabelSort} {w : AnchorWord LabelSort} (address : Address sort w) :
    w.Labels Label → Label sort :=
  match address with
  | .here => id
  | .left i => fun u => i.label u.1
  | .right i => fun u => i.label u.2

end AnchorWord

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {LabelSort : Type} {Label : LabelSort → Type}
variable (atom : ∀ s, MarkedAnchorChart R (Label s))

/-- Only the marked coupons for individual sorts and ordered
pairs of sorts are supplied. -/
structure MarkedAnchorMenu where
  identity : ∀ s, MarkedAnchorRoute (atom s) (atom s) id
  copy : ∀ s, MarkedAnchorRoute (atom s) ((atom s).pair (atom s)) (fun x => (x,x))
  counit : ∀ s, MarkedAnchorRoute (atom s) (MarkedAnchorChart.empty (R := R)) (fun _ => ())
  exchange : ∀ s t, MarkedAnchorRoute ((atom s).pair (atom t)) ((atom t).pair (atom s)) Prod.swap

namespace MarkedAnchorMenu

variable {atom} (menu : MarkedAnchorMenu atom)

local notation "W[" w "]" => MarkedAnchorChart.word atom w

/-- The identity route of an anchor word. -/
def identityWord : (w : AnchorWord LabelSort) → MarkedAnchorRoute W[w] W[w] id
  | .empty => MarkedAnchorRoute.empty
  | .atom s => menu.identity s
  | .pair a b => (identityWord a).parallel (identityWord b)

def changeRoute {A B : Type} {a : MarkedAnchorChart R A} {b : MarkedAnchorChart R B}
    {f g : A → B} (F : MarkedAnchorRoute a b f) (same : f = g) : MarkedAnchorRoute a b g := same ▸ F

/-- Cable a mixed exchange through both marked words. The
construction recursively uses the actual adjacent exchanges. -/
def exchangeWords (a b : AnchorWord LabelSort) :
    MarkedAnchorRoute W[.pair a b] W[.pair b a] Prod.swap := by
  induction a generalizing b with
  | empty =>
    let I := menu.identityWord b
    refine changeRoute ((MarkedAnchorRoute.removeLeftUnit I).series (MarkedAnchorRoute.insertRightUnit I)) ?_
    funext x
    cases x.1
    rfl
  | atom s =>
    induction b with
    | empty =>
      let I := menu.identity s
      refine changeRoute ((MarkedAnchorRoute.removeRightUnit I).series (MarkedAnchorRoute.insertLeftUnit I)) ?_
      funext x
      cases x.2
      rfl
    | atom t => exact menu.exchange s t
    | pair b c first second =>
      exact MarkedAnchorRoute.passRightPair (menu.identity s) (menu.identityWord b) (menu.identityWord c) first second
  | pair left right moveLeft moveRight =>
    exact MarkedAnchorRoute.passLeftPair (menu.identityWord left) (menu.identityWord right) (menu.identityWord b)
      (moveLeft b) (moveRight b)

/-- COPY every typed position and group its original copies in
the same order as the original word. -/
def copyWord : (w : AnchorWord LabelSort) → MarkedAnchorRoute W[w] W[.pair w w] (fun x => (x,x))
  | .empty => by
    refine changeRoute (MarkedAnchorRoute.insertRightUnit (MarkedAnchorRoute.empty (R := R))) ?_
    funext x
    cases x
    rfl
  | .atom s => menu.copy s
  | .pair a b => MarkedAnchorRoute.pairCopy (menu.identityWord a) (menu.identityWord b) (menu.exchangeWords a b)
    (copyWord a) (copyWord b)

end MarkedAnchorMenu
end SymPlGH.TwoSorted
