module

public import SymPlGH.Problem.Native.NativeAnchorWord

/-!
# Ordered routing through several typed anchor words

The empty anchor has no physical ports. A crossing through a pair
uses two adjacent crossings and the original identities on the
remaining intervals. All these compositions keep their exact scales.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedAnchorRoute

open SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
variable {A B C D : Type} {a : MarkedAnchorChart R A} {b : MarkedAnchorChart R B}
  {c : MarkedAnchorChart R C} {d : MarkedAnchorChart R D}

local notation "K" => P.field.K
local notation "Empty" => MarkedAnchorChart.empty (R := R)
local notation "Colour" => Fin l ⊕ Fin r

/-- A change in the grouping of the target keeps the original
operator and field scale. -/
def recastTarget {f : A → B} {g : B → C} (F : MarkedAnchorRoute a b f)
    (h : c.width = b.width) (side : b.side ∘ Fin.cast h = c.side)
    (current : b.current ∘ Fin.cast h = c.current)
    (state : ∀ x, (fun pins => b.state x (pins ∘ Fin.cast h.symm)) = c.state (g x)) :
    MarkedAnchorRoute a c (g ∘ f) where
  placed := F.placed.recastArityWords rfl h rfl side rfl current
  scale := F.scale
  read x := by
    funext pins
    rw [act_recastArityWords]
    change F.placed.act (a.state x) (pins ∘ Fin.cast h.symm) =
      ((F.scale : K) • c.state (g (f x))) pins
    rw [F.read]
    exact congrArg (fun row : PortState P c.width => ((F.scale : K) • row) pins) (state (f x))

theorem leftEmpty_state {n : ℕ} (state : PortState P n) (pins : Fin n → Colour) :
    appendState (1 : PortState P 0) state (pins ∘ Fin.cast (Nat.zero_add n)) = state pins := by
  rw [← Fin.elim0_append]
  simp only [appendState_at,Pi.one_apply,one_mul]

theorem rightEmpty_state {n : ℕ} (state : PortState P n) (pins : Fin n → Colour) :
    appendState state (1 : PortState P 0) (pins ∘ Fin.cast (Nat.add_zero n)) = state pins := by
  rw [← Fin.append_elim0]
  simp only [appendState_at,Pi.one_apply,mul_one]

/-- Remove a left empty factor. -/
def removeLeftUnit (F : MarkedAnchorRoute a a id) : MarkedAnchorRoute ((Empty).pair a) a Prod.snd :=
  F.recastSource (a' := (Empty).pair a) (readA := Prod.snd) (Nat.zero_add a.width)
    (Fin.elim0_append a.side).symm (Fin.elim0_append a.current).symm
    (fun x => funext (leftEmpty_state (a.state x.2)))

/-- Remove a right empty factor. -/
def removeRightUnit (F : MarkedAnchorRoute a a id) : MarkedAnchorRoute (a.pair Empty) a Prod.fst :=
  F.recastSource (a' := a.pair Empty) (readA := Prod.fst) (Nat.add_zero a.width)
    (Fin.append_elim0 a.side).symm (Fin.append_elim0 a.current).symm
    (fun x => funext (rightEmpty_state (a.state x.1)))

/-- Insert a left empty factor. -/
def insertLeftUnit (F : MarkedAnchorRoute a a id) : MarkedAnchorRoute a ((Empty).pair a) (fun x => ((),x)) :=
  F.recastTarget (c := (Empty).pair a) (g := fun x => ((),x)) (Nat.zero_add a.width)
    (Fin.elim0_append a.side).symm (Fin.elim0_append a.current).symm (by
      intro x
      funext pins
      exact (leftEmpty_state (a.state x) (pins ∘ Fin.cast (Nat.zero_add a.width).symm)).symm)

/-- Insert a right empty factor. -/
def insertRightUnit (F : MarkedAnchorRoute a a id) : MarkedAnchorRoute a (a.pair Empty) (fun x => (x,())) :=
  F.recastTarget (c := a.pair Empty) (g := fun x => (x,())) (Nat.add_zero a.width)
    (Fin.append_elim0 a.side).symm (Fin.append_elim0 a.current).symm (by
      intro x
      funext pins
      exact (rightEmpty_state (a.state x) (pins ∘ Fin.cast (Nat.add_zero a.width).symm)).symm)

/-- Pass the first interval through the two ordered intervals on
its right, using only their two actual crossings. -/
def passRightPair (A : MarkedAnchorRoute a a id) (B : MarkedAnchorRoute b b id)
    (C : MarkedAnchorRoute c c id) (ab : MarkedAnchorRoute (a.pair b) (b.pair a) Prod.swap)
    (ac : MarkedAnchorRoute (a.pair c) (c.pair a) Prod.swap) :
    MarkedAnchorRoute (a.pair (b.pair c)) ((b.pair c).pair a) Prod.swap :=
  ((((associateLeft A B C).series (ab.parallel C)).series (associateRight B A C)).series
    (B.parallel ac)).series (associateLeft B C A)

/-- Pass the left ordered pair through the third interval. -/
def passLeftPair (A : MarkedAnchorRoute a a id) (B : MarkedAnchorRoute b b id)
    (C : MarkedAnchorRoute c c id) (ac : MarkedAnchorRoute (a.pair c) (c.pair a) Prod.swap)
    (bc : MarkedAnchorRoute (b.pair c) (c.pair b) Prod.swap) :
    MarkedAnchorRoute ((a.pair b).pair c) (c.pair (a.pair b)) Prod.swap :=
  ((((associateRight A B C).series (A.parallel bc)).series (associateLeft A C B)).series
    (ac.parallel B)).series (associateRight C A B)

end SymPlGH.TwoSorted.MarkedAnchorRoute
