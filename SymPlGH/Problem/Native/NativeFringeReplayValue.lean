module

public import SymPlGH.Problem.Native.NativeFringePairValue
public import SymPlGH.Problem.Native.NativeBlackFringeReplayTape

/-!
# The actual fringe replay preserves the open ordered product

Each original decoder keeps its input coordinate in the same
exterior slot. During one swap the cup coordinate enters the
right decoder and the new left decoder at their two joined ends.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.CopyPartition SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut Matrix
open scoped Matrix BigOperators

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I S : Type} [Fintype I] [DecidableEq I] [Nonempty I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : S → PlacedCheckerboardSource R false true lc rc embed} {one : S}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Left" => NativeFringeEntry sources one L
local notation "Right" => NativeFringeEntry sources one V
local notation "Placed" => NamedHostFringe Left Right
local notation "Fringes" => Roster sources one L V

/-- The kept old tensor coordinate of one named occurrence. -/
@[reducible] def FringeCoordinate : Placed → Type
  | .inl p => p.2.Index
  | .inr p => p.2.Index

/-- Coordinates are ordered like the printed decoder sites. -/
@[reducible] def RosterCoordinates : Fringes → Type
  | [] => Unit
  | head :: more => FringeCoordinate L V head × RosterCoordinates more

/-- The split between two successive fragments of the contour. -/
def coordinatesAppend : (first last : Fringes) → (RosterCoordinates L V first × RosterCoordinates L V last) ≃
    RosterCoordinates L V (first ++ last)
  | [],last => Equiv.uniqueProd (RosterCoordinates L V last) Unit
  | head :: rest,last => (Equiv.prodAssoc _ _ _).trans
    (Equiv.prodCongr (Equiv.refl (FringeCoordinate L V head)) (coordinatesAppend rest last))

abbrev originalPair (left right : ℕ) (F : Left) (G : Right) : Fringes :=
  [Sum.inl (left,F),Sum.inr (right,G)]

abbrev replayedPair (left right : ℕ) (F : Left) (G : Right) : Fringes :=
  [Sum.inr (right,G),Sum.inl (left,afterInterchange L V F G)]

/-- At one swap the same cup coordinate is present on both
new inputs. Outside the selected adjacent pair nothing moves. -/
def replayInput (start finish : Fringes) (left right : ℕ) (F : Left) (G : Right)
    (pin : RosterCoordinates L V (start ++ originalPair L V left right F G ++ finish)) (t : G.Index) :
    RosterCoordinates L V (start ++ replayedPair L V left right F G ++ finish) :=
  let before := originalPair L V left right F G
  let after := replayedPair L V left right F G
  let outer := (coordinatesAppend L V (start ++ before) finish).symm pin
  let pair := (coordinatesAppend L V start before).symm outer.1
  let changed := coordinatesAppend L V start after (pair.1,(t,((t,(pair.2.1,pair.2.2.1)),())))
  coordinatesAppend L V (start ++ after) finish (changed,outer.2)

/-- Compose the genuine cup seams along the actual typed tape.
This sum is the interpretation of the reattached tensor network. -/
def Replay.pullback {trail : List (ℕ × ℕ)} {before after : Fringes} {T : Type} [AddCommMonoid T]
    (replay : Replay sources one L V trail before after) (value : RosterCoordinates L V after → T) :
    RosterCoordinates L V before → T :=
  match replay with
  | .nil _ => value
  | .step start finish left right F G rest => fun pin =>
    ∑ t : G.Index, rest.pullback value (replayInput L V start finish left right F G pin t)

omit [Nonempty I] in
/-- Contracting the genuine cup seams commutes with every
additive read of the same exterior tensor. -/
theorem Replay.pullback_map {trail : List (ℕ × ℕ)} {before after : Fringes} {T U : Type}
    [AddCommMonoid T] [AddCommMonoid U] (replay : Replay sources one L V trail before after)
    (read : T →+ U) (value : RosterCoordinates L V after → T) (input : RosterCoordinates L V before) :
    replay.pullback L V (read ∘ value) input = read (replay.pullback L V value input) := by
  induction replay with
  | nil => rfl
  | step start finish left right F G tail ih =>
    simp only [Replay.pullback,map_sum,ih]

end SymPlGH.TwoSorted.NativeFringeEntry
