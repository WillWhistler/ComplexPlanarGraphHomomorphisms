module

public import SymPlGH.Problem.Native.NativeFringeBentReplay
public import SymPlGH.Problem.Native.NativeFringeRegistryEntry

/-!
# Replay the entire tape with the original signed fringe entries

An interchange retains the right decoder and its original
word. The left decoder is replaced by its paid bent replay
under its unchanged occurrence number.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {source : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  (L : CheckerboardEncoderControl R false lc embed) (V : CheckerboardEncoderControl R true rc embed)

local notation "Left" => NativeFringeEntry source one L
local notation "Right" => NativeFringeEntry source one V

/-- The roster of the fringe replay. -/
abbrev Roster (source : U → PlacedCheckerboardSource R false true lc rc embed) (one : U)
    (leftHost : CheckerboardEncoderControl R false lc embed) (rightHost : CheckerboardEncoderControl R true rc embed) :=
  List (NamedHostFringe (NativeFringeEntry source one leftHost) (NativeFringeEntry source one rightHost))

/-- The updated left entry uses the actual cut and decoder
formed by the whole cap on the unchanged right packet. -/
def afterInterchange (F : Left) (G : Right) : Left :=
  ofPlacement (F.placement.leftAfter L V G.packet)

/-- Every adjacent step takes its paid decoder from the
current roster and installs the exact bent replay there. -/
inductive Replay (sources : U → PlacedCheckerboardSource R false true lc rc embed) (root : U)
    (leftHost : CheckerboardEncoderControl R false lc embed) (rightHost : CheckerboardEncoderControl R true rc embed) :
    List (ℕ × ℕ) → Roster sources root leftHost rightHost → Roster sources root leftHost rightHost → Type 1
  | nil (current) : Replay sources root leftHost rightHost [] current current
  | step (start finish) (left right : ℕ)
      (F : NativeFringeEntry sources root leftHost) (G : NativeFringeEntry sources root rightHost)
      {tape result}
      (rest : Replay sources root leftHost rightHost tape
        (start ++ [Sum.inr (right,G),Sum.inl (left,afterInterchange leftHost rightHost F G)] ++ finish) result) :
      Replay sources root leftHost rightHost ((left,right) :: tape)
        (start ++ [Sum.inl (left,F),Sum.inr (right,G)] ++ finish) result

/-- The entire replay preserves the number of placed fringe
occurrences, including in each prefix. -/
theorem Replay.length_eq {tape : List (ℕ × ℕ)} {before after : Roster source one L V}
    (replay : Replay source one L V tape before after) : after.length = before.length := by
  induction replay with
  | nil => rfl
  | step _ _ _ _ _ _ _ ih => simpa only [List.length_append,List.length_cons,List.length_nil] using ih

end SymPlGH.TwoSorted.NativeFringeEntry
