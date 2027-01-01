module

public import SymPlGH.Problem.Paid.PaidBlackFringeInterchange
public import SymPlGH.Core.Native.NativeFringeReplayOrder

/-!
# Follow the emitted interchange tape with paid decoders

Each entry names two adjacent occurrences in the changing
host word. Their original labels stay attached to their
respective decoders throughout the replay.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedOwnerCut

open SymPlGH NativeOwner PhysicalPassage CategoryTheory

/-- A positioned fringe occurrence keeps its original handle. -/
abbrev NamedHostFringe (Left Right : Type*) := (ℕ × Left) ⊕ (ℕ × Right)

/-- The key of a named host fringe: its side and its number. -/
def NamedHostFringe.key {Left Right : Type*} : NamedHostFringe Left Right → Bool × ℕ
  | .inl a => (false,a.1)
  | .inr a => (true,a.1)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {A B : MarkedOwnerCut.Category R embed}
  {leftRoot : Passages (fun _ => B) A} {rightRoot : Passages (fun _ => A) B}
  {leftOut : PaidObject A} {rightOut : PaidObject B}

local notation "Left" => PaidRootDecoder leftRoot leftOut
local notation "Right" => PaidRootDecoder rightRoot rightOut
local notation "Roster" => List (NamedHostFringe Left Right)

/-- The next step uses the replayed paid decoder under the
same original left handle, beside the unchanged right decoder. -/
inductive PaidFringeReplay (leftRoot : Passages (fun _ => B) A) (leftOut : PaidObject A)
    (rightRoot : Passages (fun _ => A) B) (rightOut : PaidObject B) :
    List (ℕ × ℕ) →
      List (NamedHostFringe (PaidRootDecoder leftRoot leftOut) (PaidRootDecoder rightRoot rightOut)) →
      List (NamedHostFringe (PaidRootDecoder leftRoot leftOut) (PaidRootDecoder rightRoot rightOut)) → Type
  | nil (current) : PaidFringeReplay leftRoot leftOut rightRoot rightOut [] current current
  | step (start finish) (a : ℕ × PaidRootDecoder leftRoot leftOut) (b : ℕ × PaidRootDecoder rightRoot rightOut)
      (placed : PaidFringeInterchange leftRoot leftOut b.2)
      {tape final}
      (remain : PaidFringeReplay leftRoot leftOut rightRoot rightOut tape
        (start ++ [Sum.inr b,Sum.inl (a.1,placed.leftAfter a.2)] ++ finish) final) :
      PaidFringeReplay leftRoot leftOut rightRoot rightOut ((a.1,b.1) :: tape)
        (start ++ [Sum.inl a,Sum.inr b] ++ finish) final

end SymPlGH.TwoSorted.MarkedOwnerCut
