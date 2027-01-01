module

public import SymPlGH.Problem.Native.NativeFringeCutWord
public import SymPlGH.Problem.Measured.MeasuredBlackLeafFringeRoster
public import SymPlGH.Core.Native.NativeFringeReplayWordTape

/-!
# Match each written word to the actual paid signed fringe

Each occurrence reads its numbered word root. The same replay
keeps these readings under the original names and binds the
replayed left fringe to exactly the new physical port order.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeFringeEntry

open SymPlGH.NativeOwner SymPlGH.TwoSorted.MarkedOwnerCut SymPlGH.Complexity.TM2ThreadedListFold

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {I U : Type} [Fintype I] [DecidableEq I] {lc rc : I ↪ Fin l ⊕ Fin r}
  {sources : U → PlacedCheckerboardSource R false true lc rc embed} {one : U}
  {L : CheckerboardEncoderControl R false lc embed} {V : CheckerboardEncoderControl R true rc embed}

local notation "Entry" => NamedHostFringe (NativeFringeEntry sources one L) (NativeFringeEntry sources one V)
local notation "Roster" => NativeFringeEntry.Roster sources one L V

/-- A prefix ends at its actual intermediate paid roster. -/
theorem Replay.split {tape used rest : List (ℕ × ℕ)} {before after : Roster}
    (replay : Replay sources one L V tape before after) (written : tape = used ++ rest) :
    ∃ middle, Nonempty (Replay sources one L V used before middle) ∧
      Nonempty (Replay sources one L V rest middle after) := by
  induction replay generalizing used rest with
  | nil current =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp written.symm
    exact ⟨current,⟨.nil _⟩,⟨.nil _⟩⟩
  | @step first last left right F G trail final remaining ih =>
    cases used with
    | nil =>
      change (left,right) :: trail = rest at written
      subst rest
      exact ⟨_,⟨.nil _⟩,⟨.step first last left right F G remaining⟩⟩
    | cons move used =>
      change (left,right) :: trail = move :: (used ++ rest) at written
      obtain ⟨rfl,earlier⟩ := List.cons.inj written
      obtain ⟨middle,⟨preceding⟩,suffix⟩ := ih earlier
      exact ⟨middle,⟨.step first last left right F G preceding⟩,suffix⟩

end SymPlGH.TwoSorted.NativeFringeEntry

namespace SymPlGH.Record

open SymPlGH.Source.MapCode SymPlGH.TwoSorted.MarkedOwnerCut

end SymPlGH.Record
