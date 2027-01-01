module

public import SymPlGH.Paper.Section14RecordPlusValueTrees

/-!
# The legs of `D⁺` denote identities

The pieces at the legs of `D⁺` (`PlusCatalogue.stdLegS`): a selection of the label at an output read forwards, a reader
at a start, the identity elsewhere. Each denotes the identity of its letter (`legsRead_stdLegS`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-- **The legs of `D⁺` are identities**: a selection, a reader or an identity on a listed letter denotes the identity
of the letter. -/
theorem legsRead_stdLegS (sel starts : ℕ → ℕ → ℕ → Bool) : LegsRead Cat ws (Cat.stdLegS ws sel starts) := by
  intro i j o a ha
  unfold PlusCatalogue.stdLegS
  split
  · simpa using cden_select (P := P) (pw := Cat.plusProgram ws) [a]
  · exact legsRead_stdLeg starts i j o a ha

end SymPlGH.Paper.Section14Record
