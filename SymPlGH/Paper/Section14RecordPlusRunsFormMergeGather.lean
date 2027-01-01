module

public import SymPlGH.Paper.Section14RecordPlusRunsFormGatherAt
public import SymPlGH.Paper.Section14RecordPlusRunsFormMergeChain

/-!
# The runs through the gathering maps at a record

At a record whose nodes have their expansions, a gathering map composed with two maps whose runs follow those of
their nodes has its runs (`Record.formRunsX_gather_at`), when no letter of the datum spelled by a letter of the kit is a
colour letter (`Record.gatherRunsAt_of`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The runs through the gathering maps at `R`.** -/
theorem Record.gatherRunsAt_of (hinj : Cat.LettersApart) (htr : Cat.TransColour) {R : Record}
    (hE : Record.ExpOK Cat K R)
    (hpos : ∀ q < R.program.length, ¬ Record.SharedLeaf K R q →
      0 < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length)
    (hcolW : ∀ x : Letter, ∀ a ∈ Cat.wl x, Cat.isColour a = false) : Record.GatherRunsAt Cat K R := by
  intro g t a₁ a₂ b₁ b₂ A B k e0 e1 e2 ha₁ ha₂ hk X₁ X₂
  refine Record.formRunsX_gather_at hinj htr hE hpos e0 e1 e2 ha₁ ha₂ hk (fun a ha => ?_) X₁ X₂
  simp only [PlusCatalogue.flatW, List.mem_flatMap] at ha
  obtain ⟨x, -, hx⟩ := ha
  exact hcolW x a hx

end SymPlGH.Paper.Section14Record
