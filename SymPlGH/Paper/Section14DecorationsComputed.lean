module

public import SymPlGH.Paper.Section14DecorationsProgramPoly
public import SymPlGH.Paper.Section14Decorations

/-!
# Lemma 14.47 with the polynomial-time computation of its sequence (Section 14.10)

`lemma_14_47_computed` adds to `lemma_14_47` the last clause of the printed statement: the sequence of the
multiplications is computed in polynomial time, from the code of the diagram alone (`slpProgram`, a structured program
with an explicit polynomial-time machine, `slp_polytime`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Decorations

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured

/-- **Lemma 14.47, the sequence computed in polynomial time.** -/
theorem lemma_14_47_computed (D : RibbonDiagram) (hD : D.PathsWF) :
    slpProgram.run D.code = D.slp.map Instr.code ∧
    PolytimeComputable DB (listBitEncoding InstrB) slpProgram.run ∧
    D.slp.length ≤ 6 * D.diagSize :=
  ⟨slpProgram_run D, slp_polytime, (lemma_14_47_core D hD).1⟩

end SymPlGH.Paper.Decorations
