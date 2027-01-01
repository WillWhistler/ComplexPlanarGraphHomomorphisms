module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutJEndCutMaps
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramFine
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFine
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJGramSplit

/-!
# The laws of an end cut at a fine cut from its maps (Lemma 15.17)

Lemma 15.17 (the vacuum centre and the loops of grade zero; every pair
`(i, j)` occurs, through the grade-zero pair of units; the passage of the pair through the third letter).

At a fine cut of the conjugate-mirror datum the premises of `EndCutMaps.endCutLaws` hold:

* the centre facts of the vacuum (`CutVacuumCentre.centre_facts`), the passages of the pairs
  (`FineCut.pairsPass`), and `unitPair_ne_zero`: **the pair of host units is nonzero**, as it opens the nonzero
  carrier pair of units (`cUnitPair_ne_zero`);
* `endCutLaws_of_maps`: **the maps of an end cut of the fine cut give its laws**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Pair

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The pair of host units at a fine cut is nonzero**: it opens the nonzero carrier pair of units. -/
theorem unitPair_ne_zero : c.strands.unitPair ≠ 0 := fun h0 =>
  c.cUnitPair_ne_zero (Opens.eq c.r_pos c.opens_unitPair Opens.zero h0)

/-- **The maps of an end cut at a fine cut give its laws** (Lemma 15.17): the centre facts, the passages of the
pairs and the nonzero pair of host units hold at every fine cut. -/
theorem endCutLaws_of_maps {Dw : c.strands.hostObj ⟶ c.strands.hostObj} (hm : c.vacuum.EndCutMaps Dw) :
    c.vacuum.EndCutLaws Dw :=
  hm.endCutLaws c.vacuum.centre_facts c.pairsPass c.unitPair_ne_zero

end FineCut

end SymPlGH.Evaluation.Odd.Fine
