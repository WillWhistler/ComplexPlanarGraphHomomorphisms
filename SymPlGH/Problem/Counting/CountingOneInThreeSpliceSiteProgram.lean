module

public import SymPlGH.Problem.Counting.CountingOneInThreeSpliceOldRowsProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Problem.Counting.CountingUnaryCountTranscoder

/-!
# Physical lookup of two selected one-in-three occurrences

The source carries a public-unary variable width, two binary numeric
sites, and a canonical framed clause table. A standard TM2 selects
each row and then one of its three occurrence slots. Out-of-range
rows use the explicit default triple; valid typed sites recover their
exact original variable indices.
-/

@[expose] public section

namespace SymPlGH.Problem.OneInThreeSpliceSiteProgram

open SymPlGH.Complexity.Structured
open OneInThreeSpliceRaw

abbrev CountingOneInThreeSpliceSiteProgram.N := natBitEncoding
open CountingOneInThreeSpliceSiteProgram
noncomputable abbrev CountingOneInThreeSpliceSiteProgram.U := ThreeCNF.bitizedUnaryCountEncoding
abbrev CountingOneInThreeSpliceSiteProgram.Site := prodBitEncoding N N
abbrev CountingOneInThreeSpliceSiteProgram.Sites := prodBitEncoding Site Site
abbrev CountingOneInThreeSpliceSiteProgram.Triple := prodBitEncoding N Site
abbrev CountingOneInThreeSpliceSiteProgram.Rows := listBitEncoding Triple
noncomputable abbrev CountingOneInThreeSpliceSiteProgram.Source := prodBitEncoding U (prodBitEncoding Sites Rows)

/-- Select one slot from a numeric triple, with the third slot also
serving as the total fallback for invalid slot indices. -/
noncomputable def entry :
    Program ((ℕ × ℕ × ℕ) × ℕ) ℕ
      (prodBitEncoding Triple N) N := by
  let triple := projectFirst Triple N
  let slot := projectSecond Triple N
  let first := (projectFirst N Site).comp triple
  let rest := (projectSecond N Site).comp triple
  let second := (projectFirst N N).comp rest
  let third := (projectSecond N N).comp rest
  let isSlot (fixed : ℕ) :=
    equal.comp (slot.fanout
      (constant (prodBitEncoding Triple N) N fixed))
  exact (selectByBool N).comp
    ((isSlot 0).fanout
      (first.fanout
        ((selectByBool N).comp
          ((isSlot 1).fanout (second.fanout third)))))

/-- The entry program reads the variable at a slot of a clause. -/
@[simp] theorem entry_run
    (clause : ℕ × ℕ × ℕ) (slot : ℕ) :
    entry.run (clause, slot) = rawEntry clause slot := by
  rcases clause with ⟨a, b, c⟩
  simp [entry, rawEntry]

noncomputable def CountingOneInThreeSpliceSiteProgram.sourceFields :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (((ℕ × ℕ) × (ℕ × ℕ)) × List (ℕ × ℕ × ℕ))
      Source (prodBitEncoding Sites Rows) :=
  projectSecond U (prodBitEncoding Sites Rows)

noncomputable def CountingOneInThreeSpliceSiteProgram.sitesField :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      ((ℕ × ℕ) × (ℕ × ℕ)) Source Sites :=
  (projectFirst Sites Rows).comp sourceFields

noncomputable def rowsField :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (List (ℕ × ℕ × ℕ)) Source Rows :=
  (projectSecond Sites Rows).comp sourceFields

noncomputable def CountingOneInThreeSpliceSiteProgram.firstSite :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) Source Site :=
  (projectFirst Site Site).comp sitesField

noncomputable def CountingOneInThreeSpliceSiteProgram.secondSite :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) Source Site :=
  (projectSecond Site Site).comp sitesField

noncomputable def CountingOneInThreeSpliceSiteProgram.atSite
    (site : Program
      (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
        List (ℕ × ℕ × ℕ)))
      (ℕ × ℕ) Source Site) :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source N := by
  let row := (projectFirst N N).comp site
  let slot := (projectSecond N N).comp site
  let selected := (selectFramedListGetD Triple (0, 0, 0)).comp
    (row.fanout rowsField)
  exact entry.comp (selected.fanout slot)

/-- First selected original variable, obtained by physical row and
slot lookup. -/
noncomputable def firstVariable :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source N :=
  atSite firstSite

/-- Second selected original variable. -/
noncomputable def secondVariable :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      List (ℕ × ℕ × ℕ))) ℕ Source N :=
  atSite secondSite

/-- The program finds the first variable of the splice site. -/
@[simp] theorem firstVariable_run
    (n : ℕ) (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    firstVariable.run (n, ((first, second), clauses)) =
      rawEntry (clauses[first.1]?.getD (0, 0, 0)) first.2 := by
  simp [firstVariable, atSite, firstSite, sitesField,
    sourceFields, rowsField]

/-- The program finds the second variable of the splice site. -/
@[simp] theorem secondVariable_run
    (n : ℕ) (first second : ℕ × ℕ)
    (clauses : List (ℕ × ℕ × ℕ)) :
    secondVariable.run (n, ((first, second), clauses)) =
      rawEntry (clauses[second.1]?.getD (0, 0, 0)) second.2 := by
  simp [secondVariable, atSite, secondSite, sitesField,
    sourceFields, rowsField]

/-- On the raw form of a formula, the first variable program returns the variable at the first
    occurrence site. -/
theorem firstVariable_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    firstVariable.run
      (formula.varCount,
        ((rawSite first, rawSite second),
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.occurrenceVariable first).val := by
  rw [firstVariable_run]
  simp [rawSite, List.get_eq_getElem,
    rawEntry_typed, PositiveOneInThreeCNF.occurrenceVariable]

/-- On the raw form of a formula, the second variable program returns the variable at the second
    occurrence site. -/
theorem secondVariable_typed
    (formula : PositiveOneInThreeCNF)
    (first second : formula.OccurrenceSite) :
    secondVariable.run
      (formula.varCount,
        ((rawSite first, rawSite second),
          formula.clauses.map OneInThreeWordProgram.rawClause)) =
      (formula.occurrenceVariable second).val := by
  rw [secondVariable_run]
  simp [rawSite, List.get_eq_getElem,
    rawEntry_typed, PositiveOneInThreeCNF.occurrenceVariable]

end SymPlGH.Problem.OneInThreeSpliceSiteProgram
