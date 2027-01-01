module

public import SymPlGH.Paper.Section14RecordAssemblyFinal
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsConcrete

/-!
# Lemma 14.23 and the exponents of Lemma 14.38 at every datum

The clauses `Section14ConcreteParts` hold at every route wire system (`section14ConcreteParts_of`), so the record
theorem (Lemma 14.23) and the exponent part of Lemma 14.38 hold at every datum.
-/

@[expose] public section

namespace SymPlGH.Paper.Section14Record

/-- **The clauses of Section 14 hold at every datum.** -/
theorem partsEvery : PartsEvery := by
  intro q P₀ R₀ D period Cy _hev _hraw _hroots E W
  let _ := E.nonempty
  exact section14ConcreteParts_of E.X Cy W

/-- **Lemma 14.23 at every datum.** -/
theorem lemma14_17 : Lemma14_17 := lemma14_17_of_parts partsEvery

/-- **The exponent part of Lemma 14.38 at every datum.** -/
theorem lemma14_24Exponents : Lemma14_24Exponents :=
  lemma14_24Exponents_of_parts partsEvery

end SymPlGH.Paper.Section14Record
