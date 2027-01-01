module

public import SymPlGH.Reduction.FiniteQueryComposition
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListFlatten

/-!
# Costed query scheduler for composed finite-query reductions

The second-stage query generator is run on each first-stage query in
order. A framed-list map and flatten then print the exact complete
query transcript of semantic `FiniteQuery.comp`.
-/

@[expose] public section

namespace SymPlGH.Reduction.Exact

open SymPlGH.Complexity.Structured

noncomputable section

/-- A standard bit-machine for the full flattened query transcript of
two semantic finite-query reductions, from standard programs for the
two stages. The result has its own output-size certificate. -/
noncomputable def structuredComposedQueryProgram
    {Source Middle Last SourceValue MiddleValue LastValue : Type}
    {source : Source → SourceValue}
    {middle : Middle → MiddleValue}
    {last : Last → LastValue}
    (sourceEncoding : BitEncoding Source)
    (middleEncoding : BitEncoding Middle)
    (lastEncoding : BitEncoding Last)
    (initial : FiniteQuery source middle)
    (second : FiniteQuery middle last)
    (initialQueries : Program Source (List Middle)
      sourceEncoding (listBitEncoding middleEncoding))
    (secondQueries : Program Middle (List Last)
      middleEncoding (listBitEncoding lastEncoding))
    (hinitialQueries : ∀ input,
      initialQueries.run input = initial.queries input)
    (hsecondQueries : ∀ input,
      secondQueries.run input = second.queries input) :
    Program Source (List Last)
      sourceEncoding (listBitEncoding lastEncoding) := by
  let firstQ := initialQueries.transport initial.queries hinitialQueries
  let secondQ := secondQueries.transport second.queries hsecondQueries
  let nested := (mapFramedList secondQ).comp firstQ
  let flattened := (flattenFramedList lastEncoding).comp nested
  exact flattened.transport
    (second.comp initial).queries
    (fun input => by
      simp only [flattened, nested, Program.comp_run,
        flattenFramedList_run, mapFramedList_run]
      rfl)

/-- The composed query program lists the second queries of all first queries. -/
@[simp] theorem structuredComposedQueryProgram_run
    {Source Middle Last SourceValue MiddleValue LastValue : Type}
    {source : Source → SourceValue}
    {middle : Middle → MiddleValue}
    {last : Last → LastValue}
    (sourceEncoding : BitEncoding Source)
    (middleEncoding : BitEncoding Middle)
    (lastEncoding : BitEncoding Last)
    (initial : FiniteQuery source middle)
    (second : FiniteQuery middle last)
    (initialQueries : Program Source (List Middle)
      sourceEncoding (listBitEncoding middleEncoding))
    (secondQueries : Program Middle (List Last)
      middleEncoding (listBitEncoding lastEncoding))
    (hinitialQueries : ∀ input,
      initialQueries.run input = initial.queries input)
    (hsecondQueries : ∀ input,
      secondQueries.run input = second.queries input)
    (input : Source) :
    (structuredComposedQueryProgram sourceEncoding middleEncoding
      lastEncoding initial second initialQueries secondQueries
      hinitialQueries hsecondQueries).run input =
      (initial.queries input).flatMap second.queries := rfl

end

end SymPlGH.Reduction.Exact
