module

public import SymPlGH.Problem.Counting.CountingTableauPostfixWireMaps
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion

/-!
# Physical postfix assembly for finite conjunctions

The recursive `bigAnd` expression has a simple postfix stream:
all term streams concatenated, one true-constant token, and one
conjunction token per term. A physical machine flattens the supplied
framed streams, derives the repeat count directly from their frames,
and appends the markers. No binary count is trusted to pay for unary
output.
-/

@[expose] public section

namespace SymPlGH.Problem.BooleanExpression.PostfixConjunction

open SymPlGH.Complexity.Structured

abbrev CountingBooleanPostfixConjunction.N := natBitEncoding
open CountingBooleanPostfixConjunction
abbrev CountingBooleanPostfixConjunction.T := prodBitEncoding N N
abbrev CountingBooleanPostfixConjunction.L := listBitEncoding T
abbrev CountingBooleanPostfixConjunction.R := listBitEncoding L

/-- Numeric token stream specified by the physical big-conjunction
assembler. -/
def assembledTokens (streams : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) :=
  streams.flatten ++ [(1, 0)] ++
    List.replicate streams.length (4, 0)

/-- The recursive Boolean big-conjunction agrees with the flattened
postfix layout. -/
theorem postfixTokens_bigAnd
    {inputs : ℕ} (terms : List (BooleanExpression inputs)) :
    (BooleanExpression.bigAnd terms).postfixTokens =
      assembledTokens (terms.map BooleanExpression.postfixTokens) := by
  induction terms with
  | nil =>
      rfl
  | cons term terms ih =>
      simp only [BooleanExpression.bigAnd,
        BooleanExpression.postfixTokens,
        List.map_cons, List.flatten_cons,
        List.length_cons, assembledTokens] at ih ⊢
      rw [ih]
      rw [List.replicate_add]
      simp [List.append_assoc]

/-- A finite standard-TM2 program for flattening, writing the true
base case, and writing one conjunction token per supplied stream. -/
noncomputable def program :
    Program (List (List (ℕ × ℕ))) (List (ℕ × ℕ)) R L := by
  let flatten : Program _ _ R L := flattenFramedList T
  let length : Program _ _ R unaryNatBitEncoding :=
    framedListLengthUnary L
  let base : Program _ _ R L := constant R L [(1, 0)]
  let marker : Program _ _ R L := constant R L [(4, 0)]
  let repeated : Program _ _ R L :=
    (repeatFramedListByUnary T).comp
      (marker.fanout length)
  let prefixProgram : Program _ _ R L :=
    (appendFramedList T).comp (flatten.fanout base)
  exact ((appendFramedList T).comp
    (prefixProgram.fanout repeated)).transport
      assembledTokens
      (by
        intro streams
        simp [assembledTokens, repeated, prefixProgram,
          flatten, base, marker, length])

/-- The conjunction program assembles the postfix tokens of a finite conjunction. -/
@[simp] theorem program_run
    (streams : List (List (ℕ × ℕ))) :
    program.run streams = assembledTokens streams := rfl

end SymPlGH.Problem.BooleanExpression.PostfixConjunction
