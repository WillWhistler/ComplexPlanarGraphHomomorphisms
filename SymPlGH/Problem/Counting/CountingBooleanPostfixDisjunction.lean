module

public import SymPlGH.Problem.Counting.CountingBooleanPostfixConjunction
public import SymPlGH.Complexity.Structured.FramedListMap

/-!
# Physical postfix assembly for finite disjunctions

The fixed finite lookup tables in the verifier use `bigOr` over
one-hot terms. This program assembles their postfix streams from
supplied framed term streams. It is a direct source-printer component:
the number of terms is paid for by their physical frames.
-/

@[expose] public section

namespace SymPlGH.Problem.BooleanExpression.PostfixDisjunction

open SymPlGH.Complexity.Structured

abbrev CountingBooleanPostfixDisjunction.N := natBitEncoding
open CountingBooleanPostfixDisjunction
abbrev CountingBooleanPostfixDisjunction.T := prodBitEncoding N N
abbrev CountingBooleanPostfixDisjunction.L := listBitEncoding T
abbrev CountingBooleanPostfixDisjunction.R := listBitEncoding L

def negToken : ℕ × ℕ := (3, 0)
def conjToken : ℕ × ℕ := (4, 0)
def falseToken : ℕ × ℕ := (0, 0)

/-- Exact postfix tokens of the derived disjunction. -/
theorem postfixTokens_disj
    {inputs : ℕ}
    (first second : BooleanExpression inputs) :
    (BooleanExpression.disj first second).postfixTokens =
      first.postfixTokens ++ [negToken] ++
        second.postfixTokens ++
          [negToken, conjToken, negToken] := by
  simp [BooleanExpression.disj,
    BooleanExpression.postfixTokens,
    negToken, conjToken, List.append_assoc]

/-- Exact numeric stream emitted for a finite `bigOr`. -/
def assembledTokens (streams : List (List (ℕ × ℕ))) :
    List (ℕ × ℕ) :=
  (streams.map (· ++ [negToken])).flatten ++
    [falseToken] ++
      (List.replicate streams.length
        [negToken, conjToken, negToken]).flatten

/-- The recursive Boolean disjunction agrees with the flattened
postfix layout. -/
theorem postfixTokens_bigOr
    {inputs : ℕ} (terms : List (BooleanExpression inputs)) :
    (BooleanExpression.bigOr terms).postfixTokens =
      assembledTokens
        (terms.map BooleanExpression.postfixTokens) := by
  induction terms with
  | nil => rfl
  | cons term terms ih =>
      simp only [BooleanExpression.bigOr,
        List.map_cons, List.length_cons,
        assembledTokens] at ih ⊢
      rw [postfixTokens_disj, ih]
      rw [List.replicate_add]
      simp [List.flatten_append, List.append_assoc,
        negToken, conjToken, falseToken]

/-- Add the fixed negation token to one term stream. -/
noncomputable def appendNeg :
    Program (List (ℕ × ℕ)) (List (ℕ × ℕ)) L L :=
  (appendFramedList T).comp
    ((Program.identity L).fanout
      (constant L L [negToken]))

/-- The program appends a negation token. -/
@[simp] theorem appendNeg_run
    (stream : List (ℕ × ℕ)) :
    appendNeg.run stream = stream ++ [negToken] := rfl

/-- Standard-TM2 assembler for a complete finite `bigOr` stream. -/
noncomputable def program :
    Program (List (List (ℕ × ℕ))) (List (ℕ × ℕ)) R L := by
  let prefixed : Program _ _ R R := mapFramedList appendNeg
  let flattened : Program _ _ R L :=
    (flattenFramedList T).comp prefixed
  let base : Program _ _ R L :=
    constant R L [falseToken]
  let length : Program _ _ R unaryNatBitEncoding :=
    framedListLengthUnary L
  let marker : Program _ _ R L :=
    constant R L [negToken, conjToken, negToken]
  let repeated : Program _ _ R L :=
    (repeatFramedListByUnary T).comp
      (marker.fanout length)
  let firstJoin : Program _ _ R L :=
    (appendFramedList T).comp
      (flattened.fanout base)
  exact ((appendFramedList T).comp
    (firstJoin.fanout repeated)).transport
      assembledTokens (by
        intro streams
        simp [assembledTokens, firstJoin, repeated,
          flattened, prefixed, marker, base, length]
        congr 1)

/-- The disjunction program assembles the postfix tokens of a finite disjunction. -/
@[simp] theorem program_run
    (streams : List (List (ℕ × ℕ))) :
    program.run streams = assembledTokens streams := rfl

end SymPlGH.Problem.BooleanExpression.PostfixDisjunction
