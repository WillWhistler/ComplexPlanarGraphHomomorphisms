module

public import SymPlGH.Problem.Counting.CountingBooleanPostfixReindex
public import SymPlGH.Problem.Counting.CountingTableauBitIndex
public import SymPlGH.Complexity.Structured.RetainedWordRow

/-!
# Arithmetic wire maps for tableau postfix streams

The three reindexings used by the whole-tableau formula have simple
numeric coordinates: the initial map is the identity, and the
transition/final maps add one row offset. The physical stream map
retains that offset while applying binary addition to each tag-2
operand. These facts avoid a width-dependent table lookup for wires.
-/

@[expose] public section

namespace SymPlGH.Problem.TableauPostfixWireMaps

open SymPlGH.Problem.BooleanExpression
open SymPlGH.Problem.BooleanExpression.PostfixReindex
open SymPlGH.Problem.TableauBitIndex
open SymPlGH.Complexity.Structured

abbrev N_countingTableauPostfixWireMaps := natBitEncoding
abbrev T_countingTableauPostfixWireMaps := prodBitEncoding N_countingTableauPostfixWireMaps N_countingTableauPostfixWireMaps
abbrev CountingTableauPostfixWireMaps.I := prodBitEncoding N_countingTableauPostfixWireMaps T_countingTableauPostfixWireMaps
open CountingTableauPostfixWireMaps

/-- The canonical product coordinate is row-major. -/
theorem rowWire_val
    (witnessLength time rowBits : ℕ)
    (step : Fin (time + 1)) (bit : Fin rowBits) :
    (rowWire witnessLength time rowBits step bit).val =
      witnessLength + step.val * rowBits + bit.val := by
  simp [rowWire, finProdFinEquiv]
  ring

/-- Initial witness-plus-row wires keep their numeric positions. -/
theorem initialMap_val
    (witnessLength time rowBits : ℕ)
    (index : Fin (witnessLength + rowBits)) :
    (initialMap witnessLength time rowBits index).val =
      index.val := by
  refine Fin.addCases (motive := fun index =>
    (initialMap witnessLength time rowBits index).val =
      index.val) ?_ ?_ index
  · intro wire
    simp [initialMap, Fin.addCases_left, witnessWire]
  · intro wire
    simp [initialMap, Fin.addCases_right,
      rowWire_val]

/-- Both local transition rows form one contiguous segment in the
whole tableau input. -/
theorem transitionMap_val
    (witnessLength time rowBits : ℕ)
    (step : Fin time)
    (index : Fin (rowBits + rowBits)) :
    (transitionMap witnessLength time rowBits step index).val =
      witnessLength + step.val * rowBits + index.val := by
  refine Fin.addCases (motive := fun index =>
    (transitionMap witnessLength time rowBits step index).val =
      witnessLength + step.val * rowBits + index.val)
    ?_ ?_ index
  · intro wire
    simp [transitionMap, Fin.addCases_left,
      rowWire_val]
  · intro wire
    simp only [transitionMap, Fin.addCases_right]
    rw [rowWire_val]
    simp only [Fin.val_natAdd, Nat.add_mul]
    omega

/-- Final-row input wires are one contiguous shifted segment. -/
theorem finalMap_val
    (witnessLength time rowBits : ℕ)
    (index : Fin rowBits) :
    (finalMap witnessLength time rowBits index).val =
      witnessLength + time * rowBits + index.val := by
  simp [finalMap, rowWire_val]

/-- One retained-offset token operation. -/
noncomputable def shiftToken :
    Program (ℕ × (ℕ × ℕ)) (ℕ × ℕ) I T_countingTableauPostfixWireMaps := by
  let offset : Program _ _ I N_countingTableauPostfixWireMaps := projectFirst N_countingTableauPostfixWireMaps T_countingTableauPostfixWireMaps
  let token : Program _ _ I T_countingTableauPostfixWireMaps := projectSecond N_countingTableauPostfixWireMaps T_countingTableauPostfixWireMaps
  let tag : Program _ _ I N_countingTableauPostfixWireMaps :=
    (projectFirst N_countingTableauPostfixWireMaps N_countingTableauPostfixWireMaps).comp token
  let operand : Program _ _ I N_countingTableauPostfixWireMaps :=
    (projectSecond N_countingTableauPostfixWireMaps N_countingTableauPostfixWireMaps).comp token
  let shifted := tag.fanout
    (add.comp (offset.fanout operand))
  let isInput := SymPlGH.Complexity.Structured.equal.comp
    (tag.fanout (constant I N_countingTableauPostfixWireMaps 2))
  exact ((selectByBool T_countingTableauPostfixWireMaps).comp
    (isInput.fanout (shifted.fanout token))).transport
      (fun input =>
        mapInputToken (fun wire => input.1 + wire) input.2)
      (by
        intro input
        rcases input with ⟨offsetValue, ⟨code, wire⟩⟩
        by_cases h : code = 2
        · subst code
          simp [mapInputToken, isInput, shifted,
            tag, token, operand, offset]
        · simp [mapInputToken, isInput, shifted,
            tag, token, operand, offset, h])

/-- The shift token program shifts the input wire. -/
@[simp] theorem shiftToken_run
    (offset : ℕ) (token : ℕ × ℕ) :
    shiftToken.run (offset, token) =
      mapInputToken (fun wire => offset + wire) token := rfl

/-- Standard-TM2 map over a complete framed postfix stream. -/
noncomputable def shiftStream :
    Program (ℕ × List (ℕ × ℕ)) (List (ℕ × ℕ))
      (prodBitEncoding N_countingTableauPostfixWireMaps (listBitEncoding T_countingTableauPostfixWireMaps))
      (listBitEncoding T_countingTableauPostfixWireMaps) :=
  retainedWordRow shiftToken

/-- The shift stream program shifts every input wire. -/
@[simp] theorem shiftStream_run
    (offset : ℕ) (tokens : List (ℕ × ℕ)) :
    shiftStream.run (offset, tokens) =
      tokens.map
        (mapInputToken (fun wire => offset + wire)) := by
  simp [shiftStream]

/-- The physical identity offset emits the initial relation's
reindexed postfix stream without changing a token. -/
theorem initial_stream
    (witnessLength time rowBits : ℕ)
    (expr : BooleanExpression (witnessLength + rowBits)) :
    shiftStream.run (0, expr.postfixTokens) =
      (expr.reindex
        (initialMap witnessLength time rowBits)).postfixTokens := by
  rw [shiftStream_run,
    postfixTokens_reindex
      (initialMap witnessLength time rowBits)
      (fun index => 0 + index)]
  intro index
  simp [initialMap_val]

/-- The physical offset for one adjacent-row relation. -/
theorem transition_stream
    (witnessLength time rowBits : ℕ)
    (step : Fin time)
    (expr : BooleanExpression (rowBits + rowBits)) :
    shiftStream.run
        (witnessLength + step.val * rowBits,
          expr.postfixTokens) =
      (expr.reindex
        (transitionMap witnessLength time rowBits step)).postfixTokens := by
  rw [shiftStream_run,
    postfixTokens_reindex
      (transitionMap witnessLength time rowBits step)
      (fun index =>
        witnessLength + step.val * rowBits + index)]
  intro index
  exact (transitionMap_val witnessLength time rowBits
    step index).symm

/-- The physical offset for the final target relation. -/
theorem final_stream
    (witnessLength time rowBits : ℕ)
    (expr : BooleanExpression rowBits) :
    shiftStream.run
        (witnessLength + time * rowBits,
          expr.postfixTokens) =
      (expr.reindex
        (finalMap witnessLength time rowBits)).postfixTokens := by
  rw [shiftStream_run,
    postfixTokens_reindex
      (finalMap witnessLength time rowBits)
      (fun index =>
        witnessLength + time * rowBits + index)]
  intro index
  exact (finalMap_val witnessLength time rowBits
    index).symm

end SymPlGH.Problem.TableauPostfixWireMaps
