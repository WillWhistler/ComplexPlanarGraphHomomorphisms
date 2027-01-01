module

public import SymPlGH.Problem.CaiChen.CaiChenBasePhysicalSourceProgram
public import SymPlGH.Problem.CaiChen.CaiChenPriorClassAmbientRowCap
public import Mathlib.Tactic

/-!
# Physical row count of the public suffix-zero frame

The initial full-relation frame has one base row and one row per
variable and domain value. Each nonempty constraint fold compresses
to at most one row per variable and domain value. Therefore the
fixed-palette fold has at most `1 + n*d` rows even when its constraint
blocks are empty.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Complexity.TM2ThreadedListFold

private theorem paletteFold_rows_le
    (d : ℕ) (default : Fin d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (arities : List ℕ)
    (state : List Unit × List (List (Fin d)))
    (blocks : List
      (List (List ℕ × List (List (Fin d)))))
    (hstate : state.2.length ≤ 1 + state.1.length * d) :
    (malTsevPaletteBlocksFold default operation
      arities state blocks).2.length ≤
      1 + state.1.length * d := by
  induction arities generalizing state blocks with
  | nil => simpa [malTsevPaletteBlocksFold] using hstate
  | cons arity rest ih =>
      let first := blocks[0]?.getD []
      let next :=
        (malTsevConstraintFoldProgram d arity default
          operation).run (state, first)
      have hmarkers : next.1 = state.1 := by
        simpa only [next, malTsevConstraintFoldProgram_run]
          using malTsevConstraintFold_stateAfter_markers
            d arity default operation state first
      have hnext : next.2.length ≤
          1 + next.1.length * d := by
        rw [hmarkers]
        by_cases hfirst : first = []
        · simpa [next, malTsevConstraintFoldProgram_run,
            hfirst, stateAfter] using hstate
        · have hbound :=
            malTsevConstraintFold_stateAfter_rowCount
              d arity default operation state first hfirst
          change next.2.length ≤ state.1.length * d
            at hbound
          omega
      change (malTsevPaletteBlocksFold default operation
        rest next (blocks.drop 1)).2.length ≤ _
      exact (ih next (blocks.drop 1) hnext).trans
        (by rw [hmarkers])

/-- For an instance with at least one variable, the base frame has at most `1 + n * d` rows, where
    `n` is the number of variables. -/
theorem publicBaseFrame_rows_le
    {d : ℕ} {K : Type*} [Field K]
    (L : WeightedLanguage K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (tables : MalTsevPaletteTables L operation)
    (default : Fin d)
    (code : RawInstance)
    (hpositive : 0 < code.variableCount) :
    ((baseRowSupportFrameProgram L operation tables
      default).run code).length ≤
      1 + code.variableCount * d := by
  rw [baseRowSupportFrameProgram_length,
    RawInstance.malTsevCompleteFrameProgram_run]
  have hzero : code.variableCount ≠ 0 := by omega
  simp only [hzero, ↓reduceIte]
  rw [RawInstance.malTsevPublicFrameProgram_run,
    malTsevCSPPaletteFrameProgram_run]
  have hinitial :
      ((malTsevFullFrameProgram d default).run
        (List.replicate code.variableCount ())).length ≤
      1 + (List.replicate code.variableCount ()).length *
        d := by
    rw [malTsevFullFrameProgram_run,
      malTsevFullFrameRows_length]
  have hfold := paletteFold_rows_le d default operation
    (List.ofFn L.arity)
    ((List.replicate code.variableCount (),
      (malTsevFullFrameProgram d default).run
        (List.replicate code.variableCount ())))
    (rawConstraintSupportBlocks 0
      (List.ofFn tables.table) code.constraints) hinitial
  simpa using hfold

/-- The public source frame fits the same original-input ambient
allowance used by recursive completed records. -/
theorem basePhysicalSourceProgram_ambientRows_le_source
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (operation : Fin d → Fin d → Fin d → Fin d)
    (hmalTsev : IsMalTsev operation)
    (tables : MalTsevPaletteTables L operation)
    (fallback : Fin d)
    (input : BasePacketInput L) :
    (((basePhysicalSourceProgram P L operation hmalTsev
      tables fallback).run input).val.2.2).length ≤
      expandedAmbientFrameRowBudget d
        ((checkedRawCSPBitEncoding L).size input.val) := by
  let n := input.val.val.variableCount
  let S := (checkedRawCSPBitEncoding L).size input.val
  have hn : 0 < n := by
    have h := input.property
    dsimp [IsBasePacketInput] at h
    omega
  have hframe :
      (((basePhysicalSourceProgram P L operation hmalTsev
        tables fallback).run input).val.2.2).length ≤
        1 + n * d := by
    rw [basePhysicalSourceProgram_run_val,
      baseRowFrameSourceProgram_run]
    exact publicBaseFrame_rows_le L operation tables
      fallback input.val.val hn
  have hvars : n ≤ S := by
    have hraw :=
      input.val.val.variableCount_le_complexityBitEncoding_size
    exact hraw
  have hd : 0 < d := Fin.pos fallback
  have hS : 0 < S := lt_of_lt_of_le hn hvars
  have hOne : 1 ≤ S * d * d := by
    have hproduct : 0 < S * d * d := by positivity
    omega
  have hmono : 1 + n * d ≤ 1 + S * d := by
    gcongr
  have hbudget : 1 + S * d ≤
      expandedAmbientFrameRowBudget d S := by
    unfold expandedAmbientFrameRowBudget
    dsimp only
    have hcore : 1 + S * d ≤
        S * d + S * d * d := by omega
    calc
      _ ≤ S * d + S * d * d := hcore
      _ = 1 * (S * d + S * d * d) := by omega
      _ ≤ d * (S * d + S * d * d) := by
        have : 1 ≤ d := by omega
        gcongr
      _ ≤ d * (S * d + S * d * d) +
          S * (d * (S * d + S * d * d)) * d := by omega
  exact hframe.trans (hmono.trans hbudget)

end SymPlGH.Problem.CaiChen
