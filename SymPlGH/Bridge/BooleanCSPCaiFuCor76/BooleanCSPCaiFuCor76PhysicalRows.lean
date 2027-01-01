module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76RawCompiler

/-!
# Right-major numeric rows for Cai–Fu Corollary 7.6

The incidence printer numbers existing constraint ports first and any
new pendant edges afterward. This file prints the same four factors
per exceptional ternary in that physical edge order: all original
ternary rows, then every new unary row in source row and port order.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

variable {K : Type} [Field K]

/-- The three new unary rows in original ordered-port order. -/
def caiFuCor76UnaryBlock
    (choice : Fin 3 → Fin 4) (item : RawConstraint) :
    List RawConstraint :=
  (caiFuCor76RawBlock choice item).drop 1

/-- Each unary block has three rows. -/
@[simp] theorem caiFuCor76UnaryBlock_length
    (choice : Fin 3 → Fin 4) (item : RawConstraint) :
    (caiFuCor76UnaryBlock choice item).length = 3 := rfl

/-- The three unary scopes reproduce the ordered source scope word,
one occurrence at a time. -/
theorem caiFuCor76UnaryBlock_scopeOccurrence
    (choice : Fin 3 → Fin 4) (item : RawConstraint)
    (hscope : item.scope.length = 3) :
    (caiFuCor76UnaryBlock choice item).flatMap RawConstraint.scope =
      item.scope := by
  obtain ⟨a, b, c, heq⟩ := List.length_eq_three.mp hscope
  cases item with
  | mk label scope =>
      dsimp at heq
      subst scope
      rfl

/-- Every new row has exactly one port when its original source row
has the required ternary arity. -/
theorem caiFuCor76UnaryBlock_scopeLengths
    (choice : Fin 3 → Fin 4) (item : RawConstraint)
    (hscope : item.scope.length = 3) :
    (caiFuCor76UnaryBlock choice item).map
      (fun row => row.scope.length) = [1, 1, 1] := by
  obtain ⟨a, b, c, heq⟩ := List.length_eq_three.mp hscope
  cases item with
  | mk label scope =>
      dsimp at heq
      subst scope
      rfl

private theorem caiFuCor76UnaryBlocks_scopeOccurrence
    (choice : Fin 3 → Fin 4) (items : List RawConstraint)
    (hscope : ∀ item ∈ items, item.scope.length = 3) :
    ((items.flatMap (caiFuCor76UnaryBlock choice)).flatMap
      RawConstraint.scope) = items.flatMap RawConstraint.scope := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      have hhead := hscope item (by simp)
      have htail : ∀ row ∈ rest, row.scope.length = 3 := by
        intro row hmem
        exact hscope row (by simp [hmem])
      simp [List.flatMap_cons, List.flatMap_append,
        caiFuCor76UnaryBlock_scopeOccurrence choice item hhead,
        ih htail]

private theorem caiFuCor76UnaryBlocks_scopeLengths
    (choice : Fin 3 → Fin 4) (items : List RawConstraint)
    (hscope : ∀ item ∈ items, item.scope.length = 3) :
    ((items.flatMap (caiFuCor76UnaryBlock choice)).map
      (fun row => row.scope.length)) =
        List.replicate (items.flatMap RawConstraint.scope).length 1 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      have hhead := hscope item (by simp)
      have htail : ∀ row ∈ rest, row.scope.length = 3 := by
        intro row hmem
        exact hscope row (by simp [hmem])
      simp [List.flatMap_cons, List.map_append,
        caiFuCor76UnaryBlock_scopeLengths choice item hhead,
        hhead, List.replicate_add, ih htail]

/-- The original rows are retained before the append-only unary leaves. -/
def caiFuCor76PhysicalRawRewrite
    (choice : Fin 3 → Fin 4) (code : RawInstance) :
    RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints ++
    code.constraints.flatMap (caiFuCor76UnaryBlock choice)

/-- The physical rewrite keeps the number of variables. -/
@[simp] theorem caiFuCor76PhysicalRawRewrite_variableCount
    (choice : Fin 3 → Fin 4) (code : RawInstance) :
    (caiFuCor76PhysicalRawRewrite choice code).variableCount =
      code.variableCount := rfl

/-- The appended unary scopes are a second copy of the original
occurrence word. Its leaf edge ID is therefore `E + oldID`. -/
theorem caiFuCor76PhysicalRawRewrite_scopeOccurrenceRow
    (choice : Fin 3 → Fin 4) (code : RawInstance)
    (hwell : code.WellFormed
      (caiFuCor76ExceptionalLanguage (K := K)).toIndexedArityFamily) :
    (caiFuCor76PhysicalRawRewrite choice code).scopeOccurrenceRow =
      code.scopeOccurrenceRow ++ code.scopeOccurrenceRow := by
  have hscope : ∀ item ∈ code.constraints,
      item.scope.length = 3 := by
    intro item hmem
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using
        (hwell.constraintWellFormed item hmem).scopeLength
  simp [RawInstance.scopeOccurrenceRow,
    caiFuCor76PhysicalRawRewrite, List.flatMap_append,
    caiFuCor76UnaryBlocks_scopeOccurrence choice
      code.constraints hscope]

/-- The physical target's ordered right arities are the old arities
followed by one unary row for each old occurrence edge. -/
theorem caiFuCor76PhysicalRawRewrite_scopeLengths
    (choice : Fin 3 → Fin 4) (code : RawInstance)
    (hwell : code.WellFormed
      (caiFuCor76ExceptionalLanguage (K := K)).toIndexedArityFamily) :
    (caiFuCor76PhysicalRawRewrite choice code).constraints.map
        (fun row => row.scope.length) =
      code.constraints.map (fun row => row.scope.length) ++
        List.replicate code.scopeEntryCount 1 := by
  have hscope : ∀ item ∈ code.constraints,
      item.scope.length = 3 := by
    intro item hmem
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using
        (hwell.constraintWellFormed item hmem).scopeLength
  simpa [caiFuCor76PhysicalRawRewrite,
    RawInstance.scopeEntryCount, RawInstance.scopeOccurrenceRow,
    List.map_append] using
      caiFuCor76UnaryBlocks_scopeLengths choice
        code.constraints hscope

/-- The physical row order preserves the checked target-language
contract, including repeated scope variables and empty instances. -/
theorem caiFuCor76PhysicalRawRewrite_wellFormed
    (table : (Fin 3 → Fin 2) → K) (imaginary : K)
    (choice : Fin 3 → Fin 4) (code : RawInstance)
    (hwell : code.WellFormed
      (caiFuCor76ExceptionalLanguage (K := K)).toIndexedArityFamily) :
    (caiFuCor76PhysicalRawRewrite choice code).WellFormed
      (caiFuCor76TargetLanguage table imaginary).toIndexedArityFamily := by
  constructor
  intro output hmem
  simp only [caiFuCor76PhysicalRawRewrite,
    List.mem_append] at hmem
  rcases hmem with hold | hnew
  · have hsource := hwell.constraintWellFormed output hold
    have hzero : output.label = 0 := by
      have hlt := hsource.label_lt
      simpa [caiFuCor76ExceptionalLanguage,
        caiFuOneTableLanguage] using hlt
    have hblock := caiFuCor76RawBlock_wellFormed
      table imaginary choice code.variableCount output hsource
    have hfirst :
        (⟨0, output.scope⟩ : RawConstraint) = output := by
      cases output
      simp_all
    rw [← hfirst]
    exact hblock _ (by simp [caiFuCor76RawBlock])
  · obtain ⟨item, hitem, hrow⟩ := List.mem_flatMap.mp hnew
    exact caiFuCor76RawBlock_wellFormed
      table imaginary choice code.variableCount item
      (hwell.constraintWellFormed item hitem) output
      (List.mem_of_mem_drop hrow)

abbrev N_booleanCSPCaiFuCor76PhysicalRows := natBitEncoding
private abbrev LN := listBitEncoding N_booleanCSPCaiFuCor76PhysicalRows
abbrev C_booleanCSPCaiFuCor76PhysicalRows := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuCor76PhysicalRows.LC := listBitEncoding C_booleanCSPCaiFuCor76PhysicalRows
open BooleanCSPCaiFuCor76PhysicalRows
abbrev BooleanCSPCaiFuCor76PhysicalRows.Raw := RawInstance.complexityBitEncoding

/-- Drop the original table row from the four-row
standard-TM2 printer. -/
noncomputable def caiFuCor76UnaryBlockProgram
    (choice : Fin 3 → Fin 4) :
    Program RawConstraint (List RawConstraint) C_booleanCSPCaiFuCor76PhysicalRows LC :=
  (dropVariableFramedList C_booleanCSPCaiFuCor76PhysicalRows).comp
    ((constant C_booleanCSPCaiFuCor76PhysicalRows N_booleanCSPCaiFuCor76PhysicalRows 1).fanout
      (caiFuCor76RawBlockProgram choice))

/-- The unary block program computes the unary block of a constraint. -/
@[simp] theorem caiFuCor76UnaryBlockProgram_run
    (choice : Fin 3 → Fin 4) (item : RawConstraint) :
    (caiFuCor76UnaryBlockProgram choice).run item =
      caiFuCor76UnaryBlock choice item := by
  simp [caiFuCor76UnaryBlockProgram, caiFuCor76UnaryBlock]

/-- This complete raw query has the same fixed variable count and uses
the physical right-major edge order required by append-only leaves. -/
noncomputable def caiFuCor76PhysicalRawRewriteProgram
    (choice : Fin 3 → Fin 4) :
    Program RawInstance RawInstance Raw Raw := by
  let original := RawInstance.constraintsFrameProgram
  let added := (flattenFramedList C_booleanCSPCaiFuCor76PhysicalRows).comp
    ((mapFramedList (caiFuCor76UnaryBlockProgram choice)).comp
      original)
  let rows := (appendFramedList C_booleanCSPCaiFuCor76PhysicalRows).comp (original.fanout added)
  let fields := RawInstance.variableCountUnaryProgram.fanout rows
  have hpoly : PolytimeComputable
      (prodBitEncoding unaryNatBitEncoding LC) Raw
      RawInstance.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawInstance.deserialise)
      (raw := (Program.identity
        (prodBitEncoding unaryNatBitEncoding LC)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact (Program.ofPolytime _ _ RawInstance.deserialise hpoly).comp
    fields

/-- The physical raw rewrite program computes the physical raw rewrite for a menu choice. -/
@[simp] theorem caiFuCor76PhysicalRawRewriteProgram_run
    (choice : Fin 3 → Fin 4) (code : RawInstance) :
    (caiFuCor76PhysicalRawRewriteProgram choice).run code =
      caiFuCor76PhysicalRawRewrite choice code := by
  apply RawInstance.ext
  · simp [caiFuCor76PhysicalRawRewriteProgram,
      caiFuCor76PhysicalRawRewrite, RawInstance.deserialise]
  · change code.constraints ++
        (code.constraints.map
          (caiFuCor76UnaryBlockProgram choice).run).flatten =
        code.constraints ++
          (code.constraints.map (caiFuCor76UnaryBlock choice)).flatten
    congr 1

end SymPlGH.Bridge
