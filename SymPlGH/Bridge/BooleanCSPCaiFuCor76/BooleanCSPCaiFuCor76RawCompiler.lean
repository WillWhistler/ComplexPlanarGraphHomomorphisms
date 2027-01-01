module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76SourceRewrite
public import SymPlGH.Problem.CSPEncoding
public import SymPlGH.Problem.CSPWholeFreeVariableScalar
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding
public import SymPlGH.Problem.Nonplanar.NonplanarCSPTableScale

/-!
# Numeric rows for Cai–Fu Corollary 7.6

The target language has one ternary table and four fixed normalized unary
tables. A source ternary row is printed with its original ordered scope,
followed by one singleton unary row at each of its three ordered ports.
The same variable may occur at several ports.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Core.CaiFu
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K]

/-- The four available unary weights in a fixed order. -/
def caiFuCor76Menu (imaginary : K) : Fin 4 → K :=
  ![1, -1, imaginary, -imaginary]

/-- The source of the reduction has only the exceptional ternary. -/
def caiFuCor76ExceptionalLanguage : WeightedLanguage K 2 :=
  caiFuOneTableLanguage caiFuFourProbeExceptional

/-- Label zero is the available ternary table; labels one through four
are the four normalized unary tables. -/
def caiFuCor76TargetLanguage
    (table : (Fin 3 → Fin 2) → K) (imaginary : K) :
    WeightedLanguage K 2 where
  signatureCount := 5
  arity := Fin.cases 3 (fun _ : Fin 4 => 1)
  signature := Fin.cases
    (motive := fun label : Fin 5 =>
      Signature K 2 (Fin.cases 3 (fun _ : Fin 4 => 1) label))
    (by change Signature K 2 3; exact table)
    (fun label : Fin 4 => by
      change Signature K 2 1
      exact fun bits => if bits 0 = 0 then 1 else
        caiFuCor76Menu imaginary label)

/-- Symbol `0` of the target language is the ternary table. -/
@[simp] theorem caiFuCor76TargetLanguage_signature_zero
    (table : (Fin 3 → Fin 2) → K) (imaginary : K)
    (bits : Fin 3 → Fin 2) :
    (caiFuCor76TargetLanguage table imaginary).signature
      (0 : Fin 5) bits =
      table bits := by
  rfl

/-- The unary signatures of the target language of Corollary 7.6 are the four normalized unary
    tables. -/
@[simp] theorem caiFuCor76TargetLanguage_signature_succ
    (table : (Fin 3 → Fin 2) → K) (imaginary : K)
    (choice : Fin 4) (bits : Fin 1 → Fin 2) :
    (caiFuCor76TargetLanguage table imaginary).signature
      choice.succ bits =
        (if bits 0 = 0 then 1 else
          caiFuCor76Menu imaginary choice) := by
  rfl

/-- Numeric target label of one chosen menu unary. -/
def caiFuCor76UnaryLabel (choice : Fin 4) : ℕ :=
  choice.val + 1

/-- Every unary label is less than `5`. -/
theorem caiFuCor76UnaryLabel_lt (choice : Fin 4) :
    caiFuCor76UnaryLabel choice < 5 := by
  simp [caiFuCor76UnaryLabel]
  omega

/-- One raw source row expands to the table row and its three unary
leaves. The singleton scopes are selected by ordered source port. -/
def caiFuCor76RawBlock
    (choice : Fin 3 → Fin 4) (item : RawConstraint) :
    List RawConstraint :=
  [{ label := 0, scope := item.scope },
   { label := caiFuCor76UnaryLabel (choice 0),
     scope := item.scope.take 1 },
   { label := caiFuCor76UnaryLabel (choice 1),
     scope := (item.scope.drop 1).take 1 },
   { label := caiFuCor76UnaryLabel (choice 2),
     scope := (item.scope.drop 2).take 1 }]

/-- A raw one-label exceptional instance is rewritten row by row. -/
def caiFuCor76RawRewrite
    (choice : Fin 3 → Fin 4) (code : RawInstance) :
    RawInstance where
  variableCount := code.variableCount
  constraints := code.constraints.flatMap (caiFuCor76RawBlock choice)

/-- The raw rewrite keeps the number of variables. -/
@[simp] theorem caiFuCor76RawRewrite_variableCount
    (choice : Fin 3 → Fin 4) (code : RawInstance) :
    (caiFuCor76RawRewrite choice code).variableCount =
      code.variableCount := rfl

/-- Each raw block has four rows. -/
@[simp] theorem caiFuCor76RawBlock_length
    (choice : Fin 3 → Fin 4) (item : RawConstraint) :
    (caiFuCor76RawBlock choice item).length = 4 := rfl

/-- Every printed row has the right fixed-language label, arity, and
variable bounds. In particular, repeated variables in the three source
ports do not require any distinctness condition. -/
theorem caiFuCor76RawBlock_wellFormed
    (table : (Fin 3 → Fin 2) → K) (imaginary : K)
    (choice : Fin 3 → Fin 4) (variableCount : ℕ)
    (item : RawConstraint)
    (hitem : item.WellFormed
      (caiFuCor76ExceptionalLanguage (K := K)).toIndexedArityFamily
      variableCount) :
    ∀ output ∈ caiFuCor76RawBlock choice item,
      output.WellFormed
        (caiFuCor76TargetLanguage table imaginary).toIndexedArityFamily
        variableCount := by
  have hlength : item.scope.length = 3 := by
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hitem.scopeLength
  intro output hmem
  simp only [caiFuCor76RawBlock, List.mem_cons,
    List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · refine ⟨?_, ?_, hitem.variables_lt⟩
    · simp [caiFuCor76TargetLanguage]
    simpa [caiFuCor76TargetLanguage] using hlength
  · refine ⟨caiFuCor76UnaryLabel_lt _, ?_, ?_⟩
    · simp [caiFuCor76TargetLanguage,
        caiFuCor76UnaryLabel, hlength]
    · intro value hv
      exact hitem.variables_lt value (List.mem_of_mem_take hv)
  · refine ⟨caiFuCor76UnaryLabel_lt _, ?_, ?_⟩
    · simp [caiFuCor76TargetLanguage,
        caiFuCor76UnaryLabel, hlength]
    · intro value hv
      exact hitem.variables_lt value
        (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  · refine ⟨caiFuCor76UnaryLabel_lt _, ?_, ?_⟩
    · simp [caiFuCor76TargetLanguage,
        caiFuCor76UnaryLabel, hlength]
    · intro value hv
      exact hitem.variables_lt value
        (List.mem_of_mem_drop (List.mem_of_mem_take hv))

/-- The whole printed numeric instance is well formed over the fixed
five-label target language. -/
theorem caiFuCor76RawRewrite_wellFormed
    (table : (Fin 3 → Fin 2) → K) (imaginary : K)
    (choice : Fin 3 → Fin 4) (code : RawInstance)
    (hwell : code.WellFormed
      (caiFuCor76ExceptionalLanguage (K := K)).toIndexedArityFamily) :
    (caiFuCor76RawRewrite choice code).WellFormed
      (caiFuCor76TargetLanguage table imaginary).toIndexedArityFamily := by
  constructor
  intro output hmem
  obtain ⟨item, hitem, hout⟩ :=
    List.mem_flatMap.mp hmem
  exact caiFuCor76RawBlock_wellFormed table imaginary choice
    code.variableCount item (hwell.constraintWellFormed item hitem)
    output hout

/-- One printed four-row block has the exact scaled source weight for
every assignment to the numeric variables. -/
theorem caiFuCor76RawBlock_weight
    (table : (Fin 3 → Fin 2) → K) (imaginary : K)
    (choice : Fin 3 → Fin 4) (scale : K)
    (hscale : ∀ bits : Fin 3 → Fin 2,
      table bits *
        (∏ port : Fin 3,
          if bits port = 0 then 1 else
            caiFuCor76Menu imaginary (choice port)) =
          scale * caiFuFourProbeExceptional bits)
    (variableCount : ℕ) (item : RawConstraint)
    (hitem : item.WellFormed
      (caiFuCor76ExceptionalLanguage (K := K)).toIndexedArityFamily
      variableCount)
    (assignment : Fin variableCount → Fin 2) :
    ((caiFuCor76RawBlock choice item).map fun output =>
      output.weightAt (caiFuCor76TargetLanguage table imaginary)
        variableCount assignment).prod =
      scale *
        item.weightAt (caiFuCor76ExceptionalLanguage (K := K))
          variableCount assignment := by
  have hlength : item.scope.length = 3 := by
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hitem.scopeLength
  obtain ⟨a, b, c, hscope⟩ := List.length_eq_three.mp hlength
  have hlabel : item.label = 0 := by
    have hlt := hitem.label_lt
    simpa [caiFuCor76ExceptionalLanguage,
      caiFuOneTableLanguage] using hlt
  cases item with
  | mk label scope =>
    dsimp at hscope hlabel
    subst label
    subst scope
    have ha : a < variableCount := hitem.variables_lt a (by simp)
    have hb : b < variableCount := hitem.variables_lt b (by simp)
    have hc : c < variableCount := hitem.variables_lt c (by simp)
    let target := caiFuCor76TargetLanguage table imaginary
    have hblock := caiFuCor76RawBlock_wellFormed
      table imaginary choice variableCount
      { label := 0, scope := [a, b, c] } hitem
    have h0 : (⟨0, [a, b, c]⟩ : RawConstraint).WellFormed
        target.toIndexedArityFamily variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    have h1 : (⟨caiFuCor76UnaryLabel (choice 0), [a]⟩ :
        RawConstraint).WellFormed target.toIndexedArityFamily
        variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    have h2 : (⟨caiFuCor76UnaryLabel (choice 1), [b]⟩ :
        RawConstraint).WellFormed target.toIndexedArityFamily
        variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    have h3 : (⟨caiFuCor76UnaryLabel (choice 2), [c]⟩ :
        RawConstraint).WellFormed target.toIndexedArityFamily
        variableCount :=
      hblock _ (by simp [caiFuCor76RawBlock])
    simp only [caiFuCor76RawBlock, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    dsimp only [List.take, List.drop]
    rw [RawConstraint.weightAt_checked target variableCount
        { label := 0, scope := [a, b, c] } h0 assignment,
      RawConstraint.weightAt_checked target variableCount
        { label := caiFuCor76UnaryLabel (choice 0), scope := [a] }
        h1 assignment,
      RawConstraint.weightAt_checked target variableCount
        { label := caiFuCor76UnaryLabel (choice 1), scope := [b] }
        h2 assignment,
      RawConstraint.weightAt_checked target variableCount
        { label := caiFuCor76UnaryLabel (choice 2), scope := [c] }
        h3 assignment,
      RawConstraint.weightAt_checked
        (caiFuCor76ExceptionalLanguage (K := K))
        variableCount { label := 0, scope := [a, b, c] }
        hitem assignment]
    dsimp only [RawConstraint.label, RawConstraint.scope] at *
    dsimp only [target] at *
    have hunary (ch : Fin 4) (site : ℕ)
        (hsite : site < variableCount)
        (hrow : (⟨caiFuCor76UnaryLabel ch, [site]⟩ :
          RawConstraint).WellFormed
            target.toIndexedArityFamily variableCount) :
        target.signature ⟨caiFuCor76UnaryLabel ch, hrow.label_lt⟩
            (fun port => assignment
              (Encoding.Table.boundedEntry [site]
                hrow.scopeLength hrow.variables_lt port)) =
          (if assignment ⟨site, hsite⟩ = 0 then 1 else
            caiFuCor76Menu imaginary ch) := by
      change (if assignment ⟨site, hsite⟩ = 0 then 1 else
        caiFuCor76Menu imaginary ch) = _
      rfl
    rw [hunary (choice 0) a ha h1,
      hunary (choice 1) b hb h2,
      hunary (choice 2) c hc h3]
    let bits : Fin 3 → Fin 2 :=
      ![assignment ⟨a, ha⟩, assignment ⟨b, hb⟩,
        assignment ⟨c, hc⟩]
    have htargetBits :
        (fun port : Fin 3 => assignment
          (Encoding.Table.boundedEntry [a, b, c]
            h0.scopeLength h0.variables_lt port)) = bits := by
      funext port
      fin_cases port <;>
        simp [bits, Encoding.Table.boundedEntry,
          Encoding.Table.entry]
    have hsourceBits :
        (fun port : Fin 3 => assignment
          (Encoding.Table.boundedEntry [a, b, c]
            hitem.scopeLength hitem.variables_lt port)) = bits := by
      funext port
      fin_cases port <;>
        simp [bits, Encoding.Table.boundedEntry,
          Encoding.Table.entry]
    change table (fun port : Fin 3 => assignment
        (Encoding.Table.boundedEntry [a, b, c]
          h0.scopeLength h0.variables_lt port)) *
        ((if assignment ⟨a, ha⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 0)) *
          ((if assignment ⟨b, hb⟩ = 0 then 1 else
              caiFuCor76Menu imaginary (choice 1)) *
            (if assignment ⟨c, hc⟩ = 0 then 1 else
              caiFuCor76Menu imaginary (choice 2)))) =
      scale * caiFuFourProbeExceptional
        (fun port : Fin 3 => assignment
          (Encoding.Table.boundedEntry [a, b, c]
            hitem.scopeLength hitem.variables_lt port))
    rw [htargetBits, hsourceBits]
    have hh := hscale bits
    rw [Fin.prod_univ_three] at hh
    change table bits *
        (((if assignment ⟨a, ha⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 0)) *
          (if assignment ⟨b, hb⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 1))) *
          (if assignment ⟨c, hc⟩ = 0 then 1 else
            caiFuCor76Menu imaginary (choice 2))) =
        scale * caiFuFourProbeExceptional bits at hh
    simpa only [mul_assoc] using hh

abbrev N_booleanCSPCaiFuCor76RawCompiler := natBitEncoding
abbrev BooleanCSPCaiFuCor76RawCompiler.LN := listBitEncoding N_booleanCSPCaiFuCor76RawCompiler
open BooleanCSPCaiFuCor76RawCompiler
abbrev C_booleanCSPCaiFuCor76RawCompiler := RawConstraint.bitEncoding
abbrev BooleanCSPCaiFuCor76RawCompiler.LC := listBitEncoding C_booleanCSPCaiFuCor76RawCompiler
abbrev BooleanCSPCaiFuCor76RawCompiler.Raw := RawInstance.complexityBitEncoding

/-- The physical pair fields and the raw-constraint code have the same
bytes. This program only changes the typed view of those bytes. -/
noncomputable def caiFuCor76RowFromFieldsProgram :
    Program (ℕ × List ℕ) RawConstraint
      (prodBitEncoding N_booleanCSPCaiFuCor76RawCompiler LN) C_booleanCSPCaiFuCor76RawCompiler := by
  have hpoly : PolytimeComputable (prodBitEncoding N_booleanCSPCaiFuCor76RawCompiler LN) C_booleanCSPCaiFuCor76RawCompiler
      RawConstraint.deserialise := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := RawConstraint.deserialise)
      (raw := (Program.identity (prodBitEncoding N_booleanCSPCaiFuCor76RawCompiler LN)).polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime _ _ RawConstraint.deserialise hpoly

@[simp] theorem caiFuCor76RowFromFieldsProgram_run
    (fields : ℕ × List ℕ) :
    caiFuCor76RowFromFieldsProgram.run fields =
      RawConstraint.deserialise fields := rfl

/-- Print one row with a fixed label and a supplied source-paid scope
program. -/
noncomputable def caiFuCor76LabelledRowProgram
    (label : ℕ) (scope : Program RawConstraint (List ℕ) C_booleanCSPCaiFuCor76RawCompiler LN) :
    Program RawConstraint RawConstraint C_booleanCSPCaiFuCor76RawCompiler C_booleanCSPCaiFuCor76RawCompiler :=
  caiFuCor76RowFromFieldsProgram.comp
    ((constant C_booleanCSPCaiFuCor76RawCompiler N_booleanCSPCaiFuCor76RawCompiler label).fanout scope)

/-- Extract the singleton numeric scope at a fixed ordered port. The
program also has a total result on malformed source rows. -/
noncomputable def caiFuCor76PortScopeProgram
    (port : Fin 3) : Program RawConstraint (List ℕ) C_booleanCSPCaiFuCor76RawCompiler LN := by
  let scope := RawConstraint.scopeProgram
  let suffix :=
    (dropVariableFramedList N_booleanCSPCaiFuCor76RawCompiler).comp
      ((constant C_booleanCSPCaiFuCor76RawCompiler N_booleanCSPCaiFuCor76RawCompiler port.val).fanout scope)
  exact (takeFramedList N_booleanCSPCaiFuCor76RawCompiler).comp
    ((constant C_booleanCSPCaiFuCor76RawCompiler N_booleanCSPCaiFuCor76RawCompiler 1).fanout suffix)

@[simp] theorem caiFuCor76PortScopeProgram_run
    (port : Fin 3) (item : RawConstraint) :
    (caiFuCor76PortScopeProgram port).run item =
      (item.scope.drop port.val).take 1 := by
  simp [caiFuCor76PortScopeProgram]

/-- One source row is expanded by four physical framed-row writers. -/
noncomputable def caiFuCor76RawBlockProgram
    (choice : Fin 3 → Fin 4) :
    Program RawConstraint (List RawConstraint) C_booleanCSPCaiFuCor76RawCompiler LC := by
  let row0 := caiFuCor76LabelledRowProgram 0 RawConstraint.scopeProgram
  let row1 := caiFuCor76LabelledRowProgram
    (caiFuCor76UnaryLabel (choice 0))
    (caiFuCor76PortScopeProgram 0)
  let row2 := caiFuCor76LabelledRowProgram
    (caiFuCor76UnaryLabel (choice 1))
    (caiFuCor76PortScopeProgram 1)
  let row3 := caiFuCor76LabelledRowProgram
    (caiFuCor76UnaryLabel (choice 2))
    (caiFuCor76PortScopeProgram 2)
  let single0 := (singletonFramedList C_booleanCSPCaiFuCor76RawCompiler).comp row0
  let single1 := (singletonFramedList C_booleanCSPCaiFuCor76RawCompiler).comp row1
  let single2 := (singletonFramedList C_booleanCSPCaiFuCor76RawCompiler).comp row2
  let single3 := (singletonFramedList C_booleanCSPCaiFuCor76RawCompiler).comp row3
  let pair01 := (appendFramedList C_booleanCSPCaiFuCor76RawCompiler).comp (single0.fanout single1)
  let pair23 := (appendFramedList C_booleanCSPCaiFuCor76RawCompiler).comp (single2.fanout single3)
  exact ((appendFramedList C_booleanCSPCaiFuCor76RawCompiler).comp (pair01.fanout pair23)).transport
    (caiFuCor76RawBlock choice) (by
      intro item
      simp [pair01, pair23, single0, single1, single2, single3,
        row0, row1, row2, row3,
        caiFuCor76RawBlock, caiFuCor76LabelledRowProgram,
        caiFuCor76RowFromFieldsProgram_run,
        RawConstraint.deserialise])

/-- The raw block program computes the raw block of a constraint. -/
@[simp] theorem caiFuCor76RawBlockProgram_run
    (choice : Fin 3 → Fin 4) (item : RawConstraint) :
    (caiFuCor76RawBlockProgram choice).run item =
      caiFuCor76RawBlock choice item := rfl

/-- A standard-TM2 program prints all raw rows, preserving the declared
variable count and the physical order of source constraints. -/
noncomputable def caiFuCor76RawRewriteProgram
    (choice : Fin 3 → Fin 4) :
    Program RawInstance RawInstance Raw Raw := by
  let rows := (flattenFramedList C_booleanCSPCaiFuCor76RawCompiler).comp
    ((mapFramedList (caiFuCor76RawBlockProgram choice)).comp
      RawInstance.constraintsFrameProgram)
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

/-- The raw rewrite program computes the raw rewrite. -/
@[simp] theorem caiFuCor76RawRewriteProgram_run
    (choice : Fin 3 → Fin 4) (code : RawInstance) :
    (caiFuCor76RawRewriteProgram choice).run code =
      caiFuCor76RawRewrite choice code := by
  apply RawInstance.ext
  · simp [caiFuCor76RawRewriteProgram,
      caiFuCor76RawRewrite, RawInstance.deserialise]
  · change
      (code.constraints.map
        (caiFuCor76RawBlockProgram choice).run).flatten =
        (code.constraints.map (caiFuCor76RawBlock choice)).flatten
    apply congrArg List.flatten
    apply List.map_congr_left
    intro item _
    exact caiFuCor76RawBlockProgram_run choice item

/-- The checked numeric source and target words erase to precisely the
raw TM2 printer's input and output bytes. -/
noncomputable def caiFuCor76CheckedRawRewriteProgram
    (P : SymPlGH.Statement.Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (imaginary : P.K) (choice : Fin 3 → Fin 4) :
    Program
      (CheckedRawCSP (caiFuCor76ExceptionalLanguage (K := P.K)))
      (CheckedRawCSP (caiFuCor76TargetLanguage table imaginary))
      (checkedRawCSPBitEncoding
        (caiFuCor76ExceptionalLanguage (K := P.K)))
      (checkedRawCSPBitEncoding
        (caiFuCor76TargetLanguage table imaginary)) := by
  let source := caiFuCor76ExceptionalLanguage (K := P.K)
  let target := caiFuCor76TargetLanguage table imaginary
  let raw := caiFuCor76RawRewriteProgram choice
  let output (input : CheckedRawCSP source) :
      CheckedRawCSP target :=
    ⟨caiFuCor76RawRewrite choice input.val,
      caiFuCor76RawRewrite_wellFormed table imaginary
        choice input.val input.property⟩
  have hpoly : PolytimeComputable
      (checkedRawCSPBitEncoding source)
      (checkedRawCSPBitEncoding target) output := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : CheckedRawCSP source => input.val)
      (function := output)
      (raw := raw.polytime)
    · intro input
      rfl
    · intro input
      rw [caiFuCor76RawRewriteProgram_run]
      rfl
  exact Program.ofPolytime _ _ output hpoly

/-- The checked raw rewrite program computes the raw rewrite. -/
@[simp] theorem caiFuCor76CheckedRawRewriteProgram_run_val
    (P : SymPlGH.Statement.Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (imaginary : P.K) (choice : Fin 3 → Fin 4)
    (input : CheckedRawCSP
      (caiFuCor76ExceptionalLanguage (K := P.K))) :
    ((caiFuCor76CheckedRawRewriteProgram
      P table imaginary choice).run input).val =
      caiFuCor76RawRewrite choice input.val := rfl

end SymPlGH.Bridge
