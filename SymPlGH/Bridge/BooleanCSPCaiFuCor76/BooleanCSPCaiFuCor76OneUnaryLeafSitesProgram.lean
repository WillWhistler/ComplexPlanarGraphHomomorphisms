module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafRotationAccepted
public import SymPlGH.Bridge.BooleanCSPFixed.BooleanCSPFixedCopyIncidencePrinter
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListRepeat

/-!
# Source-paid leaf-site row

The public numeric label row and the encoded original right-incidence
rows determine all attachment sites. A fixed TM2 label dispatch emits
at most three copies of each unary row's old edge identifier.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Bridge.ClosedPortTableUniform

abbrev N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := natBitEncoding
abbrev L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := listBitEncoding N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
abbrev BooleanCSPCaiFuCor76OneUnaryLeafSitesProgram.LL := listBitEncoding L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
open BooleanCSPCaiFuCor76OneUnaryLeafSitesProgram
abbrev C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := RawConstraint.bitEncoding
private abbrev LC := listBitEncoding C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
abbrev Pair_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := prodBitEncoding C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
private abbrev LP := listBitEncoding Pair_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
abbrev Source_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

/-- Extract the physically framed original right rows from the public
raw-code bytes. -/
noncomputable def caiFuCor76PowerRightFlatRowsProgram :
    Program RawCode (List FlatRow)
      rawCodeBitEncoding (listBitEncoding flatRowEncoding) where
  run code :=
      ((projectSecond (listBitEncoding flatRowEncoding)
        (listBitEncoding flatRowEncoding)).comp
        (projectSecond N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram flatSidesEncoding)).run (flattenCode code)
  outputSize := by
      apply PolynomialOutputSize.transport_encoding
        (inputMap := flattenCode)
        (function := fun code : RawCode =>
          ((projectSecond (listBitEncoding flatRowEncoding)
            (listBitEncoding flatRowEncoding)).comp
            (projectSecond N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram flatSidesEncoding)).run (flattenCode code))
        (raw := ((projectSecond (listBitEncoding flatRowEncoding)
          (listBitEncoding flatRowEncoding)).comp
            (projectSecond N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram flatSidesEncoding)).outputSize)
      · exact flattenCode_encode_eq
      · intro _; rfl
  polytime := by
      apply PolytimeComputable.transport_encoding
        (inputMap := flattenCode)
        (function := fun code : RawCode =>
          ((projectSecond (listBitEncoding flatRowEncoding)
            (listBitEncoding flatRowEncoding)).comp
            (projectSecond N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram flatSidesEncoding)).run (flattenCode code))
        (raw := ((projectSecond (listBitEncoding flatRowEncoding)
          (listBitEncoding flatRowEncoding)).comp
            (projectSecond N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram flatSidesEncoding)).polytime)
      · exact flattenCode_encode_eq
      · intro _; rfl

/-- Extract just the ordered right port lists from the physical rows. -/
noncomputable def caiFuCor76PowerRightRowsProgram :
    Program RawCode (List (List ℕ)) rawCodeBitEncoding LL :=
  (mapFramedList (projectSecond N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram)).comp
    caiFuCor76PowerRightFlatRowsProgram

/-- The right rows program prints the numeric port lists of the right rows. -/
@[simp] theorem caiFuCor76PowerRightRowsProgram_run
    (base : RawCode) :
    caiFuCor76PowerRightRowsProgram.run base =
      base.right.map (fun row => row.ports.map Fin.val) := by
  change (base.right.map flattenRow).map Prod.snd = _
  simp [List.map_map, flattenRow]

private theorem caiFuCor76PowerCount_sub_one_le_three
    (label : ℕ) :
    caiFuCor76PowerCountOfLabel label - 1 ≤ 3 := by
  unfold caiFuCor76PowerCountOfLabel
  split <;> omega

/-- Print the repeated old edge ID from a numeric source row paired
with the corresponding original right incidence row. -/
noncomputable def caiFuCor76PowerSitePairProgram :
    Program (RawConstraint × List ℕ) (List ℕ) Pair_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := by
  let row : Program _ RawConstraint Pair_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := projectFirst C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
  let ports : Program _ (List ℕ) Pair_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := projectSecond C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
  let label := RawConstraint.labelProgram.comp row
  let count := caiFuCor76PowerExtraCountProgram.comp label
  let first := (selectFramedListGetD N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram 0).comp
    ((constant Pair_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram 0).fanout ports)
  exact (boundedReplicateValue N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram).comp
    (first.fanout (count.fanout (constant Pair_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram unaryNatBitEncoding 3)))

/-- The site pair program repeats the first port once for each extra power of the row label. -/
@[simp] theorem caiFuCor76PowerSitePairProgram_run
    (row : RawConstraint) (ports : List ℕ) :
    caiFuCor76PowerSitePairProgram.run (row, ports) =
      List.replicate
        (caiFuCor76PowerCountOfLabel row.label - 1)
        (ports.getD 0 0) := by
  simp [caiFuCor76PowerSitePairProgram,
    min_eq_left (caiFuCor76PowerCount_sub_one_le_three row.label)]

/-- Scan source rows with their physical old right rows, then flatten
the bounded site blocks. The program is total on malformed words. -/
noncomputable def caiFuCor76PowerLeafSitesProgram :
    Program (RawInstance × RawCode) (List ℕ)
      Source_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram := by
  let numeric : Program _ RawInstance Source_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let base : Program _ RawCode Source_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rows := RawInstance.constraintsFrameProgram.comp numeric
  let right := caiFuCor76PowerRightRowsProgram.comp base
  let pairs := (zipFramedListsWithDefault C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram []).comp
    (rows.fanout right)
  exact (flattenFramedList N_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram).comp
    ((mapFramedList caiFuCor76PowerSitePairProgram).comp pairs)

/-- The leaf sites program computes the power leaf sites. -/
@[simp] theorem caiFuCor76PowerLeafSitesProgram_run
    (code : RawInstance) (base : RawCode) :
    caiFuCor76PowerLeafSitesProgram.run (code, base) =
      ((code.constraints.mapIdx fun index row =>
        (row,
          (base.right.map fun right =>
            right.ports.map Fin.val)[index]?.getD [])).map
        fun pair =>
          List.replicate
            (caiFuCor76PowerCountOfLabel pair.1.label - 1)
            (pair.2.getD 0 0)).flatten := by
  simp [caiFuCor76PowerLeafSitesProgram]
  congr 1
  apply List.map_congr_left
  intro pair _
  exact caiFuCor76PowerSitePairProgram_run pair.1 pair.2

private theorem caiFuCor76PowerSitePair_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (variableCount edgeCount : ℕ)
    (row : RawConstraint) (right : Row edgeCount)
    (hrow : row.WellFormed
      (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
      variableCount)
    (harity : right.ports.length = row.scope.length) :
    caiFuCor76PowerSitePairProgram.run
        (row, right.ports.map Fin.val) =
      ((right.ports.take 1).flatMap fun edge =>
        List.replicate
          (caiFuCor76PowerCountOfLabel row.label - 1) edge).map
            Fin.val := by
  rw [caiFuCor76PowerSitePairProgram_run]
  by_cases hzero : row.label = 0
  · simp [hzero, caiFuCor76PowerCountOfLabel]
  · have hscope := caiFuCor76PowerUnaryRow_scopeLength
      table ω variableCount row hrow hzero
    have hright : right.ports.length = 1 := harity.trans hscope
    obtain ⟨edge, heq⟩ := List.length_eq_one_iff.mp hright
    cases right with
    | mk label ports =>
      dsimp at heq
      subst ports
      simp [List.map_replicate]

private theorem caiFuCor76PowerLeafSitesProgram_exact_aux
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (variableCount edgeCount : ℕ)
    (items : List RawConstraint) (right : List (Row edgeCount))
    (hwell : ∀ row ∈ items,
      row.WellFormed
        (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
        variableCount)
    (harities : right.map (fun row => row.ports.length) =
      items.map (fun row => row.scope.length)) :
    (((items.zip right).map fun pair =>
      caiFuCor76PowerSitePairProgram.run
        (pair.1, pair.2.ports.map Fin.val)).flatten) =
      (((items.zip right).flatMap fun pair =>
        (pair.2.ports.take 1).flatMap fun edge =>
          List.replicate
            (caiFuCor76PowerCountOfLabel pair.1.label - 1)
            edge).map Fin.val) := by
  induction items generalizing right with
  | nil => simp
  | cons item rest ih =>
      cases right with
      | nil => simp at harities
      | cons head tail =>
          have hhead : head.ports.length = item.scope.length :=
            (List.cons.inj harities).1
          have htail : tail.map (fun row => row.ports.length) =
              rest.map (fun row => row.scope.length) :=
            (List.cons.inj harities).2
          have hitem := hwell item (by simp)
          have hrest : ∀ row ∈ rest,
              row.WellFormed
                (caiFuCor76TargetLanguage table ω).toIndexedArityFamily
                variableCount := by
            intro row hmem
            exact hwell row (by simp [hmem])
          simp only [List.zip_cons_cons, List.map_cons,
            List.flatten_cons, List.flatMap_cons, List.map_append]
          rw [caiFuCor76PowerSitePair_exact P table ω
            variableCount edgeCount item head hitem hhead,
            ih tail hrest htail]

/-- On a certified encoded source, the paid site printer yields
exactly the old edge identifiers requested by the typed leaf geometry. -/
theorem caiFuCor76PowerLeafSitesProgram_sourceExact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76TargetLanguage table ω)) :
    caiFuCor76PowerLeafSitesProgram.run input.val =
      (caiFuCor76OneUnaryLeafSites
        input.val.1 input.val.2).map Fin.val := by
  let code := input.val.1
  let base := input.val.2
  have hlength : code.constraints.length = base.right.length :=
    (input.rowCounts P
      (caiFuCor76TargetLanguage table ω)).2.symm
  change (((zipFramedListsWithDefault C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram []).run
      (code.constraints,
        caiFuCor76PowerRightRowsProgram.run base)).map
      caiFuCor76PowerSitePairProgram.run).flatten =
    (caiFuCor76OneUnaryLeafSites code base).map Fin.val
  rw [caiFuCor76PowerRightRowsProgram_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    C_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram L_booleanCSPCaiFuCor76OneUnaryLeafSitesProgram [] code.constraints
    (base.right.map fun row => row.ports.map Fin.val)
    (by simpa using hlength)]
  rw [List.zip_map_right]
  simpa [List.map_map, Prod.map, Function.comp_def,
    caiFuCor76OneUnaryLeafSites] using
    (caiFuCor76PowerLeafSitesProgram_exact_aux
      P table ω code.variableCount base.edgeCount
      code.constraints base.right
      input.property.wellFormed.constraintWellFormed
      (input.rightPortCounts_eq_scopeLengths P
        (caiFuCor76TargetLanguage table ω)))

end SymPlGH.Bridge
