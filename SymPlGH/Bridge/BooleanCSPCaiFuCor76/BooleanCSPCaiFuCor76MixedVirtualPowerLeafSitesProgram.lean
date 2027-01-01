module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerLeafSites
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafSitesProgram

/-!
# Standard-TM2 mixed virtual unary leaf-site printer

The fixed-base arithmetic determines at most three attachments per
source row. It reads only the original numeric label and the first
physical right-port edge, retaining row order and repeated sites.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured

abbrev N_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := natBitEncoding
abbrev L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := listBitEncoding N_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram
private abbrev LL := listBitEncoding L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram
abbrev C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := RawConstraint.bitEncoding
abbrev Pair_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := prodBitEncoding C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram
abbrev Source_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram :=
  prodBitEncoding RawInstance.complexityBitEncoding rawCodeBitEncoding

private theorem caiFuCor76MixedPowerCount_sub_one_le_three
    (base label : ℕ) :
    caiFuCor76MixedPowerCount base label - 1 ≤ 3 := by
  rw [caiFuCor76MixedPowerCount_eq_sub]
  unfold caiFuCor76PowerCountOfLabel
  split <;> omega

/-- Print the repeated old edge ID from one numeric/physical row pair. -/
noncomputable def caiFuCor76MixedPowerSitePairProgram (base : ℕ) :
    Program (RawConstraint × List ℕ) (List ℕ) Pair_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := by
  let row : Program _ RawConstraint Pair_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := projectFirst C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram
  let ports : Program _ (List ℕ) Pair_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := projectSecond C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram
  let label := RawConstraint.labelProgram.comp row
  let count := (caiFuCor76MixedPowerExtraCountProgram base).comp label
  let first := (selectFramedListGetD N_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram 0).comp
    ((constant Pair_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram N_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram 0).fanout ports)
  exact (boundedReplicateValue N_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram).comp
    (first.fanout (count.fanout (constant Pair_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram unaryNatBitEncoding 3)))

/-- The site pair program repeats the first port once for each extra power of the row label. -/
@[simp] theorem caiFuCor76MixedPowerSitePairProgram_run
    (base : ℕ) (row : RawConstraint) (ports : List ℕ) :
    (caiFuCor76MixedPowerSitePairProgram base).run
        (row, ports) =
      List.replicate
        (caiFuCor76MixedPowerCount base row.label - 1)
        (ports.getD 0 0) := by
  simp [caiFuCor76MixedPowerSitePairProgram,
    min_eq_left (caiFuCor76MixedPowerCount_sub_one_le_three
      base row.label)]

/-- Scan the original numeric and right-incidence rows together. -/
noncomputable def caiFuCor76MixedPowerLeafSitesProgram
    (baseCount : ℕ) :
    Program (RawInstance × RawCode) (List ℕ) Source_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram := by
  let numeric : Program _ RawInstance Source_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram
      RawInstance.complexityBitEncoding :=
    projectFirst RawInstance.complexityBitEncoding rawCodeBitEncoding
  let base : Program _ RawCode Source_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram rawCodeBitEncoding :=
    projectSecond RawInstance.complexityBitEncoding rawCodeBitEncoding
  let rows := RawInstance.constraintsFrameProgram.comp numeric
  let right := caiFuCor76PowerRightRowsProgram.comp base
  let pairs := (zipFramedListsWithDefault C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram []).comp
    (rows.fanout right)
  exact (flattenFramedList N_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram).comp
    ((mapFramedList
      (caiFuCor76MixedPowerSitePairProgram baseCount)).comp pairs)

/-- The leaf sites program computes the mixed power leaf sites. -/
@[simp] theorem caiFuCor76MixedPowerLeafSitesProgram_run
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    (caiFuCor76MixedPowerLeafSitesProgram baseCount).run
        (code, base) =
      ((code.constraints.mapIdx fun index row =>
        (row,
          (base.right.map fun right =>
            right.ports.map Fin.val)[index]?.getD [])).map
        fun pair =>
          List.replicate
            (caiFuCor76MixedPowerCount baseCount pair.1.label - 1)
            (pair.2.getD 0 0)).flatten := by
  simp [caiFuCor76MixedPowerLeafSitesProgram]
  congr 1
  apply List.map_congr_left
  intro pair _
  exact caiFuCor76MixedPowerSitePairProgram_run
    baseCount pair.1 pair.2

private theorem caiFuCor76MixedPowerSitePair_exact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (variableCount edgeCount : ℕ)
    (row : RawConstraint) (right : Row edgeCount)
    (hrow : row.WellFormed
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right
        ).toIndexedArityFamily variableCount)
    (harity : right.ports.length = row.scope.length) :
    (caiFuCor76MixedPowerSitePairProgram
      P.palette.right.length).run
        (row, right.ports.map Fin.val) =
      ((right.ports.take 1).flatMap fun edge =>
        List.replicate
          (caiFuCor76MixedPowerCount P.palette.right.length
            row.label - 1) edge).map Fin.val := by
  rw [caiFuCor76MixedPowerSitePairProgram_run]
  by_cases hgt : P.palette.right.length < row.label
  · have hscope := caiFuCor76MixedVirtual_arity_one_of_gt
      P table ω ⟨row.label, hrow.label_lt⟩ hgt
    have hright : right.ports.length = 1 :=
      harity.trans (hrow.scopeLength.trans hscope)
    obtain ⟨edge, heq⟩ := List.length_eq_one_iff.mp hright
    cases right with
    | mk label ports =>
        dsimp at heq
        subst ports
        simp [List.map_replicate]
  · have hle := Nat.not_lt.mp hgt
    simp [caiFuCor76MixedPowerCount_original
      P.palette.right.length row.label hle]

private theorem caiFuCor76MixedPowerLeafSitesProgram_exact_aux
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (variableCount edgeCount : ℕ)
    (items : List RawConstraint) (right : List (Row edgeCount))
    (hwell : ∀ row ∈ items,
      row.WellFormed
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω).palette.right
          ).toIndexedArityFamily variableCount)
    (harities : right.map (fun row => row.ports.length) =
      items.map (fun row => row.scope.length)) :
    (((items.zip right).map fun pair =>
      (caiFuCor76MixedPowerSitePairProgram P.palette.right.length).run
        (pair.1, pair.2.ports.map Fin.val)).flatten) =
      (((items.zip right).flatMap fun pair =>
        (pair.2.ports.take 1).flatMap fun edge =>
          List.replicate
            (caiFuCor76MixedPowerCount P.palette.right.length
              pair.1.label - 1) edge).map Fin.val) := by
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
                (languageOfList
                  (caiFuCor76MixedVirtualPresentation P table ω
                    ).palette.right).toIndexedArityFamily
                variableCount := by
            intro row hmem
            exact hwell row (by simp [hmem])
          simp only [List.zip_cons_cons, List.map_cons,
            List.flatten_cons, List.flatMap_cons, List.map_append]
          rw [caiFuCor76MixedPowerSitePair_exact P table ω
            variableCount edgeCount item head hitem hhead,
            ih tail hrest htail]

/-- The paid site machine prints exactly the typed old edge IDs on
every certified planar virtual mixed source. -/
theorem caiFuCor76MixedPowerLeafSitesProgram_sourceExact
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (caiFuCor76MixedPowerLeafSitesProgram
      P.palette.right.length).run input.val =
      (caiFuCor76MixedPowerLeafSites P.palette.right.length
        input.val.1 input.val.2).map Fin.val := by
  let code := input.val.1
  let base := input.val.2
  have hlength : code.constraints.length = base.right.length :=
    (input.rowCounts P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right
        )).2.symm
  change (((zipFramedListsWithDefault C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram []).run
      (code.constraints,
        caiFuCor76PowerRightRowsProgram.run base)).map
      (caiFuCor76MixedPowerSitePairProgram P.palette.right.length).run
      ).flatten =
    (caiFuCor76MixedPowerLeafSites P.palette.right.length
      code base).map Fin.val
  rw [caiFuCor76PowerRightRowsProgram_run]
  rw [zipFramedListsWithDefault_eq_zip_of_length_eq
    C_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram L_booleanCSPCaiFuCor76MixedVirtualPowerLeafSitesProgram [] code.constraints
    (base.right.map fun row => row.ports.map Fin.val)
    (by simpa using hlength)]
  rw [List.zip_map_right]
  simpa [List.map_map, Prod.map, Function.comp_def,
    caiFuCor76MixedPowerLeafSites] using
    (caiFuCor76MixedPowerLeafSitesProgram_exact_aux
      P table ω code.variableCount base.edgeCount
      code.constraints base.right
      input.property.wellFormed.constraintWellFormed
      (input.rightPortCounts_eq_scopeLengths P
        (languageOfList
          (caiFuCor76MixedVirtualPresentation P table ω
            ).palette.right)))

end SymPlGH.Bridge
