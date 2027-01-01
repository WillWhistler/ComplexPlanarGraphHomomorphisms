module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76MixedVirtualPowerWellFormed
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryLeafCode
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceRightArity

/-!
# Repeated-leaf sites for the full virtual mixed language

The first fixed-language labels and temporary ternary contribute no
sites. A virtual unary contributes zero to three copies of its unique
old edge, in source occurrence order. These physical requests are
independent of the arbitrary original F row arities.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- Old right-port edges at which the extra named-unary leaves attach. -/
def caiFuCor76MixedPowerLeafSites
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    List (Fin base.edgeCount) :=
  (code.constraints.zip base.right).flatMap fun pair =>
    (pair.2.ports.take 1).flatMap fun edge =>
      List.replicate
        (caiFuCor76MixedPowerCount baseCount pair.1.label - 1) edge

/-- The extra-leaf count at one legal source row is realized by its
first physical right port, including zero-count original rows. -/
private theorem caiFuCor76MixedPowerSitesAt_length
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (variableCount edgeCount : ℕ)
    (row : RawConstraint) (right : Row edgeCount)
    (hrow : row.WellFormed
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right
        ).toIndexedArityFamily variableCount)
    (harity : right.ports.length = row.scope.length) :
    ((right.ports.take 1).flatMap fun edge =>
      List.replicate
        (caiFuCor76MixedPowerCount P.palette.right.length row.label - 1)
        edge).length =
      caiFuCor76MixedPowerCount P.palette.right.length row.label - 1 := by
  by_cases hgt : P.palette.right.length < row.label
  · have hscope := caiFuCor76MixedVirtual_arity_one_of_gt
      P table ω ⟨row.label, hrow.label_lt⟩ hgt
    have hone : row.scope.length = 1 := hrow.scopeLength.trans hscope
    have hright : right.ports.length = 1 := harity.trans hone
    obtain ⟨edge, heq⟩ := List.length_eq_one_iff.mp hright
    cases right with
    | mk label ports =>
        dsimp at heq
        subst ports
        simp
  · have hle := Nat.not_lt.mp hgt
    simp [caiFuCor76MixedPowerCount_original
      P.palette.right.length row.label hle]

private theorem caiFuCor76MixedPowerSites_length_aux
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
    ((items.zip right).flatMap fun pair =>
      (pair.2.ports.take 1).flatMap fun edge =>
        List.replicate
          (caiFuCor76MixedPowerCount P.palette.right.length
            pair.1.label - 1) edge).length =
      (items.map fun row =>
        caiFuCor76MixedPowerCount P.palette.right.length
          row.label - 1).sum := by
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
          simp only [List.zip_cons_cons, List.flatMap_cons,
            List.length_append, List.map_cons, List.sum_cons]
          rw [caiFuCor76MixedPowerSitesAt_length
            P table ω variableCount edgeCount item head hitem hhead,
            ih tail hrest htail]

/-- The number of new physical edges is exactly the number of extra
numeric right rows printed by the standard-TM2 mixed rewrite. -/
theorem caiFuCor76MixedPowerLeafSites_length_source
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (caiFuCor76MixedPowerLeafSites P.palette.right.length
      input.val.1 input.val.2).length =
      (input.val.1.constraints.flatMap
        (caiFuCor76MixedPowerExtraRows
          P.palette.right.length
          namedUnaryLabel)).length := by
  let code := input.val.1
  let base := input.val.2
  have hlength := caiFuCor76MixedPowerSites_length_aux
    P table ω code.variableCount base.edgeCount code.constraints
    base.right input.property.wellFormed.constraintWellFormed
    (input.rightPortCounts_eq_scopeLengths P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right))
  calc
    _ = (code.constraints.map fun row =>
        caiFuCor76MixedPowerCount P.palette.right.length
          row.label - 1).sum := hlength
    _ = (code.constraints.flatMap
        (caiFuCor76MixedPowerExtraRows
          P.palette.right.length namedUnaryLabel)).length := by
      simp [List.length_flatMap, caiFuCor76MixedPowerExtraRows]

/-- The same typed incidence constructor as the one-language
fourth-root compiler, driven by the mixed offset site list. -/
def caiFuCor76MixedPowerLeafCode
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) : RawCode :=
  let sites := caiFuCor76MixedPowerLeafSites baseCount code base
  { edgeCount := base.edgeCount + sites.length
    left := base.left.map (caiFuCor76PowerLeafLeftRow base sites)
    right := base.right.map (caiFuCor76PowerLeafOldRightRow base sites) ++
      List.ofFn fun index : Fin sites.length =>
        { label := 0,
          ports := [caiFuCor76PowerNewEdge base sites.length index] } }

/-- The mixed power leaf code adds one edge per leaf site. -/
@[simp] theorem caiFuCor76MixedPowerLeafCode_edgeCount
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    (caiFuCor76MixedPowerLeafCode baseCount code base).edgeCount =
      base.edgeCount +
        (caiFuCor76MixedPowerLeafSites baseCount code base).length := rfl

/-- The mixed power leaf code has as many left rows as the base code. -/
@[simp] theorem caiFuCor76MixedPowerLeafCode_left_length
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    (caiFuCor76MixedPowerLeafCode baseCount code base).left.length =
      base.left.length := by
  simp [caiFuCor76MixedPowerLeafCode]

/-- The mixed power leaf code adds one right row per leaf site. -/
@[simp] theorem caiFuCor76MixedPowerLeafCode_right_length
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    (caiFuCor76MixedPowerLeafCode baseCount code base).right.length =
      base.right.length +
        (caiFuCor76MixedPowerLeafSites baseCount code base).length := by
  simp [caiFuCor76MixedPowerLeafCode]

/-- The right rows of the mixed power leaf code have the port counts of the base right rows,
    followed by one port for each leaf site. -/
theorem caiFuCor76MixedPowerLeafCode_rightPortLengths
    (baseCount : ℕ) (code : RawInstance) (base : RawCode) :
    (caiFuCor76MixedPowerLeafCode baseCount code base).right.map
        (fun row => row.ports.length) =
      base.right.map (fun row => row.ports.length) ++
        List.replicate
          (caiFuCor76MixedPowerLeafSites baseCount code base).length 1 := by
  simp only [caiFuCor76MixedPowerLeafCode, List.map_append,
    List.map_ofFn, List.map_map]
  congr 1
  · simp [Function.comp_def, caiFuCor76PowerLeafOldRightRow]
  · simp [Function.comp_def, List.ofFn_const]

/-- Physical right arities agree row for row with the selective numeric
printer on a certified virtual mixed source. -/
theorem caiFuCor76MixedPowerLeafCode_sourceRightPortLengths
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (namedUnaryLabel : ℕ)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)) :
    (caiFuCor76MixedPowerLeafCode P.palette.right.length
      input.val.1 input.val.2).right.map
        (fun row => row.ports.length) =
      (caiFuCor76MixedVirtualPowerRewrite
        P.palette.right.length namedUnaryLabel
        input.val.1).constraints.map
          (fun row => row.scope.length) := by
  rw [caiFuCor76MixedPowerLeafCode_rightPortLengths,
    input.rightPortCounts_eq_scopeLengths P
      (languageOfList
        (caiFuCor76MixedVirtualPresentation P table ω).palette.right)]
  simp only [caiFuCor76MixedVirtualPowerRewrite, List.map_append,
    List.map_map]
  simp only [Function.comp_def, caiFuCor76MixedPowerOldRow_scope]
  congr 1
  have hextra : ∀ extra ∈ input.val.1.constraints.flatMap
      (caiFuCor76MixedPowerExtraRows
        P.palette.right.length namedUnaryLabel),
      extra.scope.length = 1 := by
    intro extra hmem
    obtain ⟨row, hrow, hmemExtra⟩ := List.mem_flatMap.mp hmem
    have hrowWell := input.property.wellFormed.constraintWellFormed
      row hrow
    have hgt : P.palette.right.length < row.label := by
      by_contra hnot
      have hle := Nat.not_lt.mp hnot
      simp [caiFuCor76MixedPowerExtraRows,
        caiFuCor76MixedPowerCount_original
          P.palette.right.length row.label hle] at hmemExtra
    have hscope := caiFuCor76MixedVirtual_arity_one_of_gt
      P table ω ⟨row.label, hrowWell.label_lt⟩ hgt
    have hone : row.scope.length = 1 :=
      hrowWell.scopeLength.trans hscope
    have heq : extra =
        { label := namedUnaryLabel, scope := row.scope } :=
      (List.mem_replicate.mp hmemExtra).2
    simpa [heq] using hone
  have hmap :
      (input.val.1.constraints.flatMap
        (caiFuCor76MixedPowerExtraRows
          P.palette.right.length namedUnaryLabel)).map
          (fun row => row.scope.length) =
      List.replicate
        (input.val.1.constraints.flatMap
          (caiFuCor76MixedPowerExtraRows
            P.palette.right.length namedUnaryLabel)).length 1 := by
    have hcongr := List.map_congr_left
      (l := input.val.1.constraints.flatMap
        (caiFuCor76MixedPowerExtraRows
          P.palette.right.length namedUnaryLabel))
      (f := fun row => row.scope.length)
      (g := fun _ => 1) hextra
    simpa using hcongr
  rw [hmap, caiFuCor76MixedPowerLeafSites_length_source
    P table ω namedUnaryLabel input]

end SymPlGH.Bridge
