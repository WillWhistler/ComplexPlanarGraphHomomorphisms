module

public import SymPlGH.Hardness.Sorted.CyclesExtractBatch
public import SymPlGH.Hardness.Sorted.CyclesExtractCSP
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPRawPlanarIncidenceSource

/-!
# The printed batch of a checked source

See Lemma 27.12. On a checked planar incidence source the
numbered incidence code is the code of a numbering of the instance. The
printer reads its variable rows, its constraint rows labelled by the
constraint labels (which is the labelled code `labelledCode`) and its
edge count (`srcL_eq`, `labelRowsN_eq`, `srcE_eq`); so every printed word is
the numeric form of the reordered query code of the labelled code
(`queriesN_eq`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH SymPlGH.Statement SymPlGH.Bridge SymPlGH.Problem SymPlGH.Problem.CSP

variable (P : Presentation 2) (L : WeightedLanguage P.K 2)
  (input : FixedLanguageRawPlanarIncidenceSource P L)

/-- The instance of a checked source. -/
abbrev inI : WeightedInstance P.K 2 := input.val.1.denoteWeighted L input.property.wellFormed

/-- The numbering of a checked source. -/
abbrev inNum : BooleanCSPIncidenceCodeOrder (inI P L input) :=
  (physicalRawAcceptedPlanarIncidenceInput L input.val.1 input.property.wellFormed
    (rawIncidenceCSPPhysicalWordProgram.run input.val).2 input.property.rotationAccepted
    input.property.planar).numbering

/-- The constraint labels. -/
def inLab (c : (inI P L input).Constraint) : ℕ := (input.val.1.constraints.get c).label

/-- The labelled incidence code of a checked source. -/
abbrev inCode : RawCode := labelledCode (inI P L input) (inNum P L input) (inLab P L input)

/-- The code of a checked source is the raw code of its numbering. -/
theorem inCode_eq : input.val.2 = (inNum P L input).rawCode (inI P L input) :=
  input.code_eq_embedding P L

/-- The numbering indexes the constraints in their given order. -/
theorem constraintIndex_eq (c : (inI P L input).Constraint) :
    ((inNum P L input).constraintIndex c).val = c.val := rfl

/-- The printed right rows of a checked source are the numeric rows of the raw code. -/
theorem srcR_eq : srcR input.val = ((inNum P L input).rawCode (inI P L input)).right.map Row.toNumeric := by
  unfold srcR
  rw [inCode_eq P L input]

/-- The printed left rows of a checked source are the numeric rows of its code. -/
theorem srcL_eq : srcL input.val = (inCode P L input).left.map Row.toNumeric := by
  unfold srcL
  rw [inCode_eq P L input]
  simp only [inCode, labelledCode, RawCode.mapRowLabels, List.map_map]
  refine List.map_congr_left fun r hr => ?_
  have h0 : r.label = 0 := by
    have hr' : r ∈ (List.ofFn fun row : Fin (Fintype.card (inI P L input).Variable) =>
        ({ label := 0
           ports := List.ofFn fun port : Fin ((inNum P L input).variableArity (inI P L input) row) =>
            (inNum P L input).occurrenceIndex
              (((inNum P L input).localIndex ((inNum P L input).variableIndex.symm row)).symm port).1 } :
              Row ((inNum P L input).rawCode (inI P L input)).edgeCount)) := hr
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hr'
    rfl
  simp [Row.toNumeric, Row.mapLabel, h0]

/-- The head of the list of a nonempty tuple is its first entry. -/
theorem ofFn_head?_pos {α : Type} {n : ℕ} (f : Fin n → α) (h : 0 < n) :
    (List.ofFn f).head? = some (f ⟨0, h⟩) := by
  cases n with
  | zero => omega
  | succ n => simp [List.ofFn_succ]

/-- The list of a tuple is empty exactly when its length is zero. -/
theorem ofFn_isEmpty {α : Type} {n : ℕ} (f : Fin n → α) : (List.ofFn f).isEmpty = decide (n = 0) := by
  cases n <;> simp [List.ofFn_succ]

/-- The label read by the labelled code on a constraint row. -/
theorem portLabel_rawRight (k : Fin ((inNum P L input).rawCode (inI P L input)).right.length) :
    portLabel (inI P L input) (inNum P L input) (inLab P L input)
        (((inNum P L input).rawCode (inI P L input)).right.get k) =
      if (((inNum P L input).rawCode (inI P L input)).right.get k).ports.isEmpty then 0
      else (input.val.1.constraints.map (·.label)).getD k.val 0 := by
  have : CharZero P.K := algebraRat.charZero P.K
  have hports := rawCode_right_ports (inI P L input) (inNum P L input) k
  set c := (inNum P L input).constraintIndex.symm
    (Fin.cast ((inNum P L input).rowCounts (inI P L input)).2 k) with hcdef
  have hc : c.val = k.val := by
    have h := constraintIndex_eq P L input c
    have h2 : (inNum P L input).constraintIndex c =
        Fin.cast ((inNum P L input).rowCounts (inI P L input)).2 k := Equiv.apply_symm_apply _ _
    rw [h2] at h
    simp only [Fin.val_cast] at h
    omega
  set row := ((inNum P L input).rawCode (inI P L input)).right.get k
  unfold portLabel
  by_cases h0 : (inNum P L input).constraintArity (inI P L input)
      (Fin.cast ((inNum P L input).rowCounts (inI P L input)).2 k) = 0
  · have hnil : row.ports = [] := hports.trans (List.ofFn_eq_nil_iff.mpr h0)
    rw [hnil]
    rfl
  · have hpos : 0 < (inI P L input).arity c := Nat.pos_of_ne_zero h0
    have hhead : row.ports.head? = some ((inNum P L input).occurrenceIndex ⟨c, ⟨0, hpos⟩⟩) :=
      (congrArg List.head? hports).trans (ofFn_head?_pos _ hpos)
    have hne : row.ports.isEmpty = false := by
      have h1 := (congrArg List.isEmpty hports).trans (ofFn_isEmpty _)
      rw [h1]
      simpa using h0
    rw [hhead, hne]
    simp only [Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
    simp only [inLab, List.getD_eq_getElem?_getD, List.getElem?_map]
    rw [List.getElem?_eq_getElem (by rw [← hc]; exact c.isLt)]
    simp only [Option.map_some, Option.getD_some]
    congr 2

/-- **The labelled constraint rows** printed from a checked source. -/
theorem labelRowsN_eq :
    labelRowsN (srcR input.val) (srcLabs input.val) = (inCode P L input).right.map Row.toNumeric := by
  rw [srcR_eq]
  unfold labelRowsN
  apply List.ext_getElem (by simp [inCode, labelledCode, RawCode.mapRowLabels])
  intro k h1 h2
  have hk : k < ((inNum P L input).rawCode (inI P L input)).right.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  have hrow : (inCode P L input).right[k]'(by simpa [inCode, labelledCode, RawCode.mapRowLabels] using hk) =
      (((inNum P L input).rawCode (inI P L input)).right[k]'hk).mapLabel
        (fun _ => portLabel (inI P L input) (inNum P L input) (inLab P L input)
          (((inNum P L input).rawCode (inI P L input)).right[k]'hk)) := by
    simp [inCode, labelledCode, RawCode.mapRowLabels]
  rw [hrow]
  have hp := portLabel_rawRight P L input ⟨k, hk⟩
  simp only [List.get_eq_getElem] at hp
  simp only [Row.toNumeric, Row.mapLabel, hp, List.isEmpty_map]
  rfl

/-- The printed edge count of a checked source is the edge count of its code. -/
theorem srcE_eq : srcE input.val = (inCode P L input).edgeCount := by
  unfold srcE
  rw [srcL_eq]
  have h := length_of_count_eq_one _ (labelledCode_left_count (inI P L input) (inNum P L input) (inLab P L input))
  refine Eq.trans ?_ h
  simp only [sidePorts, List.map_map, List.length_flatten, List.length_flatMap]
  congr 1
  refine List.map_congr_left fun r _ => ?_
  simp [Row.toNumeric]

/-- **The printed batch of a checked source** is the batch of numeric forms
of the reordered query codes of its labelled incidence code. -/
theorem queriesN_eq (B m : ℕ) :
    queriesN B m input.val = (List.range (sampleCount m input.val)).map fun j =>
      (queryCodeR B (inCode P L input)
        (labelledCode_left_count (inI P L input) (inNum P L input) (inLab P L input)) (j + 1)).toNumeric := by
  unfold queriesN
  refine List.map_congr_left fun j _ => ?_
  rw [queryCodeR_toNumeric, labelRowsN_eq, srcE_eq, srcL_eq]


end SymPlGH.Hardness.Sorted.Cycles.Extract
