module

public import SymPlGH.Paper.AllGraphs.GadgetSubstitution

/-!
# The gadget substitution as a costed reduction on all graphs

A standard-TM2 writer prints, for every edge occurrence of the input graph, the
edges of a private copy of a fixed two-terminal gadget: the terminals are the
endpoints of the occurrence, and the inner vertices of copy `i` are numbered
after the old vertices, `t + k i` for the inner vertex `t`. One query to the
problem of `M` on the substituted graph then answers the problem of the gadget
matrix, so hardness of the gadget matrix on all graphs gives hardness of `M` on
all graphs.
-/

@[expose] public section

namespace SymPlGH.Paper.AllGraphs

open SymPlGH.Problem.GraphMatrix
open SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open SymPlGH.Problem.CSP
open SymPlGH.Reduction.Exact
open SymPlGH.Statement

abbrev N_gadgetSubstitutionProgram := natBitEncoding
abbrev U_gadgetSubstitutionProgram := unaryNatBitEncoding
abbrev C_gadgetSubstitutionProgram := RawConstraint.bitEncoding
abbrev CList_gadgetSubstitutionProgram := listBitEncoding C_gadgetSubstitutionProgram
abbrev RawSource_gadgetSubstitutionProgram := RawInstance.complexityBitEncoding
abbrev RawFields_gadgetSubstitutionProgram := prodBitEncoding U_gadgetSubstitutionProgram CList_gadgetSubstitutionProgram
abbrev EntryInput_gadgetSubstitutionProgram := prodBitEncoding U_gadgetSubstitutionProgram (prodBitEncoding N_gadgetSubstitutionProgram C_gadgetSubstitutionProgram)

/-- Multiplication of a binary natural number by a fixed factor. -/
noncomputable def scaleProgram : ℕ → Program ℕ ℕ N_gadgetSubstitutionProgram N_gadgetSubstitutionProgram
  | 0 => constant N_gadgetSubstitutionProgram N_gadgetSubstitutionProgram 0
  | k + 1 => add.comp ((scaleProgram k).fanout (Program.identity N_gadgetSubstitutionProgram))

@[simp] theorem scaleProgram_run (k x : ℕ) : (scaleProgram k).run x = k * x := by
  induction k with
  | zero => simp [scaleProgram]
  | succ k ih => simp [scaleProgram, ih]; ring

/-- Multiplication of a unary natural number by a fixed factor. -/
noncomputable def scaleUnaryProgram : ℕ → Program ℕ ℕ U_gadgetSubstitutionProgram U_gadgetSubstitutionProgram
  | 0 => constant U_gadgetSubstitutionProgram U_gadgetSubstitutionProgram 0
  | k + 1 => addUnary.comp ((scaleUnaryProgram k).fanout (Program.identity U_gadgetSubstitutionProgram))

@[simp] theorem scaleUnaryProgram_run (k x : ℕ) : (scaleUnaryProgram k).run x = k * x := by
  induction k with
  | zero => simp [scaleUnaryProgram]
  | succ k ih => simp [scaleUnaryProgram, ih, addUnary]; ring

/-- The printed vertex at a gadget vertex: the two endpoints of the occurrence
for the terminals, and `n + (t + k index)` for the inner vertex `t`. -/
def rawGadgetSlot (k n index : ℕ) (constraint : RawConstraint) (s : Fin (k + 2)) : ℕ :=
  (Fin.cons (constraint.scope[0]?.getD 0)
    (Fin.cons (constraint.scope[1]?.getD 0) (fun t : Fin k => n + (t.val + k * index))) :
      Fin (k + 2) → ℕ) s

/-- Print one gadget vertex of one numbered occurrence. -/
noncomputable def rawGadgetSlotProgram (k : ℕ) (s : Fin (k + 2)) :
    Program (ℕ × (ℕ × RawConstraint)) ℕ EntryInput_gadgetSubstitutionProgram N_gadgetSubstitutionProgram :=
  let n := projectFirst U_gadgetSubstitutionProgram (prodBitEncoding N_gadgetSubstitutionProgram C_gadgetSubstitutionProgram)
  let entry := projectSecond U_gadgetSubstitutionProgram (prodBitEncoding N_gadgetSubstitutionProgram C_gadgetSubstitutionProgram)
  let index := (projectFirst N_gadgetSubstitutionProgram C_gadgetSubstitutionProgram).comp entry
  let constraint := (projectSecond N_gadgetSubstitutionProgram C_gadgetSubstitutionProgram).comp entry
  Fin.cons (α := fun _ => Program (ℕ × (ℕ × RawConstraint)) ℕ EntryInput_gadgetSubstitutionProgram N_gadgetSubstitutionProgram)
    ((rawEndpointProgram 0).comp constraint)
    (Fin.cons (α := fun _ => Program (ℕ × (ℕ × RawConstraint)) ℕ EntryInput_gadgetSubstitutionProgram N_gadgetSubstitutionProgram)
      ((rawEndpointProgram 1).comp constraint)
      (fun t : Fin k => add.comp ((unaryToBinary.comp n).fanout
        (add.comp ((constant EntryInput_gadgetSubstitutionProgram N_gadgetSubstitutionProgram t.val).fanout ((scaleProgram k).comp index)))))) s

@[simp] theorem rawGadgetSlotProgram_run (k : ℕ) (s : Fin (k + 2)) (n index : ℕ)
    (constraint : RawConstraint) :
    (rawGadgetSlotProgram k s).run (n, (index, constraint)) =
      rawGadgetSlot k n index constraint s := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun t => ?_) s) s
  · simp [rawGadgetSlotProgram, rawGadgetSlot]
  · simp [rawGadgetSlotProgram, rawGadgetSlot]
  · simp [rawGadgetSlotProgram, rawGadgetSlot]

/-- The raw edges of the copy of the gadget at one numbered occurrence. -/
def rawGadgetCopy {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (n index : ℕ) (constraint : RawConstraint) : List RawConstraint :=
  gadget.map fun e =>
    { label := 0,
      scope := [rawGadgetSlot k n index constraint e.1, rawGadgetSlot k n index constraint e.2] }

/-- Print the copy of the gadget at one numbered occurrence. -/
noncomputable def rawGadgetCopyProgram {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2))) :
    Program (ℕ × (ℕ × RawConstraint)) (List RawConstraint) EntryInput_gadgetSubstitutionProgram CList_gadgetSubstitutionProgram :=
  (listFixedPrograms EntryInput_gadgetSubstitutionProgram C_gadgetSubstitutionProgram (gadget.map fun e =>
      rawEqualityEdgeProgram.comp
        ((rawGadgetSlotProgram k e.1).fanout (rawGadgetSlotProgram k e.2)))).transport
    (fun input => rawGadgetCopy gadget input.1 input.2.1 input.2.2)
    (by
      rintro ⟨n, index, constraint⟩
      simp [rawGadgetCopy])

@[simp] theorem rawGadgetCopyProgram_run {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (n index : ℕ) (constraint : RawConstraint) :
    (rawGadgetCopyProgram gadget).run (n, (index, constraint)) =
      rawGadgetCopy gadget n index constraint := rfl

/-- The raw constraint row of the substituted graph. -/
def rawGadgetConstraints {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2))) (n : ℕ)
    (constraints : List RawConstraint) : List RawConstraint :=
  (constraints.mapIdx fun index constraint => rawGadgetCopy gadget n index constraint).flatten

/-- Print the raw constraint row of the substituted graph. -/
noncomputable def rawGadgetConstraintsProgram {k : ℕ}
    (gadget : List (Fin (k + 2) × Fin (k + 2))) :
    Program (ℕ × List RawConstraint) (List RawConstraint) (prodBitEncoding U_gadgetSubstitutionProgram CList_gadgetSubstitutionProgram) CList_gadgetSubstitutionProgram :=
  (flattenFramedList C_gadgetSubstitutionProgram).comp (indexedRetainedWordRow (rawGadgetCopyProgram gadget))

@[simp] theorem rawGadgetConstraintsProgram_run {k : ℕ}
    (gadget : List (Fin (k + 2) × Fin (k + 2))) (n : ℕ) (constraints : List RawConstraint) :
    (rawGadgetConstraintsProgram gadget).run (n, constraints) =
      rawGadgetConstraints gadget n constraints := by
  simp [rawGadgetConstraintsProgram, rawGadgetConstraints]

/-- The raw vertex count and constraint row of the substituted graph. -/
noncomputable def rawGadgetFieldsProgram {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2))) :
    Program RawInstance (ℕ × List RawConstraint) RawSource_gadgetSubstitutionProgram RawFields_gadgetSubstitutionProgram :=
  let fields := rawIndependentSetSourceFieldsProgram
  let n := (projectFirst U_gadgetSubstitutionProgram CList_gadgetSubstitutionProgram).comp fields
  let constraints := (projectSecond U_gadgetSubstitutionProgram CList_gadgetSubstitutionProgram).comp fields
  let m := (framedListLengthUnary C_gadgetSubstitutionProgram).comp constraints
  let total := addUnary.comp (n.fanout ((scaleUnaryProgram k).comp m))
  let edges := (rawGadgetConstraintsProgram gadget).comp (n.fanout constraints)
  total.fanout edges

@[simp] theorem rawGadgetFieldsProgram_run {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (raw : RawInstance) :
    (rawGadgetFieldsProgram gadget).run raw =
      (raw.variableCount + k * raw.constraints.length,
        rawGadgetConstraints gadget raw.variableCount raw.constraints) := by
  simp [rawGadgetFieldsProgram, addUnary, framedListLengthUnary]

private theorem source_constraints_eq_edge_rows (source : Code) :
    source.val.constraints =
      (edgesOfCode source).map fun edge =>
        ({ label := 0, scope := [edge.1.val, edge.2.val] } : RawConstraint) := by
  have h := congrArg (fun code : Code => code.val.constraints) (ofEdges_edgesOfCode source)
  simpa [ofEdges] using h.symm

/-- The printed vertex of a gadget vertex is the vertex of the substituted
graph. -/
theorem gadgetSlots_val {n m k : ℕ} (edge : Fin n × Fin n) (i : Fin m) (s : Fin (k + 2)) :
    (gadgetSlots edge i s).val =
      rawGadgetSlot k n i { label := 0, scope := [edge.1.val, edge.2.val] } s := by
  refine Fin.cases ?_ (fun s => Fin.cases ?_ (fun t => ?_) s) s
  · simp [gadgetSlots, rawGadgetSlot, gadgetOld]
  · simp [gadgetSlots, rawGadgetSlot, gadgetOld]
  · simp [gadgetSlots, rawGadgetSlot, gadgetInner, finProdFinEquiv]

/-- The raw output of the writer is the substituted graph code. -/
theorem rawGadgetFieldsProgram_eq_semantic {k : ℕ}
    (gadget : List (Fin (k + 2) × Fin (k + 2))) (source : Code) :
    (rawGadgetFieldsProgram gadget).run source.val = (gadgetCode gadget source).val.serialise := by
  rw [rawGadgetFieldsProgram_run]
  unfold gadgetCode
  rw [source_constraints_eq_edge_rows]
  dsimp [ofEdges, RawInstance.serialise]
  simp only [List.length_map]
  congr 1
  · ring
  · simp only [rawGadgetConstraints, gadgetEdges, List.mapIdx_eq_ofFn, List.map_flatten,
      List.map_ofFn, Function.comp_def, rawGadgetCopy, List.map_map,
      gadgetSlots_val, List.get_eq_getElem, List.getElem_map, Fin.getElem_fin]
    apply congrArg List.flatten
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp

/-- The checked standard-TM2 writer of the substituted graph. -/
noncomputable def gadgetQueryProgram {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2))) :
    Program Code Code bitEncoding bitEncoding := by
  have hpoly : PolytimeComputable bitEncoding bitEncoding (gadgetCode gadget) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := fun input : Code => input.val)
      (function := gadgetCode gadget)
      (raw := (rawGadgetFieldsProgram gadget).polytime)
    · intro _; rfl
    · intro source
      change RawFields_gadgetSubstitutionProgram.encode ((rawGadgetFieldsProgram gadget).run source.val) =
        RawFields_gadgetSubstitutionProgram.encode (gadgetCode gadget source).val.serialise
      rw [rawGadgetFieldsProgram_eq_semantic]
  exact Program.ofPolytime _ _ _ hpoly

@[simp] theorem gadgetQueryProgram_run {k : ℕ} (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (source : Code) : (gadgetQueryProgram gadget).run source = gadgetCode gadget source := rfl

/-- One query to the problem of `M` on the substituted graph answers the
problem of the gadget matrix, over any exact presentation. -/
noncomputable def gadgetExactFiniteQuery {d k : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (gadget : List (Fin (k + 2) × Fin (k + 2))) :
    StructuredFiniteQuery bitEncoding bitEncoding P.bitEncoding P.bitEncoding
      (value (gadgetMatrix M gadget)) (value M) where
  queries source := [gadgetCode gadget source]
  recover _ answers := answers[0]?.getD 0
  correct source := by
    simpa only [List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.getD_some] using
      gadgetCode_value M gadget source
  queryProgram := (singletonFramedList bitEncoding).comp (gadgetQueryProgram gadget)
  recoveryProgram := seriesSquareExactRecoveryProgram P
  queryProgram_run source := by simp
  recoveryProgram_run input := by
    rcases input with ⟨source, answers⟩
    exact seriesSquareExactRecoveryProgram_run P source answers

/-- **Hardness through a gadget.** If the gadget matrix of `M` is hard on all
graphs, so is `M`. The gadget need not be planar. -/
theorem graphMatrixStructuredTuringHard_of_gadget {d k : ℕ} (P : Presentation d)
    (M : Matrix (Fin d) (Fin d) P.K) (gadget : List (Fin (k + 2) × Fin (k + 2)))
    (hsource : GraphMatrixStructuredTuringHard P (gadgetMatrix M gadget)) :
    GraphMatrixStructuredTuringHard P M := by
  intro problem
  obtain ⟨outer⟩ := hsource problem
  exact ⟨outer.compOfOracleOutputSize (gadgetExactFiniteQuery P M gadget) []
    (graphMatrixValue_polynomialOutputSize P M)⟩

end SymPlGH.Paper.AllGraphs
