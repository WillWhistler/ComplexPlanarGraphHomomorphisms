module

public import SymPlGH.Bridge.FiniteNetworkCyclic.FiniteNetworkCyclicSmithIncidenceOffset
public import SymPlGH.Problem.TwoSorted.TwoSortedFlaggedPlaneInput
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.UnaryBoundedConversion
public import SymPlGH.Complexity.Structured.Natural

/-! The fixed-modulus Smith/CRT solver for numerically encoded bipartite incidence systems. -/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Bridge.FiniteNetworkCyclicSmith
open scoped Matrix

abbrev N_twoSortedIncidenceOffset := natBitEncoding
private abbrev U := unaryNatBitEncoding
abbrev TwoSortedIncidenceOffset.W := listBitEncoding N_twoSortedIncidenceOffset
open TwoSortedIncidenceOffset
abbrev Endpoint := prodBitEncoding N_twoSortedIncidenceOffset N_twoSortedIncidenceOffset
abbrev TwoSortedIncidenceOffset.Edges := listBitEncoding Endpoint
abbrev Row_twoSortedIncidenceOffset := prodBitEncoding W N_twoSortedIncidenceOffset
abbrev Rows_twoSortedIncidenceOffset := listBitEncoding Row_twoSortedIncidenceOffset

/-- The numeric graph and its two literal target rows. -/
abbrev IncidenceDeficitInput := GraphCode × (List ℕ × List ℕ)

/-- The bit encoding of `IncidenceDeficitInput`. -/
noncomputable abbrev incidenceDeficitInputBits : BitEncoding IncidenceDeficitInput :=
  prodBitEncoding graphNumericEncoding (prodBitEncoding W W)

def incidenceCoefficient (modulus : ℕ) (right : Bool) (vertex : ℕ)
    (edge : ℕ × ℕ) : ℕ :=
  if (if right then edge.2 else edge.1) = vertex then 1 % modulus else 0

/-- A coefficient is one precisely at the endpoint in the selected
shore. The fixed modulus determines its canonical representative. -/
noncomputable def incidenceCoefficientProgram (modulus : ℕ) (right : Bool) :
    Program (ℕ × (ℕ × ℕ)) ℕ (prodBitEncoding N_twoSortedIncidenceOffset Endpoint) N_twoSortedIncidenceOffset := by
  let vertex := projectFirst N_twoSortedIncidenceOffset Endpoint
  let edge := projectSecond N_twoSortedIncidenceOffset Endpoint
  let endpoint := (if right then projectSecond N_twoSortedIncidenceOffset N_twoSortedIncidenceOffset else projectFirst N_twoSortedIncidenceOffset N_twoSortedIncidenceOffset).comp edge
  let incident := equal.comp (endpoint.fanout vertex)
  let one := constant (prodBitEncoding N_twoSortedIncidenceOffset Endpoint) N_twoSortedIncidenceOffset (1 % modulus)
  let zero := constant (prodBitEncoding N_twoSortedIncidenceOffset Endpoint) N_twoSortedIncidenceOffset 0
  exact (selectByBool N_twoSortedIncidenceOffset).comp (incident.fanout (one.fanout zero))

private theorem incidenceCoefficientProgram_run (modulus : ℕ) (right : Bool)
    (vertex : ℕ) (edge : ℕ × ℕ) :
    (incidenceCoefficientProgram modulus right).run (vertex, edge) =
      incidenceCoefficient modulus right vertex edge := by
  cases right <;> simp [incidenceCoefficientProgram, incidenceCoefficient]

noncomputable def incidenceDeficitRowProgram (modulus : ℕ) (right : Bool) :
    Program (List (ℕ × ℕ) × (ℕ × ℕ)) (List ℕ × ℕ)
      (prodBitEncoding Edges Endpoint) Row_twoSortedIncidenceOffset := by
  let edges := projectFirst Edges Endpoint
  let item := projectSecond Edges Endpoint
  let vertex := (projectFirst N_twoSortedIncidenceOffset N_twoSortedIncidenceOffset).comp item
  let deficit := (projectSecond N_twoSortedIncidenceOffset N_twoSortedIncidenceOffset).comp item
  let coeffs := (retainedWordRow (incidenceCoefficientProgram modulus right)).comp
    (vertex.fanout edges)
  exact coeffs.fanout deficit

private theorem incidenceDeficitRowProgram_run (modulus : ℕ) (right : Bool)
    (edges : List (ℕ × ℕ)) (i target : ℕ) :
    (incidenceDeficitRowProgram modulus right).run (edges, (i, target)) =
      (edges.map (incidenceCoefficient modulus right i), target) := by
  simp [incidenceDeficitRowProgram, retainedWordRow_run, incidenceCoefficientProgram_run]

noncomputable def incidenceDeficitRowsProgram (modulus : ℕ) (right : Bool) :
    Program (List (ℕ × ℕ) × List ℕ) (List (List ℕ × ℕ))
      (prodBitEncoding Edges W) Rows_twoSortedIncidenceOffset :=
  (retainedWordRow (incidenceDeficitRowProgram modulus right)).comp
    ((projectFirst Edges W).fanout ((enumerateFramedList N_twoSortedIncidenceOffset).comp (projectSecond Edges W)))

private theorem incidenceDeficitRowsProgram_run (modulus : ℕ) (right : Bool)
    (edges : List (ℕ × ℕ)) (targets : List ℕ) :
    (incidenceDeficitRowsProgram modulus right).run (edges, targets) =
      targets.mapIdx fun i target => (edges.map (incidenceCoefficient modulus right i), target) := by
  simp only [incidenceDeficitRowsProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, retainedWordRow_run, enumerateFramedList_run]
  simp only [List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]
  apply congrArg List.ofFn
  funext i
  exact incidenceDeficitRowProgram_run modulus right edges i.val (targets.get i)

/-- Each variable is one physical edge occurrence. Every row contains
its canonical incidence coefficients and the supplied residue. -/
def incidenceDeficitDenseWord (modulus : ℕ) (input : IncidenceDeficitInput) :
    DenseResidueInput :=
  (input.1.edges.length,
    (input.2.1.mapIdx fun i target => (input.1.edges.map (incidenceCoefficient modulus false i), target)) ++
    (input.2.2.mapIdx fun i target => (input.1.edges.map (incidenceCoefficient modulus true i), target)))

/-- The polynomial-time program sending `input` to `incidenceDeficitDenseWord modulus input`. -/
noncomputable def incidenceDeficitDenseWordProgram (modulus : ℕ) :
    Program IncidenceDeficitInput DenseResidueInput
      incidenceDeficitInputBits denseResidueInputBits := by
  let graph := projectFirst graphNumericEncoding (prodBitEncoding W W)
  let targets := projectSecond graphNumericEncoding (prodBitEncoding W W)
  let edges := GraphCode.edgeRowsProgram.comp graph
  let left := (incidenceDeficitRowsProgram modulus false).comp
    (edges.fanout ((projectFirst W W).comp targets))
  let right := (incidenceDeficitRowsProgram modulus true).comp
    (edges.fanout ((projectSecond W W).comp targets))
  let all := (appendFramedList Row_twoSortedIncidenceOffset).comp (left.fanout right)
  exact (((framedListLengthUnary Endpoint).comp edges).fanout all)

/-- Running `incidenceDeficitDenseWordProgram` on `input` returns `incidenceDeficitDenseWord
    modulus input`. -/
@[simp] theorem incidenceDeficitDenseWordProgram_run (modulus : ℕ) (input : IncidenceDeficitInput) :
    (incidenceDeficitDenseWordProgram modulus).run input = incidenceDeficitDenseWord modulus input := by
  simp [incidenceDeficitDenseWordProgram, incidenceDeficitDenseWord,
    incidenceDeficitRowsProgram_run]

/-- The unsigned incidence matrix with the left rows before the right
rows. Column indices agree with the original edge list. -/
def GraphCode.residueIncidenceMatrix (g : GraphCode) (M : ℕ) :
    Matrix (Fin (g.leftVertices + g.rightVertices)) (Fin g.edges.length) (ZMod M) :=
  fun row edge => Fin.addCases
    (fun v : Fin g.leftVertices => if (g.edges.get edge).1 = v.val then 1 else 0)
    (fun v : Fin g.rightVertices => if (g.edges.get edge).2 = v.val then 1 else 0) row

private theorem map_eq_ofFn_get {α β : Type*} (f : α → β) (items : List α) :
    items.map f = List.ofFn (fun j => f (items.get j)) := by
  change items.map f = List.ofFn (f ∘ items.get)
  rw [← List.map_ofFn, List.ofFn_get]

/-- The deficit word is the dense residue word of the incidence matrix and the residues. -/
theorem incidenceDeficitDenseWord_eq (g : GraphCode) (M : ℕ)
    (left : Fin g.leftVertices → ZMod M) (right : Fin g.rightVertices → ZMod M) :
    incidenceDeficitDenseWord M (g, residueVectorWord left, residueVectorWord right) =
      denseResidueWord (g.residueIncidenceMatrix M) (Fin.addCases left right) := by
  simp only [incidenceDeficitDenseWord, denseResidueWord, residueVectorWord, List.ofFn_add]
  congr 1
  apply congrArg₂ (· ++ ·)
  · simp only [List.mapIdx_eq_ofFn, List.length_ofFn, List.get_ofFn,
      Fin.cast_cast, Fin.cast_eq_self]
    apply congrArg List.ofFn
    funext i
    change
      (g.edges.map (incidenceCoefficient M false i), (left i).val) =
        (List.ofFn (fun j => (g.residueIncidenceMatrix M (i.castAdd _) j).val),
          ZMod.val (Fin.addCases left right (i.castAdd g.rightVertices)))
    simp only [Fin.addCases_left, Prod.mk.injEq, and_true]
    rw [map_eq_ofFn_get]
    apply congrArg List.ofFn
    funext e
    simp only [incidenceCoefficient, Bool.false_eq_true, ite_false,
      GraphCode.residueIncidenceMatrix, Fin.addCases_left]
    split <;> simp_all [ZMod.val_one_eq_one_mod]
  · simp only [List.mapIdx_eq_ofFn, List.length_ofFn, List.get_ofFn,
      Fin.cast_cast, Fin.cast_eq_self]
    apply congrArg List.ofFn
    funext i
    simp only [Fin.addCases_right, Prod.mk.injEq, and_true]
    rw [map_eq_ofFn_get]
    apply congrArg List.ofFn
    funext e
    simp only [incidenceCoefficient, ite_true, GraphCode.residueIncidenceMatrix, Fin.addCases_right]
    split <;> simp_all [ZMod.val_one_eq_one_mod]

/-- Return one paid residue per edge occurrence of the supplied
numeric graph. -/
noncomputable def incidenceDeficitOffsetProgram (M : ℕ) (hM : 0 < M) :
    Program IncidenceDeficitInput (Option (List ℕ)) incidenceDeficitInputBits
      (optionBitEncoding W) :=
  (denseResidueOffsetProgram M hM).comp (incidenceDeficitDenseWordProgram M)

/-- The offset program fails exactly when the residue incidence system has no solution. -/
theorem incidenceDeficitOffsetProgram_none_iff {M : ℕ} (hM : 0 < M) (g : GraphCode)
    (left : Fin g.leftVertices → ZMod M) (right : Fin g.rightVertices → ZMod M) :
    (incidenceDeficitOffsetProgram M hM).run
      (g, residueVectorWord left, residueVectorWord right) = none ↔
      ¬ ∃ x, (g.residueIncidenceMatrix M).mulVec x = Fin.addCases left right := by
  simp only [incidenceDeficitOffsetProgram, Program.comp_run, incidenceDeficitDenseWordProgram_run,
    incidenceDeficitDenseWord_eq]
  exact denseResidueOffsetProgram_none_iff hM _ _

/-- A word returned by the offset program has one entry below `M` per edge and solves the residue
    incidence system. -/
theorem incidenceDeficitOffsetProgram_some_solution {M : ℕ} (hM : 0 < M) (g : GraphCode)
    (left : Fin g.leftVertices → ZMod M) (right : Fin g.rightVertices → ZMod M)
    (word : List ℕ)
    (hword : (incidenceDeficitOffsetProgram M hM).run
      (g, residueVectorWord left, residueVectorWord right) = some word) :
    word.length = g.edges.length ∧ (∀ entry ∈ word, entry < M) ∧
      (g.residueIncidenceMatrix M).mulVec (residueWordVector M g.edges.length word) =
        Fin.addCases left right := by
  simp only [incidenceDeficitOffsetProgram, Program.comp_run, incidenceDeficitDenseWordProgram_run,
    incidenceDeficitDenseWord_eq] at hword
  exact denseResidueOffsetProgram_some_solution hM _ _ word hword

end SymPlGH.TwoSorted
