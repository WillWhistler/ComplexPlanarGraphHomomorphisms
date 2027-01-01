module

public import SymPlGH.Problem.Marked.MarkedBinaryStrip
public import SymPlGH.Problem.TwoSorted.TwoSortedOccurrenceValues
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge
public import SymPlGH.Problem.TwoSorted.TwoSortedOrderedSwapTensor
public import PlanarHom.PlanarFaces

/-!
# An original marked parallel leaf

One private vertex carries the supplied mark word. The opposite
unmarked vertex is the only exposed port and keeps the full bundle
degree as its current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedParallelLeaf

open PlanarHom PlanarHom.MultiGraph
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree nativeColourTag nativeColourTag_finSumFinEquiv)
open scoped Classical BigOperators

abbrev MarkedMarkedParallelLeaf.Vertex := Bool ⊕ Empty
open MarkedMarkedParallelLeaf

def MarkedMarkedParallelLeaf.occurrence (degree : ℕ) : ShoreOccurrenceGraph Vertex (Fin degree) where
  graph := TwoTerminal.parallelEdges degree
  side := Sum.elim id Empty.elim
  sourceLeft _ := rfl
  targetRight _ := rfl

def MarkedMarkedParallelLeaf.ports : Fin 1 ↪ Vertex :=
  ⟨fun _ => .inl true,fun _ _ _ => Subsingleton.elim _ _⟩

def MarkedMarkedParallelLeaf.orderedDrawing (degree : ℕ) : OrderedPortDrawing (occurrence degree).graph ports where
  drawing := (binaryStripOrderedDrawing (TwoTerminal.StripDrawing.parallelEdges degree)).drawing
  nonnegative := (binaryStripOrderedDrawing (TwoTerminal.StripDrawing.parallelEdges degree)).nonnegative
  curves := (binaryStripOrderedDrawing (TwoTerminal.StripDrawing.parallelEdges degree)).curves
  axis _ := (binaryStripOrderedDrawing (TwoTerminal.StripDrawing.parallelEdges degree)).axis 1
  order i j h := (False.elim ((ne_of_lt h) (Subsingleton.elim i j)))

theorem inverse_site (degree : ℕ) (v : ShoreVertices (occurrence degree).code) :
    (occurrence degree).vertexNumber.symm v = .inl (shoreSide v) := by
  let O := occurrence degree
  have side := (O.vertexNumber_side (O.vertexNumber.symm v)).symm
  rw [O.vertexNumber.apply_symm_apply] at side
  cases h : O.vertexNumber.symm v with
  | inl b =>
    rw [h] at side
    change b = shoreSide v at side
    exact congrArg Sum.inl side
  | inr a => exact a.elim

theorem MarkedMarkedParallelLeaf.occurrence_degree (degree : ℕ) (b : Bool) :
    (occurrence degree).graph.degree (.inl b) = degree := by
  cases b <;> simp [occurrence,TwoTerminal.parallelEdges,MultiGraph.degree]

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

/-- Construct the right outlet of a left site carrying a legal word
of the original palette, joined by exactly the printed degree. -/
def ofLeftWord (degree : ℕ) (word : List (Fin P.leftFields.length))
    (legal : (word.map R.left_grade).sum ≡ degree [MOD R.leftOrder]) :
    ResidueBoundaryGadget R (fun _ : Fin 1 => true) := by
  let O := occurrence degree
  refine ⟨⟨O.planeInput (orderedDrawing degree).drawing,fun _ => word,fun _ => []⟩,
    O.portNumber ports,fun _ => O.vertexNumber_side (.inl true),
    O.planeInput_ordered (orderedDrawing degree),?_⟩
  constructor
  · intro v _
    have numbered := O.vertexDegree_numbered (O.vertexNumber.symm (.inl v))
    rw [O.vertexNumber.apply_symm_apply, inverse_site] at numbered
    change O.code.leftDegree v = O.graph.degree (.inl false) at numbered
    rw [occurrence_degree] at numbered
    exact (show (word.map R.left_grade).sum % R.leftOrder = degree % R.leftOrder from legal).trans
      (congrArg (· % R.leftOrder) numbered).symm
  · intro v off
    apply (off ⟨0,?_⟩).elim
    change O.vertexNumber (.inl true) = .inr v
    have read := inverse_site degree (.inr v)
    change O.vertexNumber.symm (.inr v) = .inl true at read
    rw [← read, O.vertexNumber.apply_symm_apply]

/-- The left parallel leaf has unmarked terminals. -/
theorem ofLeftWord_unmarked (degree word legal) :
    (ofLeftWord R degree word legal).UnmarkedTerminals := by
  constructor
  · intro v atPort
    obtain ⟨i,hi⟩ := atPort
    have typed := (ofLeftWord R degree word legal).typed i
    rw [hi] at typed
    exact (Bool.false_ne_true typed).elim
  · intro _ _
    rfl

/-- The port vertex of the left parallel leaf has the given degree. -/
theorem ofLeftWord_degree (degree word legal) :
    boundaryVertexDegree (ofLeftWord R degree word legal).input.graph.val
      ((ofLeftWord R degree word legal).ports 0) = degree :=
  ((occurrence degree).vertexDegree_numbered (.inl true)).trans (occurrence_degree degree true)

private def pairAssignments (D : Type) : (Vertex → D) ≃ D × D where
  toFun a := (a (.inl false),a (.inl true))
  invFun p := Sum.elim (fun b => if b then p.2 else p.1) Empty.elim
  left_inv a := by
    funext v
    rcases v with b | e
    · cases b <;> rfl
    · exact e.elim
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pinned value is the mark vector multiplied by the bundle
power of the original interaction, in the specified coefficient field. -/
theorem ofLeftWord_tensor (degree word legal) (y : Fin r) :
    (ofLeftWord R degree word legal).tensor (fun _ => .inr y) =
      ∑ x, gradedProductTable P.leftFields word x * P.block x y ^ degree := by
  let O := occurrence degree
  let G := ofLeftWord R degree word legal
  let read (_ : Vertex) : Fin (l+r) → P.field.K := fun a =>
    Sum.elim (gradedProductTable P.leftFields word) (fun _ => 1) (finSumFinEquiv.symm a)
  have left : O.leftWeight O.numbering read =
      fun v => gradedProductTable P.leftFields (G.input.leftMarks v) := by
    funext v x
    simp only [O,ShoreOccurrenceGraph.leftWeight,read,Equiv.symm_apply_apply,Sum.elim_inl]
    rfl
  have right : O.rightWeight O.numbering read =
      fun v => gradedProductTable P.rightFields (G.input.rightMarks v) := by
    funext v z
    simp only [O,ShoreOccurrenceGraph.rightWeight,read,Equiv.symm_apply_apply,Sum.elim_inr]
    rfl
  have exactRead := O.weightedPinnedGraphValue_eq_numbered O.numbering O.vertexNumber_side P.block
    read ports (fun _ => true) (fun _ => rfl) (fun _ => .inr y)
  rw [left,right] at exactRead
  have physicalRead : G.tensor (fun _ => .inr y) =
      weightedPinnedGraphValue O.graph (symmetricBlock P.block)
        (fun v => sideSupportedWeight (O.side v) (read v)) ports (finSumFinEquiv ∘ fun _ => .inr y) := by
    rw [G.tensor_eq_weightedRead]
    exact exactRead.symm
  change G.tensor (fun _ => .inr y) = _
  rw [physicalRead]
  unfold weightedPinnedGraphValue
  have tagL (x : Fin l) : nativeColourTag (Fin.castAdd r x) = 0 :=
    nativeColourTag_finSumFinEquiv (.inl x)
  have tagR (x : Fin r) : nativeColourTag (Fin.natAdd l x) = 1 :=
    nativeColourTag_finSumFinEquiv (.inr x)
  calc
    _ = ∑ p : Fin (l+r) × Fin (l+r),
        (if p.2 = finSumFinEquiv (.inr y) then 1 else 0) *
          (sideSupportedWeight false (read (.inl false)) p.1 *
            sideSupportedWeight true (read (.inl true)) p.2) *
          symmetricBlock P.block p.1 p.2 ^ degree := by
      refine Finset.sum_equiv (pairAssignments _) (fun _ => by simp) ?_
      intro a _
      have sideAt (b : Bool) : O.side (.inl b) = b := rfl
      have sourceAt (e : Fin degree) : O.graph.src e = .inl false := rfl
      have targetAt (e : Fin degree) : O.graph.dst e = .inl true := rfl
      simp [Fintype.prod_sum_type,ports,pairAssignments,sideAt,sourceAt,targetAt,mul_comm]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      have oneRight (a : Fin (l+r)) :
          (∑ b : Fin (l+r),
            (if b = finSumFinEquiv (.inr y) then 1 else 0) *
              (sideSupportedWeight false (read (.inl false)) a *
                sideSupportedWeight true (read (.inl true)) b) *
              symmetricBlock P.block a b ^ degree) =
            sideSupportedWeight false (read (.inl false)) a *
              symmetricBlock P.block a (finSumFinEquiv (.inr y)) ^ degree := by
        rw [Finset.sum_eq_single (finSumFinEquiv (.inr y))]
        · simp [read,sideSupportedWeight,tagR,boolShoreTag]
        · intro b _ other
          rw [ite_eq_right other,zero_mul,zero_mul]
        · simp
      simp_rw [oneRight]
      rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      simp [read,sideSupportedWeight,tagL,tagR,boolShoreTag]

/-- The opposite orientation places the same word at an original
right site and exposes its left outlet. -/
def ofRightWord (degree : ℕ) (word : List (Fin P.rightFields.length))
    (legal : (word.map R.right_grade).sum ≡ degree [MOD R.rightOrder]) :
    ResidueBoundaryGadget R (fun _ : Fin 1 => false) :=
  (ofLeftWord R.transpose degree word legal).swapShores (fun _ => rfl)

/-- The right parallel leaf has unmarked terminals. -/
theorem ofRightWord_unmarked (degree word legal) :
    (ofRightWord R degree word legal).UnmarkedTerminals := by
  constructor
  · intro _ _
    rfl
  · intro v atPort
    obtain ⟨i,hi⟩ := atPort
    have typed := (ofRightWord R degree word legal).typed i
    rw [hi] at typed
    exact (Bool.false_ne_true typed.symm).elim

/-- The port vertex of the right parallel leaf has the given degree. -/
theorem ofRightWord_degree (degree word legal) :
    boundaryVertexDegree (ofRightWord R degree word legal).input.graph.val
      ((ofRightWord R degree word legal).ports 0) = degree := by
  let L := ofLeftWord R.transpose degree word legal
  let G := ofRightWord R degree word legal
  have keep := L.input.graph.swapShoresIncidence.degree_eq (L.ports 0)
  rw [MultiGraph.degree_reverse] at keep
  have ordered (v : ShoreVertices L.input.graph.val) :
      boundaryVertexDegree L.input.graph.val v =
        (PlanarCounting.Statement.toPlanarHomGraph (L.input.graph.val.toGraph
          (Classical.choose L.input.graph.property))).degree v := by
    cases v with
    | inl v => exact L.input.graph.val.leftDegree_eq_multigraphDegree (Classical.choose L.input.graph.property) v
    | inr v => exact L.input.graph.val.rightDegree_eq_multigraphDegree (Classical.choose L.input.graph.property) v
  have reversed (v : ShoreVertices G.input.graph.val) :
      boundaryVertexDegree G.input.graph.val v =
        (PlanarCounting.Statement.toPlanarHomGraph (G.input.graph.val.toGraph
          (Classical.choose G.input.graph.property))).degree v := by
    cases v with
    | inl v => exact G.input.graph.val.leftDegree_eq_multigraphDegree (Classical.choose G.input.graph.property) v
    | inr v => exact G.input.graph.val.rightDegree_eq_multigraphDegree (Classical.choose G.input.graph.property) v
  exact (reversed _).trans (keep.trans ((ordered _).symm.trans (ofLeftWord_degree R.transpose degree word legal)))

/-- The right parallel leaf pinned to the left colour `x` has tensor `∑_y f(y) · block(x,
    y)^degree`, where `f` is the graded product table of the right fields along the word. -/
theorem ofRightWord_tensor (degree word legal) (x : Fin l) :
    (ofRightWord R degree word legal).tensor (fun _ => .inl x) =
      ∑ y, gradedProductTable P.rightFields word y * P.block x y ^ degree := by
  exact ((ofLeftWord R.transpose degree word legal).swapShores_tensor (fun _ => rfl) (fun _ => .inr x)).trans
    (ofLeftWord_tensor R.transpose degree word legal x)

end SymPlGH.TwoSorted.MarkedParallelLeaf
