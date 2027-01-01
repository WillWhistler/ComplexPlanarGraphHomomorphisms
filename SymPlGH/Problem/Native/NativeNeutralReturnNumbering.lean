module

public import SymPlGH.Problem.Native.NativeNeutralSeries
public import SymPlGH.Problem.Marked.MarkedBinaryStrip
public import SymPlGH.Problem.Ordered.OrderedMomentSplitRead
public import SymPlGH.Problem.NeutralSupportedPairBank
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge
public import PlanarHom.FisherTrianglePermutation
public import PlanarHom.PlaneDrawingSelectiveReverse

/-!
# Read a native neutral return at its ordered boundary

The two original terminals are exposed in strip order. Numbering
preserves each edge occurrence, every marked private vertex, and
the two terminal degrees. The pinned table stays in the original
presentation field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.NativeNeutralReturn

open SymPlGH PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open SymPlGH.TwoSorted.TwinPhaseCompletionData (nativeColourTag_finSumFinEquiv boundaryVertexDegree)
open scoped Classical BigOperators Matrix

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
variable (g : NativeNeutralReturn P R side)

def boundaryFlip (e : g.Edges) : Bool := !(g.typed.side (g.graph.src e))

/-- Retain all literal vertices and occurrences, orienting the latter
from the left shore to the right shore. -/
def boundaryOccurrence : ShoreOccurrenceGraph (Bool ⊕ g.Private) g.Edges where
  graph := g.graph.reverseWhere g.boundaryFlip
  side := fun v => !(g.typed.side v)
  sourceLeft e := by
    have cross := g.typed.edge_alternating e
    cases src : g.typed.side (g.graph.src e) <;> cases dst : g.typed.side (g.graph.dst e) <;>
      simp_all [boundaryFlip, MultiGraph.reverseWhere]
  targetRight e := by
    have cross := g.typed.edge_alternating e
    cases src : g.typed.side (g.graph.src e) <;> cases dst : g.typed.side (g.graph.dst e) <;>
      simp_all [boundaryFlip, MultiGraph.reverseWhere]

def leftRows : Bool ⊕ g.Private → List (Fin P.leftFields.length) :=
  Sum.elim (fun _ => []) g.left

def rightRows : Bool ⊕ g.Private → List (Fin P.rightFields.length) :=
  Sum.elim (fun _ => []) g.right

private theorem occurrence_degree (v : Bool ⊕ g.Private) :
    letI := g.edgeFinite
    g.boundaryOccurrence.graph.degree v = g.graph.degree v := by
  let _ := g.edgeFinite
  simp only [MultiGraph.degree, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h : g.boundaryFlip e <;> by_cases src : g.graph.src e = v <;>
    by_cases dst : g.graph.dst e = v <;> simp [boundaryOccurrence, MultiGraph.reverseWhere, h, src, dst]

theorem port_side (i : Fin 2) :
    g.boundaryOccurrence.side (binaryStripPorts _ i) = !side := by
  fin_cases i
  · exact congrArg Bool.not g.typed.left_side
  · exact congrArg Bool.not g.typed.right_side

def orderedDrawing : OrderedPortDrawing g.boundaryOccurrence.graph (binaryStripPorts _) := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  let D := binaryStripOrderedDrawing (Classical.choice g.planar.exists_stripDrawing)
  let image : PlaneDrawing g.boundaryOccurrence.graph := D.drawing.reorient g.boundaryFlip (fun _ => rfl) (fun _ => rfl)
  exact ⟨image,D.nonnegative,fun e t h =>
    D.curves e _ (PlaneDrawing.orientedTime_inside (g.boundaryFlip e) t h),D.axis,D.order⟩

def numberedInput : FieldedInput P := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  let G := g.boundaryOccurrence
  exact {
    graph := G.planeInput g.orderedDrawing.drawing
    leftMarks := fun v => g.leftRows (G.vertexNumber.symm (.inl v))
    rightMarks := fun v => g.rightRows (G.vertexNumber.symm (.inr v)) }

theorem numberedInput_law : R.Law g.numberedInput := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  let G := g.boundaryOccurrence
  have residueLeft (a : Bool ⊕ g.Private) (typed : G.side a = false) :
      ((g.leftRows a).map R.left_grade).sum % R.leftOrder = G.graph.degree a % R.leftOrder := by
    have row : g.typed.side a = true := by simpa [G, boundaryOccurrence] using typed
    rw [g.occurrence_degree]
    rcases a with b | v
    · have term : g.typed.side (.inl b) = side := by
        cases b
        · exact g.typed.left_side
        · exact g.typed.right_side
      have degree : R.leftOrder ∣ g.graph.degree (.inl b) := by
        simpa [term.symm.trans row] using g.neutral b
      exact (Nat.zero_mod _).trans (Nat.mod_eq_zero_of_dvd degree).symm
    · have legal := g.legal v
      rw [ite_eq_left row] at legal
      exact legal
  have residueRight (a : Bool ⊕ g.Private) (typed : G.side a = true) :
      ((g.rightRows a).map R.right_grade).sum % R.rightOrder = G.graph.degree a % R.rightOrder := by
    have column : g.typed.side a = false := by simpa [G, boundaryOccurrence] using typed
    rw [g.occurrence_degree]
    rcases a with b | v
    · have term : g.typed.side (.inl b) = side := by
        cases b
        · exact g.typed.left_side
        · exact g.typed.right_side
      have degree : R.rightOrder ∣ g.graph.degree (.inl b) := by
        simpa [term.symm.trans column] using g.neutral b
      exact (Nat.zero_mod _).trans (Nat.mod_eq_zero_of_dvd degree).symm
    · have legal := g.legal v
      rw [column] at legal
      exact legal
  constructor
  · intro v
    let a := G.vertexNumber.symm (Sum.inl v)
    have place : G.vertexNumber a = .inl v := G.vertexNumber.apply_symm_apply _
    have tag := G.vertexNumber_side a
    have degree := G.vertexDegree_numbered a
    rw [place] at tag degree
    change g.numberedInput.graph.val.leftDegree v = G.graph.degree a at degree
    change ((g.leftRows a).map R.left_grade).sum % R.leftOrder =
      g.numberedInput.graph.val.leftDegree v % R.leftOrder
    rw [degree]
    exact residueLeft a tag.symm
  · intro v
    let a := G.vertexNumber.symm (Sum.inr v)
    have place : G.vertexNumber a = .inr v := G.vertexNumber.apply_symm_apply _
    have tag := G.vertexNumber_side a
    have degree := G.vertexDegree_numbered a
    rw [place] at tag degree
    change g.numberedInput.graph.val.rightDegree v = G.graph.degree a at degree
    change ((g.rightRows a).map R.right_grade).sum % R.rightOrder =
      g.numberedInput.graph.val.rightDegree v % R.rightOrder
    rw [degree]
    exact residueRight a tag.symm

/-- The actual return with its false terminal first and true terminal
second, in the boundary convention where the left shore is false. -/
def asOrderedBoundary : ResidueBoundaryGadget R (fun _ : Fin 2 => !side) := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  let G := g.boundaryOccurrence
  exact ⟨g.numberedInput, G.portNumber (binaryStripPorts _),
    fun i => (G.vertexNumber_side _).trans (g.port_side i),
    G.planeInput_ordered g.orderedDrawing,
    ⟨fun v _ => g.numberedInput_law.1 v,fun v _ => g.numberedInput_law.2 v⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The ordered boundary gadget of a neutral return has neutral ports. -/
theorem asOrderedBoundary_neutral : g.asOrderedBoundary.HasNeutralPorts := by
  have neutral (v : ShoreVertices g.numberedInput.graph.val) :
      R.CurrentNeutral (shoreSide v) (R.vertexCurrent g.numberedInput v) := by
    rcases v with v | v
    · change (g.numberedInput.graph.val.leftDegree v : ZMod R.leftOrder) -
        ((g.numberedInput.leftMarks v).map R.left_grade).sum = 0
      exact sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (g.numberedInput_law.1 v).symm)
    · change (g.numberedInput.graph.val.rightDegree v : ZMod R.rightOrder) -
        ((g.numberedInput.rightMarks v).map R.right_grade).sum = 0
      exact sub_eq_zero.mpr ((ZMod.natCast_eq_natCast_iff _ _ _).mpr (g.numberedInput_law.2 v).symm)
  intro i
  let v : ShoreVertices g.numberedInput.graph.val := g.asOrderedBoundary.ports i
  have tag : shoreSide v = !side := g.asOrderedBoundary.typed i
  exact (congrArg (fun b => R.CurrentNeutral b (R.vertexCurrent g.numberedInput v)) tag).mp (neutral v)

set_option backward.isDefEq.respectTransparency false in
/-- Both original physical pins read the exact native return table. -/
theorem asOrderedBoundary_tensor (x y : Colours r l side) :
    g.asOrderedBoundary.tensor ![(colour side x).swap,(colour side y).swap] = g.table x y := by
  let _ := g.privateFinite
  let _ := g.edgeFinite
  let G := g.boundaryOccurrence
  let out := g.asOrderedBoundary
  let W (v : Bool ⊕ g.Private) (a : Fin (l+r)) :=
    Sum.elim (gradedProductTable P.leftFields (g.leftRows v))
      (gradedProductTable P.rightFields (g.rightRows v)) (finSumFinEquiv.symm a)
  let colours : Fin r ⊕ Fin l ≃ Fin (l+r) :=
    (Equiv.sumComm (Fin r) (Fin l)).trans finSumFinEquiv
  let pins : Fin 2 → Fin l ⊕ Fin r := ![(colour side x).swap,(colour side y).swap]
  have left : G.leftWeight G.numbering W = fun v => gradedProductTable P.leftFields (out.input.leftMarks v) := by
    funext v a
    change W (G.vertexNumber.symm (.inl v)) (finSumFinEquiv (.inl a)) = _
    simp only [W, Equiv.symm_apply_apply, Sum.elim_inl]
    rfl
  have right : G.rightWeight G.numbering W = fun v => gradedProductTable P.rightFields (out.input.rightMarks v) := by
    funext v a
    change W (G.vertexNumber.symm (.inr v)) (finSumFinEquiv (.inr a)) = _
    simp only [W, Equiv.symm_apply_apply, Sum.elim_inr]
    rfl
  have read := G.weightedPinnedGraphValue_eq_numbered G.numbering G.vertexNumber_side P.block
    W (binaryStripPorts _) (fun _ => !side) g.port_side pins
  rw [left, right] at read
  change out.tensor pins = _
  rw [out.tensor_eq_weightedRead]
  refine read.symm.trans ?_
  let split := finTwoEquiv.symm.sumCongr (Equiv.refl g.Private)
  let W' (v : Bool ⊕ g.Private) a := sideSupportedWeight (G.side v) (W v) a
  have ports : split ∘ binaryStripPorts g.Private = Sum.inl :=
    funext fun i => congrArg Sum.inl (finTwoEquiv.symm_apply_apply i)
  rw [weightedPinnedGraphValue_reindex (G.graph.reindexEquiv split (Equiv.refl _)) _ W']
  change weightedPinnedGraphValue (G.graph.reindex split (Equiv.refl _)) _
    (W' ∘ split.symm) (split ∘ binaryStripPorts g.Private) (finSumFinEquiv ∘ pins) = _
  rw [ports, weightedPinnedGraphValue_inl]
  unfold NativeNeutralReturn.table ShoreTyped.privateMarkedPhysicalSum
  symm
  apply Fintype.sum_equiv ((Equiv.refl g.Private).arrowCongr colours)
  intro η
  let z := Sum.elim (finSumFinEquiv ∘ pins) (((Equiv.refl g.Private).arrowCongr colours) η)
  have assignment (v : Bool ⊕ g.Private) :
      z (split v) = colours (TwoTerminal.extend (colour side x) (colour side y) η v) := by
    rcases v with b | v
    · cases b <;> rfl
    · rfl
  have oldPrivate (v : g.Private) (z : Fin r ⊕ Fin l) :
      W' (.inr v) (colours z) =
        if sumColourShore z = g.typed.side (.inr v) then
          ShoreTyped.privateMarkWeight P g.left g.right v z else 0 := by
    change sideSupportedWeight (!(g.typed.side (.inr v))) (W (.inr v)) (finSumFinEquiv z.swap) = _
    rw [sideSupportedWeight, nativeColourTag_finSumFinEquiv]
    rcases z with (a | a) <;> cases eq : g.typed.side (.inr v) <;>
      simp [shoreSide, sumColourShore, boolShoreTag, W, leftRows, rightRows,
        gradedProductTable_apply, ShoreTyped.privateMarkWeight]
  have oldPort (b : Bool) : W' (.inl b) (z (split (.inl b))) = 1 := by
    have tag : g.typed.side (.inl b) = side := by
      cases b
      · exact g.typed.left_side
      · exact g.typed.right_side
    rw [assignment]
    dsimp only [W', G, boundaryOccurrence]
    rw [tag]
    cases b <;> cases side <;> simp [sideSupportedWeight, colours, W, leftRows, rightRows,
      boolShoreTag, colour, TwoTerminal.extend, gradedProductTable_apply]
  have kernel (a b : Fin r ⊕ Fin l) :
      symmetricBlock P.block (colours a) (colours b) = symmetricShoreTable (fun j (i : Fin l) => P.block i j) a b := by
    rcases a with (a | a) <;> rcases b with (b | b) <;>
      simp [colours, symmetricBlock, symmetricShoreTable, forwardShoreTable]
  have symmetric (a b : Fin r ⊕ Fin l) :
      symmetricShoreTable (fun j (i : Fin l) => P.block i j) b a = symmetricShoreTable (fun j (i : Fin l) => P.block i j) a b := by
    unfold symmetricShoreTable
    simp [add_comm]
  change _ =
    (∏ v, W' (split.symm v) (z v)) *
      ∏ e, symmetricBlock P.block (z (split (G.graph.src e))) (z (split (G.graph.dst e)))
  have vertexFactor :
      (∏ v, W' (split.symm v) (z v)) =
        ∏ i, if sumColourShore (η i) = g.typed.side (.inr i) then
          ShoreTyped.privateMarkWeight P g.left g.right i (η i) else 0 := by
    rw [← split.prod_comp (fun v => W' (split.symm v) (z v))]
    simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, oldPort, Finset.prod_const_one, one_mul]
    apply Finset.prod_congr rfl
    intro v _
    rw [assignment]
    exact oldPrivate v (η v)
  rw [vertexFactor]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  rw [assignment, assignment, kernel]
  cases h : g.boundaryFlip e
  · simp [G, boundaryOccurrence, MultiGraph.reverseWhere, h]
  · simp [G, boundaryOccurrence, MultiGraph.reverseWhere, h, symmetric]

end SymPlGH.TwoSorted.NativeNeutralReturn
