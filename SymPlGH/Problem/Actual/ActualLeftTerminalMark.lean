module

public import SymPlGH.Problem.Marked.MarkedBoundaryCurrent
public import SymPlGH.Problem.TwoSortedFramed.TwoSortedFramedBoundaryGauge

/-!
# One actual mark on an exposed left port

The mark is a literal field of the original palette. Pinned
evaluation multiplies by its table at that terminal, and a
grade-zero mark preserves every exposed current.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.ResidueBoundaryGadget

open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  (G : ResidueBoundaryGadget R word) (i : Fin n) (v : Fin G.input.graph.val.leftVertices)
  (atPort : G.ports i = .inl v) (mark : Fin P.leftFields.length)

/-- Append a label at the exposed site with the specified port
number. Its original mark word is retained. -/
def addLeftTerminalMark : ResidueBoundaryGadget R word :=
  G.retableOnGraph (fun j => G.input.leftMarks j ++ if j = v then [mark] else [])
    G.input.rightMarks ⟨fun j off => by
      have other : j ≠ v := fun eq => off ⟨i,atPort.trans (congrArg Sum.inl eq.symm)⟩
      simpa only [ite_eq_right other,List.append_nil] using G.legal.1 j off,
        G.legal.2⟩

theorem addLeftTerminalMark_portCurrent (zero : R.left_grade mark = 0) (j : Fin n) :
    (G.addLeftTerminalMark i v atPort mark).portCurrent j = G.portCurrent j := by
  unfold portCurrent ResiduePalette.vertexCurrent
  change R.currentAt (boundaryVertexDegree G.input.graph.val (G.ports j))
    (Sum.elim (fun q => G.input.leftMarks q ++ if q = v then [mark] else []) (fun _ => []) (G.ports j))
    (Sum.elim (fun _ => []) G.input.rightMarks (G.ports j)) = _
  rcases G.ports j with q | q
  · by_cases same : q = v
    · simp only [ResiduePalette.currentAt,Sum.elim_inl,ite_eq_left same,List.map_append,List.map_cons,
        List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,zero,Nat.add_zero]
    · simp only [Sum.elim_inl,ite_eq_right same,List.append_nil]
  · rfl

set_option backward.isDefEq.respectTransparency false in
/-- At a pinned left colour the new graph is the old tensor times
the new table entry at exactly that exposed colour. -/
theorem addLeftTerminalMark_tensor (pins : Fin n → Fin l ⊕ Fin r) (c : Fin l)
    (read : pins i = .inl c) :
    (G.addLeftTerminalMark i v atPort mark).tensor pins =
      P.leftFields.get mark c * G.tensor pins := by
  let H := G.addLeftTerminalMark i v atPort mark
  rw [H.tensor_eq_weightedRead,G.tensor_eq_weightedRead]
  by_cases typed : ∀ i, shoreSide (pins i) = word i
  · simp only [weightedRead,ite_eq_left typed]
    have pin : boundaryLeftPin G.ports pins v = some c := by
      unfold boundaryLeftPin
      rw [← atPort,portState_atPort,read]
      rfl
    let left := fun q x => gradedProductTable P.leftFields (G.input.leftMarks q) x *
      pinIndicator (boundaryLeftPin G.ports pins q) x
    let right := fun q y => gradedProductTable P.rightFields (G.input.rightMarks q) y *
      pinIndicator (boundaryRightPin G.ports pins q) y
    let scale := fun q => if q = v then P.leftFields.get mark c else 1
    have weights (q : Fin G.input.graph.val.leftVertices) (x : Fin l) :
        gradedProductTable P.leftFields (H.input.leftMarks q) x *
          pinIndicator (boundaryLeftPin G.ports pins q) x = scale q * left q x := by
      change gradedProductTable P.leftFields (G.input.leftMarks q ++ if q = v then [mark] else []) x *
        pinIndicator (boundaryLeftPin G.ports pins q) x = _
      by_cases same : q = v
      · subst q
        rw [pin]
        by_cases colour : x = c
        · subst x
          simp [scale,left,pin,gradedProductTable,pinIndicator,mul_comm]
        · simp [scale,left,pin,pinIndicator,colour]
      · simp [scale,left,same]
    change G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) P.block
      (fun q x => gradedProductTable P.leftFields (H.input.leftMarks q) x *
        pinIndicator (boundaryLeftPin G.ports pins q) x) right =
      P.leftFields.get mark c *
        G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) P.block left right
    simp only [weights]
    have factor := weightedBaseValue_mul_vertexScalars G.input.graph.val
      (Classical.choose G.input.graph.property) P.block left right scale (fun _ => 1)
    have scaleProd : (∏ q, scale q) = P.leftFields.get mark c := by
      rw [Finset.prod_eq_single v]
      · simp [scale]
      · intro q _ off
        simp [scale,off]
      · simp
    simpa only [one_mul,Finset.prod_const_one,mul_one,scaleProd] using factor
  · simp only [weightedRead,ite_eq_right typed,mul_zero]

end SymPlGH.TwoSorted.ResidueBoundaryGadget
