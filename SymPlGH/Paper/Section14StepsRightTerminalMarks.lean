module

public import SymPlGH.Problem.Actual.ActualLeftTerminalMark
public import SymPlGH.Problem.Marked.MarkedRectangularOperator

/-!
# Marks of right fields on an exposed right port (Section 14.6, Lemma 14.18)

A word of right fields placed at the vertex of an exposed right port: pinned evaluation multiplies by its graded
product table at the colour of that terminal, and the current of that port drops by the grade of the word; every
other port keeps its current.

* `addRightTerminalMarks`, `addRightTerminalMarks_tensor`, `addRightTerminalMarks_portCurrent` : on a gadget.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsRightMarks

open SymPlGH SymPlGH.TwoSorted ResidueBoundaryGadget
open SymPlGH.TwoSorted.TwinPhaseCompletionData (boundaryVertexDegree)
open scoped Classical BigOperators

variable {l r n : ℕ} {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
  (G : ResidueBoundaryGadget R word) (i : Fin n) (v : Fin G.input.graph.val.rightVertices)
  (atPort : G.ports i = .inr v) (marks : List (Fin P.rightFields.length))

/-- **Marks at an exposed right site**: the word `marks` appended at the vertex of the port `i`. -/
def addRightTerminalMarks : ResidueBoundaryGadget R word :=
  G.retableOnGraph G.input.leftMarks (fun j => G.input.rightMarks j ++ if j = v then marks else [])
    ⟨G.legal.1, fun j off => by
      have other : j ≠ v := fun eq => off ⟨i, atPort.trans (congrArg Sum.inr eq.symm)⟩
      simpa only [ite_eq_right other, List.append_nil] using G.legal.2 j off⟩

theorem addRightTerminalMarks_ports : (addRightTerminalMarks G i v atPort marks).ports = G.ports := rfl

/-- The current of the marked port drops by the grade of the marks; the other ports keep their currents. -/
theorem addRightTerminalMarks_portCurrent (j : Fin n) :
    (addRightTerminalMarks G i v atPort marks).portCurrent j =
      if j = i then ((G.portCurrent j).1, (G.portCurrent j).2 - ((marks.map R.right_grade).sum : ℕ)) else
        G.portCurrent j := by
  unfold ResidueBoundaryGadget.portCurrent ResiduePalette.vertexCurrent
  change R.currentAt (boundaryVertexDegree G.input.graph.val (G.ports j))
    (Sum.elim G.input.leftMarks (fun _ => []) (G.ports j))
    (Sum.elim (fun _ => []) (fun q => G.input.rightMarks q ++ if q = v then marks else []) (G.ports j)) = _
  split_ifs with hj
  · subst hj
    rw [atPort]
    simp only [ResiduePalette.currentAt, Sum.elim_inr, if_pos rfl, if_true, List.map_append, List.sum_append,
      Nat.cast_add]
    ext <;> simp only [] <;> ring
  · rcases hp : G.ports j with q | q
    · rfl
    · have hq : q ≠ v := fun e => hj (G.ports.injective (hp.trans (e ▸ atPort.symm)))
      simp only [Sum.elim_inr, if_neg hq, List.append_nil]

set_option backward.isDefEq.respectTransparency false in
/-- At a pinned right colour the marked gadget is the old tensor times the graded product table of the marks at
the colour of the marked terminal. -/
theorem addRightTerminalMarks_tensor (pins : Fin n → Fin l ⊕ Fin r) (c : Fin r) (read : pins i = .inr c) :
    (addRightTerminalMarks G i v atPort marks).tensor pins =
      gradedProductTable P.rightFields marks c * G.tensor pins := by
  let H := addRightTerminalMarks G i v atPort marks
  rw [H.tensor_eq_weightedRead, G.tensor_eq_weightedRead]
  by_cases typed : ∀ i, shoreSide (pins i) = word i
  · simp only [weightedRead, ite_eq_left typed]
    have pin : boundaryRightPin G.ports pins v = some c := by
      unfold boundaryRightPin
      rw [← atPort, portState_atPort, read]
      rfl
    let left := fun q x => gradedProductTable P.leftFields (G.input.leftMarks q) x *
      pinIndicator (boundaryLeftPin G.ports pins q) x
    let right := fun q y => gradedProductTable P.rightFields (G.input.rightMarks q) y *
      pinIndicator (boundaryRightPin G.ports pins q) y
    let scale := fun q => if q = v then gradedProductTable P.rightFields marks c else 1
    have weights (q : Fin G.input.graph.val.rightVertices) (y : Fin r) :
        gradedProductTable P.rightFields (H.input.rightMarks q) y *
          pinIndicator (boundaryRightPin G.ports pins q) y = scale q * right q y := by
      change gradedProductTable P.rightFields (G.input.rightMarks q ++ if q = v then marks else []) y *
        pinIndicator (boundaryRightPin G.ports pins q) y = _
      by_cases same : q = v
      · subst q
        rw [pin]
        by_cases colour : y = c
        · subst y
          simp [scale, right, pin, gradedProductTable, pinIndicator, mul_comm, List.map_append, List.prod_append,
            mul_assoc]
        · simp [scale, right, pin, pinIndicator, colour]
      · simp [scale, right, same]
    change G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) P.block left
      (fun q y => gradedProductTable P.rightFields (H.input.rightMarks q) y *
        pinIndicator (boundaryRightPin G.ports pins q) y) =
      gradedProductTable P.rightFields marks c *
        G.input.graph.val.weightedBaseValue (Classical.choose G.input.graph.property) P.block left right
    simp only [weights]
    have factor := weightedBaseValue_mul_vertexScalars G.input.graph.val
      (Classical.choose G.input.graph.property) P.block left right (fun _ => 1) scale
    have scaleProd : (∏ q, scale q) = gradedProductTable P.rightFields marks c := by
      rw [Finset.prod_eq_single v]
      · simp [scale]
      · intro q _ off
        simp [scale, off]
      · simp
    simpa only [one_mul, Finset.prod_const_one, mul_one, scaleProd] using factor
  · simp only [weightedRead, ite_eq_right typed, mul_zero]

theorem tensor_untyped (G : ResidueBoundaryGadget R word) (pins : Fin n → Fin l ⊕ Fin r)
    (bad : ¬ ∀ i, shoreSide (pins i) = word i) : G.tensor pins = 0 := by
  rw [G.tensor_eq_weightedRead]
  simp only [weightedRead, ite_eq_right bad]

theorem exists_right_vertex (G : ResidueBoundaryGadget R word) (k : Fin n) (hk : word k = true) :
    ∃ v, G.ports k = .inr v := by
  have t := G.typed k
  rcases h : G.ports k with v | v
  · rw [h, hk] at t; exact absurd t (by simp [shoreSide])
  · exact ⟨v, rfl⟩

/-- The marked gadget at any pins: the factor is the graded product table at the colour of the marked port when
it is a right colour, and the gadget vanishes otherwise. -/
theorem addRightTerminalMarks_tensor' (hk : word i = true) (pins : Fin n → Fin l ⊕ Fin r) :
    (addRightTerminalMarks G i v atPort marks).tensor pins =
      Sum.elim (fun _ => 1) (gradedProductTable P.rightFields marks) (pins i) * G.tensor pins := by
  rcases h : pins i with c | c
  · have bad : ¬ ∀ j, shoreSide (pins j) = word j := fun t => by
      have := t i; rw [h, hk] at this; exact absurd this (by simp [shoreSide])
    rw [tensor_untyped _ _ bad, tensor_untyped _ _ bad, mul_zero]
  · rw [addRightTerminalMarks_tensor G i v atPort marks pins c h]; rfl

end SymPlGH.Paper.StepsRightMarks

namespace SymPlGH.Paper.StepsRightMarks

open SymPlGH SymPlGH.TwoSorted

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P} {u : Fin a → Bool} {w : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

theorem contour_input (i : Fin a) : operatorContour u w (Fin.castAdd b i.rev) = u i := by
  simp [operatorContour, Fin.append_left]

theorem contour_output (j : Fin b) : operatorContour u w (Fin.natAdd a j) = w j := by
  simp [operatorContour, Fin.append_right]

/-- **Marks at an input right leg** of a marked rectangular operator: the input current of the leg rises by the
grade of the marks. -/
def markInput (G : MarkedRectangularOperator R u w p q) (i : Fin a) (hi : u i = true)
    (marks : List (Fin P.rightFields.length)) :
    MarkedRectangularOperator R u w
      (Function.update p i ((p i).1, (p i).2 + ((marks.map R.right_grade).sum : ℕ))) q where
  gadget := addRightTerminalMarks G.gadget (Fin.castAdd b i.rev)
    (exists_right_vertex G.gadget _ (by rw [contour_input]; exact hi)).choose
    (exists_right_vertex G.gadget _ (by rw [contour_input]; exact hi)).choose_spec marks
  entry k := by
    rw [addRightTerminalMarks_portCurrent]
    by_cases hk : k = i
    · subst hk
      rw [if_pos rfl, Function.update_self]
      have e := G.entry k
      simp only [ResiduePalette.CurrentNeutral, hi, if_true] at e ⊢
      have := e
      simp only [Prod.snd_add] at this ⊢
      linear_combination this
    · have hne : Fin.castAdd b k.rev ≠ Fin.castAdd b i.rev := fun e => hk (Fin.rev_injective
        (Fin.castAdd_injective _ _ e))
      rw [if_neg hne, Function.update_of_ne hk]
      exact G.entry k
  exit k := by
    rw [addRightTerminalMarks_portCurrent]
    have hne : Fin.natAdd a k ≠ Fin.castAdd b i.rev := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [if_neg hne]
    exact G.exit k

theorem markInput_table (G : MarkedRectangularOperator R u w p q) (i : Fin a) (hi : u i = true)
    (marks : List (Fin P.rightFields.length)) (y : Fin b → Fin l ⊕ Fin r) (x : Fin a → Fin l ⊕ Fin r) :
    (markInput G i hi marks).table y x =
      Sum.elim (fun _ => 1) (gradedProductTable P.rightFields marks) (x i) * G.table y x := by
  simp only [MarkedRectangularOperator.table, Matrix.of_apply, markInput]
  rw [addRightTerminalMarks_tensor' _ _ _ _ _ (by rw [contour_input]; exact hi)]
  simp [operatorContour, Fin.append_left]

/-- **Marks at an output right leg**: the output current of the leg drops by the grade of the marks. -/
def markOutput (G : MarkedRectangularOperator R u w p q) (j : Fin b) (hj : w j = true)
    (marks : List (Fin P.rightFields.length)) :
    MarkedRectangularOperator R u w p
      (Function.update q j ((q j).1, (q j).2 - ((marks.map R.right_grade).sum : ℕ))) where
  gadget := addRightTerminalMarks G.gadget (Fin.natAdd a j)
    (exists_right_vertex G.gadget _ (by rw [contour_output]; exact hj)).choose
    (exists_right_vertex G.gadget _ (by rw [contour_output]; exact hj)).choose_spec marks
  entry k := by
    rw [addRightTerminalMarks_portCurrent]
    have hne : Fin.castAdd b k.rev ≠ Fin.natAdd a j := fun e => by
      have := congrArg Fin.val e; simp at this; omega
    rw [if_neg hne]
    exact G.entry k
  exit k := by
    rw [addRightTerminalMarks_portCurrent]
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl, Function.update_self]
      have e := G.exit k
      simp only [ResiduePalette.CurrentNeutral, hj, if_true] at e ⊢
      simp only [Prod.snd_sub] at e ⊢
      linear_combination e
    · have hne : Fin.natAdd a k ≠ Fin.natAdd a j := fun e => hk (Fin.natAdd_injective _ _ e)
      rw [if_neg hne, Function.update_of_ne hk]
      exact G.exit k

theorem markOutput_table (G : MarkedRectangularOperator R u w p q) (j : Fin b) (hj : w j = true)
    (marks : List (Fin P.rightFields.length)) (y : Fin b → Fin l ⊕ Fin r) (x : Fin a → Fin l ⊕ Fin r) :
    (markOutput G j hj marks).table y x =
      Sum.elim (fun _ => 1) (gradedProductTable P.rightFields marks) (y j) * G.table y x := by
  simp only [MarkedRectangularOperator.table, Matrix.of_apply, markOutput]
  rw [addRightTerminalMarks_tensor' _ _ _ _ _ (by rw [contour_output]; exact hj)]
  simp [operatorContour, Fin.append_right]

end SymPlGH.Paper.StepsRightMarks
