module

public import SymPlGH.Problem.Numbered.NumberedTemplateIncidence
public import SymPlGH.Problem.Numbered.NumberedDiamondArms

/-!
# The numbered body has the original opposite-diamond drawing

The numeric shift makes every old absolute site a private site
of the annulus. The parallel arm numbers and the shifted chord
numbers preserve the two directed incidences of every occurrence.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.FixedGadgetNetwork
open PlanarHom.MultiGraph PlanarHom.TwoTerminal

variable (period ordinaryMarks : ℕ) (oldTag : Fin 2) (t : Template)

abbrev diamondTemplate :=
  twoPortTemplate (numberedOppositeDiamond period ordinaryMarks oldTag t.code)

theorem diamond_private_count :
    (diamondTemplate period ordinaryMarks oldTag t).privateCount = t.boundary+t.privateCount := by
  change (t.boundary+t.privateCount)+2-2 = t.boundary+t.privateCount
  omega

private theorem diamond_arm_count (positive : 0 < period) : (numberedDiamondArms period).length = 2*period := by
  simp [numberedDiamondArms]
  omega

theorem diamond_edge_count (positive : 0 < period) :
    2*period+t.edges.length = (diamondTemplate period ordinaryMarks oldTag t).edges.length := by
  change _ = (numberedDiamondArms period ++ t.edges.map shiftDiamondEdge).length
  rw [List.length_append,List.length_map,diamond_arm_count period positive]

def diamondVertexEquiv (boundary : t.boundary = 2) :
    (Bool ⊕ (Bool ⊕ Fin t.privateCount)) ≃ Bool ⊕ Fin (diamondTemplate period ordinaryMarks oldTag t).privateCount :=
  (Equiv.refl Bool).sumCongr ((t.terminalVertices boundary).trans
    (finCongr (diamond_private_count period ordinaryMarks oldTag t).symm))

def diamondEdgeEquiv (positive : 0 < period) :
    OppositeDiamondEdges period (Fin t.edges.length) ≃ Fin (diamondTemplate period ordinaryMarks oldTag t).edges.length :=
  ((numberedDiamondArmEquiv period positive).sumCongr (Equiv.refl (Fin t.edges.length))).trans
    (finSumFinEquiv.trans (finCongr (diamond_edge_count period ordinaryMarks oldTag t positive)))

theorem read_arm (positive : 0 < period)
    (e : Σ a : Fin 4, Fin (oppositeDiamondCopies period a)) :
    (diamondTemplate period ordinaryMarks oldTag t).edges.get (diamondEdgeEquiv period ordinaryMarks oldTag t positive (.inl e)) =
      (2+e.1.val%2,e.1.val/2,0) := by
  let idx := diamondEdgeEquiv period ordinaryMarks oldTag t positive (.inl e)
  let n := (numberedDiamondArmEquiv period positive e).val
  have readIndex : idx.val = n := rfl
  have before : n < (numberedDiamondArms period).length := by
    rw [diamond_arm_count period positive]
    exact (numberedDiamondArmEquiv period positive e).isLt
  have lookup : (diamondTemplate period ordinaryMarks oldTag t).edges[idx.val]? =
      some (2+e.1.val%2,e.1.val/2,0) := by
    change (numberedDiamondArms period ++ t.edges.map shiftDiamondEdge)[idx.val]? = _
    rw [readIndex,List.getElem?_append_left before]
    exact numberedDiamondArmEquiv_read period positive e
  exact Option.some.inj (by simpa only [List.getElem?_eq_getElem idx.isLt,List.get_eq_getElem] using lookup)

theorem read_chord (positive : 0 < period) (e : Fin t.edges.length) :
    (diamondTemplate period ordinaryMarks oldTag t).edges.get (diamondEdgeEquiv period ordinaryMarks oldTag t positive (.inr e)) =
      shiftDiamondEdge (t.edges.get e) := by
  let idx := diamondEdgeEquiv period ordinaryMarks oldTag t positive (.inr e)
  have offset : idx.val = 2*period+e.val := rfl
  have after : (numberedDiamondArms period).length ≤ idx.val := by
    rw [offset,diamond_arm_count period positive]
    omega
  have lookup : (diamondTemplate period ordinaryMarks oldTag t).edges[idx.val]? = some (shiftDiamondEdge (t.edges.get e)) := by
    change (numberedDiamondArms period ++ t.edges.map shiftDiamondEdge)[idx.val]? = _
    rw [List.getElem?_append_right after,offset,diamond_arm_count period positive,Nat.add_sub_cancel_left,
      List.getElem?_map,List.getElem?_eq_getElem e.isLt,List.get_eq_getElem]
    rfl
  exact Option.some.inj (by simpa only [List.getElem?_eq_getElem idx.isLt,List.get_eq_getElem] using lookup)

theorem numbered_of_old (boundary : t.boundary = 2) (v : Bool ⊕ Fin t.privateCount) :
    ((diamondTemplate period ordinaryMarks oldTag t).terminalVertices rfl
      (diamondVertexEquiv period ordinaryMarks oldTag t boundary (.inr v))).val =
      2 + (t.terminalVertices boundary v).val := rfl

theorem chordVertex_eq_inr {I : Type} (v : Bool ⊕ I) :
    oppositeDiamondChordVertex v = .inr v := by
  cases v <;> rfl

/-- The emitted occurrence list reads the same physical annulus as
the native construction, preserving the numbered external ends. -/
def numberedOppositeDiamondIncidencePalette {b : ℕ} (positive : 0 < period) (boundary : t.boundary = 2)
    (valid : t.code.Valid b (ordinaryMarks+2))
    (expandedValid : (diamondTemplate period ordinaryMarks oldTag t).code.Valid b (ordinaryMarks+2)) :
    IncidenceEquiv (expandedOppositeDiamond period (t.edgeGadget boundary valid))
      ((diamondTemplate period ordinaryMarks oldTag t).edgeGadget rfl expandedValid) where
  vertex := diamondVertexEquiv period ordinaryMarks oldTag t boundary
  edge := diamondEdgeEquiv period ordinaryMarks oldTag t positive
  src_eq := by
    intro e
    let u := diamondTemplate period ordinaryMarks oldTag t
    have twoPorts : u.boundary = 2 := rfl
    apply (u.terminalVertices twoPorts).injective
    apply Fin.ext
    change (u.terminalVertices twoPorts ((u.edgeGadget twoPorts expandedValid).src
      (diamondEdgeEquiv period ordinaryMarks oldTag t positive e))).val = _
    rw [Template.edgeGadget_src_val u twoPorts expandedValid]
    rcases e with ⟨a,j⟩ | e
    · rw [read_arm period ordinaryMarks oldTag t positive]
      change 2+a.val%2 = (u.terminalVertices twoPorts
        (diamondVertexEquiv period ordinaryMarks oldTag t boundary (.inr (.inl (decide (a.val%2=1)))))).val
      rw [numbered_of_old,Template.terminalVertices_left_val]
      fin_cases a <;> rfl
    · rw [read_chord period ordinaryMarks oldTag t positive]
      rw [show (expandedOppositeDiamond period (t.edgeGadget boundary valid)).src (.inr e) =
        .inr ((t.edgeGadget boundary valid).src e) from chordVertex_eq_inr _]
      change (t.edges.get e).1+2 = (u.terminalVertices twoPorts
        (diamondVertexEquiv period ordinaryMarks oldTag t boundary (.inr ((t.edgeGadget boundary valid).src e)))).val
      rw [numbered_of_old,Template.edgeGadget_src_val,Nat.add_comm]
  dst_eq := by
    intro e
    let u := diamondTemplate period ordinaryMarks oldTag t
    have twoPorts : u.boundary = 2 := rfl
    apply (u.terminalVertices twoPorts).injective
    apply Fin.ext
    change (u.terminalVertices twoPorts ((u.edgeGadget twoPorts expandedValid).dst
      (diamondEdgeEquiv period ordinaryMarks oldTag t positive e))).val = _
    rw [Template.edgeGadget_dst_val u twoPorts expandedValid]
    rcases e with ⟨a,j⟩ | e
    · rw [read_arm period ordinaryMarks oldTag t positive]
      change a.val/2 = (u.terminalVertices twoPorts (.inl (decide (2 ≤ a.val)))).val
      rw [Template.terminalVertices_left_val]
      fin_cases a <;> rfl
    · rw [read_chord period ordinaryMarks oldTag t positive]
      rw [show (expandedOppositeDiamond period (t.edgeGadget boundary valid)).dst (.inr e) =
        .inr ((t.edgeGadget boundary valid).dst e) from chordVertex_eq_inr _]
      change (t.edges.get e).2.1+2 = (u.terminalVertices twoPorts
        (diamondVertexEquiv period ordinaryMarks oldTag t boundary (.inr ((t.edgeGadget boundary valid).dst e)))).val
      rw [numbered_of_old,Template.edgeGadget_dst_val,Nat.add_comm]

/-- Expanding a planar two-boundary template by the diamond construction gives a planar edge
    gadget. -/
theorem numberedOppositeDiamond_planar_palette {b : ℕ} (positive : 0 < period) (boundary : t.boundary = 2)
    (valid : t.code.Valid b (ordinaryMarks+2))
    (expandedValid : (diamondTemplate period ordinaryMarks oldTag t).code.Valid b (ordinaryMarks+2))
    (plane : PlanarEdgeGadget (t.edgeGadget boundary valid)) :
    PlanarEdgeGadget ((diamondTemplate period ordinaryMarks oldTag t).edgeGadget rfl expandedValid) := by
  let chart := numberedOppositeDiamondIncidencePalette period ordinaryMarks oldTag t positive boundary valid expandedValid
  obtain ⟨d,hd⟩ := expandedOppositeDiamond_planarEdgeGadget period _ plane
  exact ⟨d.transport chart,(d.outerCofacial_transport_iff chart (.inl false) (.inl true)).mpr hd⟩

end SymPlGH.TwoSorted
