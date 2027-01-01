module

public import SymPlGH.Problem.Binary.BinaryMixedTraceSelectedLoopMixedFactor

/-!
# Abstract incidence of selected private loops

An added edge exists only at each selected site. The two ends of that
edge contribute two occurrences of its one-bit at that site; every
unselected site's incidence is unchanged.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.GHStatement

open PlanarCounting.Statement SymPlGH.Statement
open PlanarHom.TwoTerminal (sum_colorings_sum)
open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false

/-- Add one private self-loop for every selected vertex. -/
def addSelectedRegularLoops {V Edge : Type}
    (graph : MultiGraph V Edge) (selected : Finset V) :
    MultiGraph V (Edge ⊕ selected) where
  src := Sum.elim graph.src Subtype.val
  dst := Sum.elim graph.dst Subtype.val

private def selectedLoopPortEquiv {V Edge : Type}
    (graph : MultiGraph V Edge) (selected : Finset V) (v : V)
    (hv : v ∈ selected) :
    GraphVertexPort (addSelectedRegularLoops graph selected) v ≃
      GraphVertexPort graph v ⊕ Bool where
  toFun p := match p with
    | ⟨.inl (.inl edge), h⟩ => .inl ⟨.inl edge, h⟩
    | ⟨.inr (.inl edge), h⟩ => .inl ⟨.inr edge, h⟩
    | ⟨.inl (.inr _), _⟩ => .inr false
    | ⟨.inr (.inr _), _⟩ => .inr true
  invFun p := match p with
    | .inl ⟨.inl edge, h⟩ => ⟨.inl (.inl edge), h⟩
    | .inl ⟨.inr edge, h⟩ => ⟨.inr (.inl edge), h⟩
    | .inr false => ⟨.inl (.inr ⟨v, hv⟩), rfl⟩
    | .inr true => ⟨.inr (.inr ⟨v, hv⟩), rfl⟩
  left_inv := by
    rintro ⟨(edge | edge), h⟩ <;> rcases edge with (edge | u)
    · rfl
    · have eq : u.1 = v := h
      have same : u = ⟨v, hv⟩ := Subtype.ext eq
      subst u
      rfl
    · rfl
    · have eq : u.1 = v := h
      have same : u = ⟨v, hv⟩ := Subtype.ext eq
      subst u
      rfl
  right_inv := by
    rintro (⟨(edge | edge), h⟩ | side)
    · rfl
    · rfl
    · cases side <;> rfl

private def unselectedLoopPortEquiv {V Edge : Type}
    (graph : MultiGraph V Edge) (selected : Finset V) (v : V)
    (hv : v ∉ selected) :
    GraphVertexPort (addSelectedRegularLoops graph selected) v ≃
      GraphVertexPort graph v where
  toFun p := match p with
    | ⟨.inl (.inl edge), h⟩ => ⟨.inl edge, h⟩
    | ⟨.inr (.inl edge), h⟩ => ⟨.inr edge, h⟩
    | ⟨.inl (.inr u), h⟩ => False.elim (hv (h ▸ u.property))
    | ⟨.inr (.inr u), h⟩ => False.elim (hv (h ▸ u.property))
  invFun p := match p with
    | ⟨.inl edge, h⟩ => ⟨.inl (.inl edge), h⟩
    | ⟨.inr edge, h⟩ => ⟨.inr (.inl edge), h⟩
  left_inv := by
    rintro ⟨(edge | edge), h⟩ <;> rcases edge with (edge | u)
    · rfl
    · exact False.elim (hv (h ▸ u.property))
    · rfl
    · exact False.elim (hv (h ▸ u.property))
  right_inv := by
    rintro ⟨(edge | edge), h⟩ <;> rfl

/-- Selected vertices gain degree two; all other vertices keep their
original degree. This includes loops and isolated source vertices. -/
theorem addSelectedRegularLoops_degree {V Edge : Type}
    [Fintype V] [Fintype Edge] (graph : MultiGraph V Edge)
    (selected : Finset V) (v : V) :
    (addSelectedRegularLoops graph selected).degree v =
      graph.degree v + if v ∈ selected then 2 else 0 := by
  by_cases hv : v ∈ selected
  · simp only [ite_eq_left hv]
    rw [← graphVertexPort_card_eq_degree,
      Fintype.card_congr (selectedLoopPortEquiv graph selected v hv),
      Fintype.card_sum, graphVertexPort_card_eq_degree, Fintype.card_bool]
  · simp only [ite_eq_right hv, add_zero]
    rw [← graphVertexPort_card_eq_degree,
      Fintype.card_congr (unselectedLoopPortEquiv graph selected v hv),
      graphVertexPort_card_eq_degree]

/-- A selected private loop adds either zero or two one-coloured
incidences, according to its own edge bit. -/
theorem addSelectedRegularLoops_oneCount {V Edge : Type}
    [Fintype V] [Fintype Edge] (graph : MultiGraph V Edge)
    (selected : Finset V) (old : Edge → Fin 2)
    (loop : selected → Fin 2) (v : V) :
    binaryMixedHolantIncidentOneCount
        (addSelectedRegularLoops graph selected) (Sum.elim old loop) v =
      binaryMixedHolantIncidentOneCount graph old v +
        if h : v ∈ selected then
          (if loop ⟨v, h⟩ = 1 then 2 else 0) else 0 := by
  by_cases hv : v ∈ selected
  · simp only [dite_eq_left hv]
    unfold binaryMixedHolantIncidentOneCount
    simp only [Fintype.card_subtype, Finset.card_filter]
    let value : GraphVertexPort graph v ⊕ Bool → ℕ :=
      Sum.elim (fun p => if old (graphPortEdge p.val) = 1 then 1 else 0)
        (fun _ => if loop ⟨v, hv⟩ = 1 then 1 else 0)
    calc
      _ = ∑ p, value p := by
        apply Fintype.sum_equiv (selectedLoopPortEquiv graph selected v hv)
        intro p
        rcases p with ⟨(edge | edge), h⟩ <;> rcases edge with (edge | u)
        · rfl
        · have eq : u.1 = v := h
          have same : u = ⟨v, hv⟩ := Subtype.ext eq
          subst u
          rfl
        · rfl
        · have eq : u.1 = v := h
          have same : u = ⟨v, hv⟩ := Subtype.ext eq
          subst u
          rfl
      _ = _ := by
        rw [Fintype.sum_sum_type]
        simp only [value, Sum.elim_inl, Sum.elim_inr, Fintype.sum_bool]
        split_ifs <;> simp
  · simp only [dite_eq_right hv, add_zero]
    unfold binaryMixedHolantIncidentOneCount
    simp only [Fintype.card_subtype, Finset.card_filter]
    apply Fintype.sum_equiv (unselectedLoopPortEquiv graph selected v hv)
    intro p
    rcases p with ⟨(edge | edge), h⟩ <;> rcases edge with (edge | u)
    · rfl
    · exact False.elim (hv (h ▸ u.property))
    · rfl
    · exact False.elim (hv (h ▸ u.property))

/-- A regular symmetric signature on a graph with selected private
loops has the exact two-label mixed contraction on the original graph:
the selected sites use its trace and the other sites use the original
signature. -/
theorem addSelectedRegularLoops_value_eq_mixedTrace
    {K V Edge : Type} [Field K] [Fintype V] [Fintype Edge]
    (n : ℕ) (graph : MultiGraph V Edge) (selected : Finset V)
    (f : Statement.Signature K 2)
    (symmetric : IsBinarySymmetric f)
    (selectedDegree : ∀ v ∈ selected, graph.degree v = n)
    (regular : ∀ v,
      (addSelectedRegularLoops graph selected).degree v = f.arity) :
    graphRegularBinarySignatureValue
      (addSelectedRegularLoops graph selected) f regular =
      ∑ old : Edge → Fin 2,
        ∏ v : V,
          if v ∈ selected then
            binarySignatureCoordinate (binaryRegularLoopTrace n f)
              (binaryMixedHolantIncidentOneCount graph old v)
          else binarySignatureCoordinate f
              (binaryMixedHolantIncidentOneCount graph old v) := by
  rw [regularSignatureValue_eq_coordinates _ f regular symmetric]
  rw [sum_colorings_sum]
  apply Finset.sum_congr rfl
  intro old _
  simp_rw [addSelectedRegularLoops_oneCount]
  have normalize (loop : selected → Fin 2) :
      (∏ v : V,
        binarySignatureCoordinate f
          (binaryMixedHolantIncidentOneCount graph old v +
            if h : v ∈ selected then
              (if loop ⟨v, h⟩ = 1 then 2 else 0) else 0)) =
      ∏ v : V,
        if h : v ∈ selected then
          binarySignatureCoordinate f
            (binaryMixedHolantIncidentOneCount graph old v +
              if loop ⟨v, h⟩ = 1 then 2 else 0)
        else binarySignatureCoordinate f
          (binaryMixedHolantIncidentOneCount graph old v) := by
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : v ∈ selected <;> simp [hv]
  simp_rw [normalize]
  have factor := binarySelectedLoop_mixedFactorProduct selected f
    (fun v => binaryMixedHolantIncidentOneCount graph old v)
  calc
    _ = ∏ v : V,
          if v ∈ selected then
            binarySignatureCoordinate f (binaryMixedHolantIncidentOneCount graph old v) +
              binarySignatureCoordinate f (binaryMixedHolantIncidentOneCount graph old v + 2)
          else binarySignatureCoordinate f
            (binaryMixedHolantIncidentOneCount graph old v) := by
            refine (Finset.sum_congr ?_ ?_).trans factor
            · ext loop
              simp
            · intro loop _
              rfl
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v ∈ selected
      · simp only [ite_eq_left hv]
        have bound : binaryMixedHolantIncidentOneCount graph old v ≤ n := by
          rw [binaryMixedHolantIncidentOneCount_eq_binaryOneCount,
            ← selectedDegree v hv]
          exact binaryOneCount_le_arity _
        change _ =
          binarySignatureCoordinate f
            (binaryOneCount (binaryCanonicalAssignment n
              (binaryMixedHolantIncidentOneCount graph old v))) +
          binarySignatureCoordinate f
            (binaryOneCount (binaryCanonicalAssignment n
              (binaryMixedHolantIncidentOneCount graph old v)) + 2)
        rw [binaryOneCount_canonical n _ bound]
      · simp [hv]

end SymPlGH.GHStatement
