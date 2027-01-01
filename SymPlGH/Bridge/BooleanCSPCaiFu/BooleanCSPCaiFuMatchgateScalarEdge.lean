module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateHalfPlane
public import PlanarHom.PlaneDrawingFiniteDisjointUnion

/-!
# Absorb an original-field scalar in an isolated matching edge

The new component has two internal vertices and one edge. It does not
touch the ordered external boundary, so its one forced matching edge
multiplies every deletion signature entry by its weight.
-/

@[expose] public section

namespace SymPlGH.Bridge

open PlanarHom.MultiGraph
open scoped Classical

noncomputable section

namespace OrderedOpenWeightedGraph

def scalarEdgeVertexEquiv (n m : ℕ) :
    ((Fin n ⊕ Fin m) ⊕ Fin 2) ≃ (Fin n ⊕ Fin (m + 2)) :=
  (Equiv.sumAssoc (Fin n) (Fin m) (Fin 2)).trans
    (Equiv.sumCongr (Equiv.refl (Fin n)) finSumFinEquiv)

variable {K : Type*} {n m e : ℕ}
  (graph : OrderedOpenWeightedGraph K n m e)

/-- Adjoin one isolated, weighted edge on two new internal vertices.
The original `e` edge occurrences retain their order. -/
def addScalarEdge (scalar : K) :
    OrderedOpenWeightedGraph K n (m + 2) (e + 1) where
  source := Fin.addCases
    (fun row => scalarEdgeVertexEquiv n m (.inl (graph.source row)))
    (fun _ => scalarEdgeVertexEquiv n m (.inr 0))
  target := Fin.addCases
    (fun row => scalarEdgeVertexEquiv n m (.inl (graph.target row)))
    (fun _ => scalarEdgeVertexEquiv n m (.inr 1))
  distinct := by
    intro row
    cases row using Fin.addCases with
    | left old =>
        intro h
        have hv : (Sum.inl (graph.source old) :
            (Fin n ⊕ Fin m) ⊕ Fin 2) =
            .inl (graph.target old) :=
          (scalarEdgeVertexEquiv n m).injective
            (by simpa only [Fin.addCases_left] using h)
        exact graph.distinct old (Sum.inl.inj hv)
    | right new =>
        intro h
        have hv : (Sum.inr (0 : Fin 2) :
            (Fin n ⊕ Fin m) ⊕ Fin 2) = .inr 1 :=
          (scalarEdgeVertexEquiv n m).injective
            (by simpa only [Fin.addCases_right] using h)
        have hfin : (0 : Fin 2) = 1 := Sum.inr.inj hv
        exact (by decide : (0 : Fin 2) ≠ 1) hfin
  weight := Fin.addCases graph.weight (fun _ => scalar)

def scalarEdgeLast (e : ℕ) : Fin (e + 1) :=
  Fin.natAdd e (0 : Fin 1)

@[simp] theorem addScalarEdge_source_old (scalar : K)
    (row : Fin e) :
    (graph.addScalarEdge scalar).source (Fin.castAdd 1 row) =
      scalarEdgeVertexEquiv n m (.inl (graph.source row)) := by
  simp [addScalarEdge]

@[simp] theorem addScalarEdge_target_old (scalar : K)
    (row : Fin e) :
    (graph.addScalarEdge scalar).target (Fin.castAdd 1 row) =
      scalarEdgeVertexEquiv n m (.inl (graph.target row)) := by
  simp [addScalarEdge]

@[simp] theorem addScalarEdge_source_new (scalar : K) :
    (graph.addScalarEdge scalar).source (scalarEdgeLast e) =
      scalarEdgeVertexEquiv n m (.inr 0) := by
  simp [addScalarEdge, scalarEdgeLast]

@[simp] theorem addScalarEdge_target_new (scalar : K) :
    (graph.addScalarEdge scalar).target (scalarEdgeLast e) =
      scalarEdgeVertexEquiv n m (.inr 1) := by
  simp [addScalarEdge, scalarEdgeLast]

@[simp] theorem addScalarEdge_weight_old (scalar : K)
    (row : Fin e) :
    (graph.addScalarEdge scalar).weight (Fin.castAdd 1 row) =
      graph.weight row := by
  simp [addScalarEdge]

@[simp] theorem addScalarEdge_weight_new (scalar : K) :
    (graph.addScalarEdge scalar).weight (scalarEdgeLast e) = scalar := by
  simp [addScalarEdge, scalarEdgeLast]

def scalarEdgeOldPart
    (selected : Finset (Fin (e + 1))) : Finset (Fin e) :=
  Finset.univ.filter (fun row => Fin.castAdd 1 row ∈ selected)

@[simp] theorem mem_scalarEdgeOldPart
    (selected : Finset (Fin (e + 1))) (row : Fin e) :
    row ∈ scalarEdgeOldPart (e := e) selected ↔
      Fin.castAdd 1 row ∈ selected := by
  simp [scalarEdgeOldPart]

private theorem scalarEdgeVertexEquiv_old_active [Field K]
    (scalar : K) (word : Fin n → Fin 2)
    (vertex : Fin n ⊕ Fin m) :
    (graph.addScalarEdge scalar).active word
      (scalarEdgeVertexEquiv n m (.inl vertex)) ↔
      graph.active word vertex := by
  cases vertex with
  | inl port =>
      simp [OrderedOpenWeightedGraph.active, scalarEdgeVertexEquiv]
  | inr inner =>
      simp [OrderedOpenWeightedGraph.active, scalarEdgeVertexEquiv]

private theorem scalarEdgeVertexEquiv_new_active [Field K]
    (scalar : K) (word : Fin n → Fin 2)
    (vertex : Fin 2) :
    (graph.addScalarEdge scalar).active word
      (scalarEdgeVertexEquiv n m (.inr vertex)) := by
  simp [OrderedOpenWeightedGraph.active, scalarEdgeVertexEquiv]

private theorem scalarEdge_old_incident_iff (scalar : K)
    (row : Fin e) (vertex : Fin n ⊕ Fin m) :
    (graph.addScalarEdge scalar).source (Fin.castAdd 1 row) =
        scalarEdgeVertexEquiv n m (.inl vertex) ∨
      (graph.addScalarEdge scalar).target (Fin.castAdd 1 row) =
        scalarEdgeVertexEquiv n m (.inl vertex) ↔
      graph.source row = vertex ∨ graph.target row = vertex := by
  simp [addScalarEdge_source_old, addScalarEdge_target_old,
    (scalarEdgeVertexEquiv n m).injective.eq_iff]

private theorem scalarEdge_new_not_incident_old (scalar : K)
    (vertex : Fin n ⊕ Fin m) :
    ¬ ((graph.addScalarEdge scalar).source (scalarEdgeLast e) =
        scalarEdgeVertexEquiv n m (.inl vertex) ∨
      (graph.addScalarEdge scalar).target (scalarEdgeLast e) =
        scalarEdgeVertexEquiv n m (.inl vertex)) := by
  simp [addScalarEdge_source_new, addScalarEdge_target_new,
    (scalarEdgeVertexEquiv n m).injective.eq_iff]

private theorem scalarEdge_old_incidentCard (scalar : K)
    (selected : Finset (Fin (e + 1)))
    (vertex : Fin n ⊕ Fin m) :
    (selected.filter (fun row =>
      (graph.addScalarEdge scalar).source row =
          scalarEdgeVertexEquiv n m (.inl vertex) ∨
        (graph.addScalarEdge scalar).target row =
          scalarEdgeVertexEquiv n m (.inl vertex))).card =
    ((scalarEdgeOldPart (e := e) selected).filter (fun row =>
      graph.source row = vertex ∨ graph.target row = vertex)).card := by
  classical
  symm
  apply Finset.card_bij (fun row _ => Fin.castAdd 1 row)
  · intro row hrow
    obtain ⟨hselected, hinc⟩ := Finset.mem_filter.mp hrow
    apply Finset.mem_filter.mpr
    exact ⟨(mem_scalarEdgeOldPart selected row).mp hselected,
      (graph.scalarEdge_old_incident_iff scalar row vertex).mpr hinc⟩
  · intro first _ second _ h
    exact Fin.castAdd_injective e 1 h
  · intro row hrow
    obtain ⟨hselected, hinc⟩ := Finset.mem_filter.mp hrow
    cases row using Fin.addCases with
    | left old =>
        refine ⟨old, ?_, rfl⟩
        exact Finset.mem_filter.mpr
          ⟨(mem_scalarEdgeOldPart selected old).mpr hselected,
            (graph.scalarEdge_old_incident_iff scalar old vertex).mp hinc⟩
    | right aux =>
        have hlast : Fin.natAdd e aux = scalarEdgeLast e := by
          congr 1
          exact Subsingleton.elim aux 0
        exact False.elim
          ((graph.scalarEdge_new_not_incident_old scalar vertex)
            (hlast ▸ hinc))

private theorem scalarEdge_new_incidentCard_iff (scalar : K)
    (selected : Finset (Fin (e + 1)))
    (vertex : Fin 2) :
    (selected.filter (fun row =>
      (graph.addScalarEdge scalar).source row =
          scalarEdgeVertexEquiv n m (.inr vertex) ∨
        (graph.addScalarEdge scalar).target row =
          scalarEdgeVertexEquiv n m (.inr vertex))).card = 1 ↔
      scalarEdgeLast e ∈ selected := by
  classical
  have hset :
      selected.filter (fun row =>
        (graph.addScalarEdge scalar).source row =
            scalarEdgeVertexEquiv n m (.inr vertex) ∨
          (graph.addScalarEdge scalar).target row =
            scalarEdgeVertexEquiv n m (.inr vertex)) =
      if scalarEdgeLast e ∈ selected then
        {scalarEdgeLast e} else ∅ := by
    ext row
    cases row using Fin.addCases with
    | left old =>
        have hne : Fin.castAdd 1 old ≠ scalarEdgeLast e := by
          intro h
          have hv := congrArg Fin.val h
          dsimp [scalarEdgeLast] at hv
          omega
        have hleft : Fin.castAdd 1 old ∉ selected.filter (fun row =>
            (graph.addScalarEdge scalar).source row =
                scalarEdgeVertexEquiv n m (.inr vertex) ∨
              (graph.addScalarEdge scalar).target row =
                scalarEdgeVertexEquiv n m (.inr vertex)) := by
          simp [addScalarEdge_source_old, addScalarEdge_target_old,
            (scalarEdgeVertexEquiv n m).injective.eq_iff]
        have hright : Fin.castAdd 1 old ∉
            if scalarEdgeLast e ∈ selected then
              ({scalarEdgeLast e} : Finset (Fin (e + 1))) else
              (∅ : Finset (Fin (e + 1))) := by
          by_cases hlast : scalarEdgeLast e ∈ selected <;>
            simp [hlast, hne]
        exact iff_of_false hleft hright
    | right aux =>
        have haux : aux = 0 := Subsingleton.elim _ _
        subst aux
        change scalarEdgeLast e ∈ selected.filter (fun row =>
            (graph.addScalarEdge scalar).source row =
                scalarEdgeVertexEquiv n m (.inr vertex) ∨
              (graph.addScalarEdge scalar).target row =
                scalarEdgeVertexEquiv n m (.inr vertex)) ↔
            scalarEdgeLast e ∈ if scalarEdgeLast e ∈ selected then
              {scalarEdgeLast e} else ∅
        simp only [Finset.mem_filter]
        fin_cases vertex <;> by_cases hlast : scalarEdgeLast e ∈ selected <;>
          simp [hlast, addScalarEdge_source_new,
            addScalarEdge_target_new]
  rw [hset]
  by_cases hlast : scalarEdgeLast e ∈ selected <;> simp [hlast]

/-- The added component has exactly one perfect matching, so every
perfect selected edge set contains its new edge. Its old-edge part is
precisely a perfect matching of the original open graph. -/
private theorem addScalarEdge_perfect_iff [Field K]
    (scalar : K) (word : Fin n → Fin 2)
    (selected : Finset (Fin (e + 1))) :
    (graph.addScalarEdge scalar).IsPerfectMatching word selected ↔
      graph.IsPerfectMatching word
        (scalarEdgeOldPart (e := e) selected) ∧
      scalarEdgeLast e ∈ selected := by
  constructor
  · intro perfect
    have hlast : scalarEdgeLast e ∈ selected :=
      (graph.scalarEdge_new_incidentCard_iff scalar selected 0).mp
        (perfect.2 (scalarEdgeVertexEquiv n m (.inr 0))
          (graph.scalarEdgeVertexEquiv_new_active scalar word 0))
    refine ⟨⟨?_, ?_⟩, hlast⟩
    · intro row hrow
      have hselected := (mem_scalarEdgeOldPart selected row).mp hrow
      have hends := perfect.1 (Fin.castAdd 1 row) hselected
      exact ⟨(graph.scalarEdgeVertexEquiv_old_active scalar word
        (graph.source row)).mp (by simpa using hends.1),
        (graph.scalarEdgeVertexEquiv_old_active scalar word
        (graph.target row)).mp (by simpa using hends.2)⟩
    · intro vertex hactive
      have hnewActive := (graph.scalarEdgeVertexEquiv_old_active scalar
        word vertex).mpr hactive
      have hcover := perfect.2
        (scalarEdgeVertexEquiv n m (.inl vertex)) hnewActive
      rwa [graph.scalarEdge_old_incidentCard scalar selected vertex]
        at hcover
  · rintro ⟨perfect, hlast⟩
    constructor
    · intro row hrow
      cases row using Fin.addCases with
      | left old =>
          have hold : old ∈ scalarEdgeOldPart (e := e) selected :=
            (mem_scalarEdgeOldPart selected old).mpr hrow
          have hends := perfect.1 old hold
          constructor
          · rw [graph.addScalarEdge_source_old]
            exact (graph.scalarEdgeVertexEquiv_old_active scalar word
              (graph.source old)).mpr hends.1
          · rw [graph.addScalarEdge_target_old]
            exact (graph.scalarEdgeVertexEquiv_old_active scalar word
              (graph.target old)).mpr hends.2
      | right aux =>
          have haux : aux = 0 := Subsingleton.elim _ _
          subst aux
          change (graph.addScalarEdge scalar).active word
              ((graph.addScalarEdge scalar).source (scalarEdgeLast e)) ∧
            (graph.addScalarEdge scalar).active word
              ((graph.addScalarEdge scalar).target (scalarEdgeLast e))
          constructor
          · rw [graph.addScalarEdge_source_new]
            exact graph.scalarEdgeVertexEquiv_new_active scalar word 0
          · rw [graph.addScalarEdge_target_new]
            exact graph.scalarEdgeVertexEquiv_new_active scalar word 1
    · intro vertex hactive
      obtain ⟨original | added, rfl⟩ :=
        (scalarEdgeVertexEquiv n m).surjective vertex
      · rw [graph.scalarEdge_old_incidentCard scalar selected original]
        exact perfect.2 original
          ((graph.scalarEdgeVertexEquiv_old_active scalar word original).mp
            hactive)
      · exact (graph.scalarEdge_new_incidentCard_iff scalar selected
          added).mpr hlast

private theorem castAdd_ne_scalarEdgeLast (row : Fin e) :
    Fin.castAdd 1 row ≠ scalarEdgeLast e := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [scalarEdgeLast] at hv
  omega

private def scalarEdgeLiftSelected
    (selected : Finset (Fin e)) : Finset (Fin (e + 1)) :=
  insert (scalarEdgeLast e) (selected.image (Fin.castAdd 1))

private theorem scalarEdgeOldPart_liftSelected
    (selected : Finset (Fin e)) :
    scalarEdgeOldPart (e := e) (scalarEdgeLiftSelected selected) =
      selected := by
  classical
  ext row
  simp [scalarEdgeOldPart, scalarEdgeLiftSelected,
    castAdd_ne_scalarEdgeLast,
    (Fin.castAdd_injective e 1).eq_iff]

private theorem scalarEdgeLast_mem_liftSelected
    (selected : Finset (Fin e)) :
    scalarEdgeLast e ∈ scalarEdgeLiftSelected selected := by
  simp [scalarEdgeLiftSelected]

private theorem scalarEdgeLiftSelected_oldPart
    (selected : Finset (Fin (e + 1)))
    (hlast : scalarEdgeLast e ∈ selected) :
    scalarEdgeLiftSelected
      (scalarEdgeOldPart (e := e) selected) = selected := by
  classical
  ext row
  cases row using Fin.addCases with
  | left old =>
      simp [scalarEdgeLiftSelected, scalarEdgeOldPart,
        castAdd_ne_scalarEdgeLast,
        (Fin.castAdd_injective e 1).eq_iff]
  | right aux =>
      have haux : aux = 0 := Subsingleton.elim _ _
      subst aux
      simpa only [scalarEdgeLast] using
        (show scalarEdgeLast e ∈ scalarEdgeLiftSelected
            (scalarEdgeOldPart (e := e) selected) ↔
            scalarEdgeLast e ∈ selected from by
          simp [scalarEdgeLast_mem_liftSelected, hlast])

private theorem scalarEdgeLiftSelected_weightProduct [CommMonoid K]
    (scalar : K) (selected : Finset (Fin e)) :
    (∏ row ∈ scalarEdgeLiftSelected selected,
      (graph.addScalarEdge scalar).weight row) =
      scalar * ∏ row ∈ selected, graph.weight row := by
  classical
  have hnot : scalarEdgeLast e ∉ selected.image (Fin.castAdd 1) := by
    intro h
    obtain ⟨row, _, heq⟩ := Finset.mem_image.mp h
    exact castAdd_ne_scalarEdgeLast row heq
  unfold scalarEdgeLiftSelected
  rw [Finset.prod_insert hnot, Finset.prod_image]
  · simp [graph.addScalarEdge_weight_new,
      graph.addScalarEdge_weight_old]
  · intro first _ second _ h
    exact Fin.castAdd_injective e 1 h

private def addScalarEdge_perfectEquiv [Field K]
    (scalar : K) (word : Fin n → Fin 2) :
    {selected : Finset (Fin e) //
      graph.IsPerfectMatching word selected} ≃
    {selected : Finset (Fin (e + 1)) //
      (graph.addScalarEdge scalar).IsPerfectMatching word selected} where
  toFun selected :=
    ⟨scalarEdgeLiftSelected selected.val,
      (graph.addScalarEdge_perfect_iff scalar word _).mpr
        ⟨by simpa [scalarEdgeOldPart_liftSelected] using
            selected.property,
          scalarEdgeLast_mem_liftSelected _⟩⟩
  invFun selected :=
    ⟨scalarEdgeOldPart (e := e) selected.val,
      ((graph.addScalarEdge_perfect_iff scalar word _).mp
        selected.property).1⟩
  left_inv selected := by
    apply Subtype.ext
    exact scalarEdgeOldPart_liftSelected selected.val
  right_inv selected := by
    apply Subtype.ext
    exact scalarEdgeLiftSelected_oldPart selected.val
      ((graph.addScalarEdge_perfect_iff scalar word _).mp
        selected.property).2

private theorem signature_eq_perfectSum [Field K]
    (word : Fin n → Fin 2) :
    graph.signature word =
      ∑ selected : {selected : Finset (Fin e) //
          graph.IsPerfectMatching word selected},
        ∏ row ∈ selected.val, graph.weight row := by
  unfold signature
  rw [← Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]

/-- One isolated edge absorbs an arbitrary scalar from the original
coefficient field, including zero, without changing the ordered open
boundary or any of its deletion assignments. -/
theorem addScalarEdge_signature [Field K]
    (scalar : K) (word : Fin n → Fin 2) :
    (graph.addScalarEdge scalar).signature word =
      scalar * graph.signature word := by
  rw [(graph.addScalarEdge scalar).signature_eq_perfectSum,
    graph.signature_eq_perfectSum]
  rw [Finset.mul_sum]
  exact (Fintype.sum_equiv
    (graph.addScalarEdge_perfectEquiv scalar word)
    (fun selected => scalar *
      ∏ row ∈ selected.val, graph.weight row)
    (fun selected =>
      ∏ row ∈ selected.val, (graph.addScalarEdge scalar).weight row)
    (fun selected => by
      change scalar * (∏ row ∈ selected.val, graph.weight row) =
        ∏ row ∈ scalarEdgeLiftSelected selected.val,
          (graph.addScalarEdge scalar).weight row
      exact (graph.scalarEdgeLiftSelected_weightProduct scalar
        selected.val).symm)).symm

end OrderedOpenWeightedGraph
end
end SymPlGH.Bridge
