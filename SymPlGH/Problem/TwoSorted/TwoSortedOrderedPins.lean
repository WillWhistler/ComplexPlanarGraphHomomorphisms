module

public import SymPlGH.Problem.Local.LocalPeriodRawType

/-!
# Ordered pins and vertex weights

The port map is an embedding, so every exposed vertex is assigned
once. Projection of physical colours to classes preserves the
left and right pin arrays.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical BigOperators

variable {n l r c d : ℕ}

/-- A pin read at its actual port recovers precisely that colour. -/
theorem portState_atPort {V C : Type} (ports : Fin n ↪ V) (colour : Fin n → C) (i : Fin n) :
    portState ports colour (ports i) = some (colour i) := by
  have hit : ∃ j, ports j = ports i := ⟨i,rfl⟩
  rw [portState,dite_eq_left hit,ports.injective (Classical.choose_spec hit)]

/-- The port state of a mapped colouring is the mapped port state. -/
theorem portState_mapColour {V C D : Type} (ports : Fin n ↪ V)
    (f : C → D) (colour : Fin n → C) (v : V) :
    portState ports (f ∘ colour) v = (portState ports colour v).map f := by
  unfold portState
  split_ifs <;> rfl

/-- The pin at a left vertex given by a boundary colouring, if the vertex is a port with a left
    colour. -/
def boundaryLeftPin {g : GraphCode} (ports : Fin n ↪ ShoreVertices g)
    (colour : Fin n → Fin l ⊕ Fin r) (v : Fin g.leftVertices) : Option (Fin l) :=
  (portState ports colour (.inl v)).bind leftState

/-- The pin at a right vertex given by a boundary colouring, if the vertex is a port with a right
    colour. -/
def boundaryRightPin {g : GraphCode} (ports : Fin n ↪ ShoreVertices g)
    (colour : Fin n → Fin l ⊕ Fin r) (v : Fin g.rightVertices) : Option (Fin r) :=
  (portState ports colour (.inr v)).bind rightState

/-- Mapping the colour classes commutes with the left boundary pins. -/
@[simp] theorem boundaryLeftPin_mapClass {g : GraphCode} (ports : Fin n ↪ ShoreVertices g)
    (f : Fin l → Fin c) (h : Fin r → Fin d) (colour : Fin n → Fin l ⊕ Fin r)
    (v : Fin g.leftVertices) :
    boundaryLeftPin ports (Sum.map f h ∘ colour) v = (boundaryLeftPin ports colour v).map f := by
  unfold boundaryLeftPin
  rw [portState_mapColour]
  rcases portState ports colour (.inl v) with _ | (a | b) <;> rfl

/-- Mapping the colour classes commutes with the right boundary pins. -/
@[simp] theorem boundaryRightPin_mapClass {g : GraphCode} (ports : Fin n ↪ ShoreVertices g)
    (f : Fin l → Fin c) (h : Fin r → Fin d) (colour : Fin n → Fin l ⊕ Fin r)
    (v : Fin g.rightVertices) :
    boundaryRightPin ports (Sum.map f h ∘ colour) v = (boundaryRightPin ports colour v).map h := by
  unfold boundaryRightPin
  rw [portState_mapColour]
  rcases portState ports colour (.inr v) with _ | (a | b) <;> rfl

/-- A left vertex has no boundary pin exactly when it is not a port. -/
theorem boundaryLeftPin_eq_none_iff {g : GraphCode} (ports : Fin n ↪ ShoreVertices g)
    (colour : Fin n → Fin l ⊕ Fin r) (matching : ∀ i, shoreSide (colour i) = shoreSide (ports i))
    (v : Fin g.leftVertices) : boundaryLeftPin ports colour v = none ↔ Sum.inl v ∉ Set.range ports := by
  by_cases hit : ∃ i, ports i = Sum.inl v
  · have iRead := Classical.choose_spec hit
    have colourSide := matching (Classical.choose hit)
    rw [iRead] at colourSide
    unfold boundaryLeftPin
    rw [portState,dite_eq_left hit]
    cases read : colour (Classical.choose hit) with
    | inl a => simp [leftState,Set.mem_range,hit]
    | inr b => simp [read,shoreSide] at colourSide
  · simp [boundaryLeftPin,portState,hit,Set.mem_range]

/-- A right vertex has no boundary pin exactly when it is not a port. -/
theorem boundaryRightPin_eq_none_iff {g : GraphCode} (ports : Fin n ↪ ShoreVertices g)
    (colour : Fin n → Fin l ⊕ Fin r) (matching : ∀ i, shoreSide (colour i) = shoreSide (ports i))
    (v : Fin g.rightVertices) : boundaryRightPin ports colour v = none ↔ Sum.inr v ∉ Set.range ports := by
  by_cases hit : ∃ i, ports i = Sum.inr v
  · have iRead := Classical.choose_spec hit
    have colourSide := matching (Classical.choose hit)
    rw [iRead] at colourSide
    unfold boundaryRightPin
    rw [portState,dite_eq_left hit]
    cases read : colour (Classical.choose hit) with
    | inl a => simp [read,shoreSide] at colourSide
    | inr b => simp [rightState,Set.mem_range,hit]
  · simp [boundaryRightPin,portState,hit,Set.mem_range]

/-- The tensor at a correctly typed assignment is the joint pinned
value at exactly the ordered boundary vertices. -/
theorem ResidueBoundaryGadget.tensor_eq_boundaryPins
    {P : Presentation l r} {R : ResiduePalette P} {word : Fin n → Bool}
    (G : ResidueBoundaryGadget R word) (colour : Fin n → Fin l ⊕ Fin r)
    (matching : ∀ i, shoreSide (colour i) = word i) :
    G.tensor colour = G.input.pinnedValue (boundaryLeftPin G.ports colour)
      (boundaryRightPin G.ports colour) := by
  rw [ResidueBoundaryGadget.tensor,ite_eq_left matching]
  rfl

variable {K V C : Type} [CommMonoid K] [Fintype V]

/-- A vertex product over optional pins is the product over
the stated port order, with every private factor equal to one. -/
theorem prod_portState (ports : Fin n ↪ V) (colour : Fin n → C) (weight : V → C → K) :
    (∏ v, ((portState ports colour v).map (weight v)).getD 1) =
      ∏ i, weight (ports i) (colour i) := by
  let occupied : Finset V := Finset.univ.map ports
  let term (v : V) := ((portState ports colour v).map (weight v)).getD 1
  calc
    _ = ∏ v ∈ occupied, term v := by
      symm
      apply Finset.prod_subset (Finset.subset_univ occupied)
      intro v _ outside
      have missed : ¬ ∃ i, ports i = v := by
        rintro ⟨i,read⟩
        exact outside (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,read⟩)
      simp [term,portState,missed]
    _ = ∏ i, term (ports i) := Finset.prod_map _ _ _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      simp [term,portState_atPort]

end SymPlGH.TwoSorted
