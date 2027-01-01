module

public import SymPlGH.Problem.TwoSorted.TwoSortedVariableRootedMacroCode
public import SymPlGH.Problem.TwoSorted.TwoSortedNumberedOpenRead

/-!
# Weighted value of numbered rooted attachments

The private weights at each root belong to its own finite rooted
macro. Summing its private colours leaves one effective weight at
the old vertex, with every selected occurrence kept in the query.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (toPlanarHomGraph)
open PlanarHom.MultiGraph
open scoped Classical BigOperators

variable {V E : Type} [Fintype V] [Fintype E]
  {l r : ℕ} {K : Type} [Field K]

private theorem leftPin_empty {g : GraphCode} (ports : Fin 0 ↪ ShoreVertices g)
    (pins : Fin 0 → Fin l ⊕ Fin r) (v : Fin g.leftVertices) :
    boundaryLeftPin ports pins v = none := by
  unfold boundaryLeftPin portState
  rw [dite_eq_right (by rintro ⟨i,_⟩; exact i.elim0)]
  rfl

private theorem rightPin_empty {g : GraphCode} (ports : Fin 0 ↪ ShoreVertices g)
    (pins : Fin 0 → Fin l ⊕ Fin r) (v : Fin g.rightVertices) :
    boundaryRightPin ports pins v = none := by
  unfold boundaryRightPin portState
  rw [dite_eq_right (by rintro ⟨i,_⟩; exact i.elim0)]
  rfl

/-- A numbered closed occurrence sum has no pin factors. -/
theorem ShoreOccurrenceGraph.weightedGraphValue_eq_numbered
    (G : ShoreOccurrenceGraph V E) {code : GraphCode} {valid : code.Valid}
    (rename : IncidenceEquiv G.graph (toPlanarHomGraph (code.toGraph valid)))
    (sideRead : ∀ v, shoreSide (rename.vertex v) = G.side v)
    (kernel : Fin l → Fin r → K) (weight : V → Fin (l+r) → K) :
    weightedPinnedGraphValue G.graph (symmetricBlock kernel)
      (fun v => sideSupportedWeight (G.side v) (weight v))
      (Fin.elim0 : Fin 0 → V) (Fin.elim0 : Fin 0 → Fin (l+r)) =
      code.weightedBaseValue valid kernel (G.leftWeight rename weight) (G.rightWeight rename weight) := by
  let p : Fin 0 ↪ V := ⟨Fin.elim0,fun i _ _ => i.elim0⟩
  let shades : Fin 0 → Fin l ⊕ Fin r := Fin.elim0
  have read := G.weightedPinnedGraphValue_eq_numbered rename sideRead kernel weight p
    (fun _ => false) (fun i => i.elim0) shades
  have typed : ∀ i : Fin 0, shoreSide (shades i) = false := fun i => i.elim0
  dsimp only at read
  simp only [ite_eq_left typed,leftPin_empty,rightPin_empty,pinIndicator,mul_one] at read
  convert read using 1
  congr 1
  exact funext fun i => i.elim0

omit [Fintype V] [Fintype E] in
/-- Private and old weights of a two-shore variable macro placement. -/
structure VariableMacroWeights (g : GraphCode) (same opposite l r : ℕ) (K : Type) where
  leftRoot : Fin g.leftVertices → Fin l → K
  rightRoot : Fin g.rightVertices → Fin r → K
  leftSame : Fin g.leftVertices → Fin same → Fin l → K
  leftOpposite : Fin g.leftVertices → Fin opposite → Fin r → K
  rightSame : Fin g.rightVertices → Fin same → Fin r → K
  rightOpposite : Fin g.rightVertices → Fin opposite → Fin l → K

namespace VariableMacroWeights

variable {g : GraphCode} {same opposite : ℕ} (W : VariableMacroWeights g same opposite l r K)

/-- The vertices of the graph with macros attached: base vertices and the private macro vertices. -/
abbrev Vertex (g : GraphCode) (same opposite : ℕ) :=
  ShoreVertices g ⊕ (Σ _ : ShoreVertices g, Fin same ⊕ Fin opposite)

/-- The shore of a private macro vertex. -/
def privateSide (v : ShoreVertices g) (w : Fin same ⊕ Fin opposite) : Bool :=
  match v,w with
  | .inl _,.inl _ => false
  | .inl _,.inr _ => true
  | .inr _,.inl _ => true
  | .inr _,.inr _ => false

/-- The shore of a vertex of the attached graph. -/
def side : Vertex g same opposite → Bool :=
  Sum.elim shoreSide (fun p => privateSide p.1 p.2)

/-- The weight of a base vertex. -/
def rootWeight (v : ShoreVertices g) : Fin (l+r) → K :=
  mergeShoreWeights W.leftRoot W.rightRoot v

/-- The weight of a private macro vertex. -/
def privateWeight (v : ShoreVertices g) (site : Fin same ⊕ Fin opposite) : Fin (l+r) → K :=
  match v with
  | .inl i => mergeShoreWeights (W.leftSame i) (W.leftOpposite i) site
  | .inr j => mergeShoreWeights (W.rightOpposite j) (W.rightSame j) site.swap

/-- The weight of a vertex of the attached graph. -/
def weight : Vertex g same opposite → Fin (l+r) → K :=
  Sum.elim W.rootWeight (fun p => W.privateWeight p.1 p.2)

/-- The weight of a numbered left vertex of the attached graph. -/
def outputLeft (v : Fin (g.macroLeftVertices same opposite)) (x : Fin l) : K :=
  W.weight ((g.macroVertexEquiv same opposite).symm (.inl v)) (finSumFinEquiv (Sum.inl x))

/-- The weight of a numbered right vertex of the attached graph. -/
def outputRight (v : Fin (g.macroRightVertices same opposite)) (y : Fin r) : K :=
  W.weight ((g.macroVertexEquiv same opposite).symm (.inr v)) (finSumFinEquiv (Sum.inr y))

/-- The numbering of macro vertices preserves shore sides. -/
theorem side_numbered (v : Vertex g same opposite) :
    shoreSide (g.macroVertexEquiv same opposite v) = side v := by
  rcases v with (i | j) | ⟨(i | j),(v | w)⟩
  · exact congrArg shoreSide (g.macroVertexEquiv_oldLeft same opposite i)
  · exact congrArg shoreSide (g.macroVertexEquiv_oldRight same opposite j)
  · exact congrArg shoreSide (g.macroVertexEquiv_leftSame same opposite i v)
  · exact congrArg shoreSide (g.macroVertexEquiv_leftOpposite same opposite i w)
  · exact congrArg shoreSide (g.macroVertexEquiv_rightSame same opposite j v)
  · exact congrArg shoreSide (g.macroVertexEquiv_rightOpposite same opposite j w)

variable (left : Fin g.leftVertices → VariableRootedBipartiteMacro same opposite)
  (right : Fin g.rightVertices → VariableRootedBipartiteMacro same opposite)

private def occurrenceGraph (valid : g.Valid) :
    ShoreOccurrenceGraph (Vertex g same opposite)
      (Fin g.edges.length ⊕ Σ v : ShoreVertices g, Fin (g.variableMacroAt left right v).1) where
  graph := g.variableMacroFamilyGraph left right valid
  side := side
  sourceLeft := by
    intro e
    change side ((g.variableMacroFamilyGraph left right valid).src e) = false
    rw [← side_numbered]
    exact (congrArg shoreSide ((g.variableMacroIncidenceEquiv left right valid).src_eq e)).symm
  targetRight := by
    intro e
    change side ((g.variableMacroFamilyGraph left right valid).dst e) = true
    rw [← side_numbered]
    exact (congrArg shoreSide ((g.variableMacroIncidenceEquiv left right valid).dst_eq e)).symm

/-- The rooted value of the macro at a base vertex. -/
def read (kernel : Fin l → Fin r → K) (root : ShoreVertices g) : Fin (l+r) → K :=
  rootedWeightedValue (g.variableMacroRooted left right root) (symmetricBlock kernel)
    (fun site => sideSupportedWeight (privateSide root site) (W.privateWeight root site))

/-- The effective weight of a left base vertex: its weight times the rooted value of its macro. -/
def effectiveLeft (kernel : Fin l → Fin r → K) (root : Fin g.leftVertices) (x : Fin l) : K :=
  W.leftRoot root x * W.read left right kernel (.inl root) (finSumFinEquiv (Sum.inl x))

/-- The effective weight of a right base vertex: its weight times the rooted value of its macro. -/
def effectiveRight (kernel : Fin l → Fin r → K) (root : Fin g.rightVertices) (y : Fin r) : K :=
  W.rightRoot root y * W.read left right kernel (.inr root) (finSumFinEquiv (Sum.inr y))

private theorem host_weights (kernel : Fin l → Fin r → K) (v : ShoreVertices g)
    (x : Fin (l+r)) :
    sideSupportedWeight (shoreSide v) (W.rootWeight v) x * W.read left right kernel v x =
      sideSupportedWeight (shoreSide v)
        (mergeShoreWeights (W.effectiveLeft left right kernel) (W.effectiveRight left right kernel) v) x := by
  obtain ⟨z,rfl⟩ := finSumFinEquiv.surjective x
  rcases v with a | b <;> rcases z with i | j
  all_goals simp [sideSupportedWeight,rootWeight,effectiveLeft,effectiveRight,mergeShoreWeights]

set_option backward.isDefEq.respectTransparency false in
/-- A closed variable macro graph reads each effective host weight
exactly, with both the private and root weights in their printed rows. -/
theorem closed_value (kernel : Fin l → Fin r → K) (valid : g.Valid) :
    (g.attachVariableMacroFamilies left right).weightedBaseValue
      (g.attachVariableMacroFamilies_valid left right valid) kernel W.outputLeft W.outputRight =
    g.weightedBaseValue valid kernel (W.effectiveLeft left right kernel) (W.effectiveRight left right kernel) := by
  let G := occurrenceGraph left right valid
  let rename := g.variableMacroIncidenceEquiv left right valid
  have numbered := G.weightedGraphValue_eq_numbered rename side_numbered kernel W.weight
  change _ = (g.attachVariableMacroFamilies left right).weightedBaseValue
    (g.attachVariableMacroFamilies_valid left right valid) kernel W.outputLeft W.outputRight at numbered
  rw [← numbered]
  let old (v : ShoreVertices g) := sideSupportedWeight (shoreSide v) (W.rootWeight v)
  let other (v : ShoreVertices g) (site : Fin same ⊕ Fin opposite) :=
    sideSupportedWeight (privateSide v site) (W.privateWeight v site)
  have same : (fun v => sideSupportedWeight (G.side v) (W.weight v)) =
      Sum.elim old (fun p => other p.1 p.2) := by
    funext v
    cases v <;> rfl
  rw [same]
  change weightedPinnedGraphValue
    ((toPlanarHomGraph (g.toGraph valid)).attachFamily id (g.variableMacroRooted left right))
    (symmetricBlock kernel) (Sum.elim old (fun p => other p.1 p.2))
    (Sum.inl ∘ (Fin.elim0 : Fin 0 → ShoreVertices g)) (Fin.elim0 : Fin 0 → Fin (l+r)) = _
  rw [weightedPinnedGraphValue_attachFamily (toPlanarHomGraph (g.toGraph valid)) id
    (g.variableMacroRooted left right) (symmetricBlock kernel) old other
    (Fin.elim0 : Fin 0 → ShoreVertices g) (Fin.elim0 : Fin 0 → Fin (l+r))]
  let base := g.shoreOccurrence valid
  let common : IncidenceEquiv base.graph base.graph :=
    ⟨Equiv.refl _,Equiv.refl _,fun _ => rfl,fun _ => rfl⟩
  let effective := mergeShoreWeights (W.effectiveLeft left right kernel) (W.effectiveRight left right kernel)
  have host := base.weightedGraphValue_eq_numbered common (fun _ => rfl) kernel effective
  have readLeft : base.leftWeight common effective = W.effectiveLeft left right kernel := by
    funext v x
    exact mergeShoreWeights_left _ _ v x
  have readRight : base.rightWeight common effective = W.effectiveRight left right kernel := by
    funext v y
    exact mergeShoreWeights_right _ _ v y
  rw [readLeft,readRight] at host
  rw [← host]
  unfold weightedPinnedGraphValue
  apply Finset.sum_congr rfl
  intro a _
  simp only [Fintype.prod_empty,one_mul,id_eq]
  let scale (v : ShoreVertices g) := W.read left right kernel v (a v)
  change ((∏ v, old v (a v)) * _) * (∏ v, scale v) =
    (∏ v, sideSupportedWeight (shoreSide v) (effective v) (a v)) * _
  have vertexFactors :
      (∏ v, sideSupportedWeight (shoreSide v) (effective v) (a v)) =
        ∏ v, old v (a v) * scale v := by
    apply Finset.prod_congr rfl
    intro v _
    exact (W.host_weights left right kernel v (a v)).symm
  rw [vertexFactors,Finset.prod_mul_distrib]
  ac_rfl

end VariableMacroWeights

end SymPlGH.TwoSorted
