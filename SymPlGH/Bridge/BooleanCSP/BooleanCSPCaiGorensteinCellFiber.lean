module

public import SymPlGH.Bridge.BooleanCSP.BooleanCSPCaiGorensteinPassageSelectionSplit

/-!
# Independent finite choices inside signed crossing cells

Selecting arbitrary gadget edges in all crossings is equivalent to
choosing a subset of the fixed seven local edges independently at
each crossing. The weighted finite sum therefore factors into the
product of local seven-edge sums.
-/

@[expose] public section

namespace SymPlGH.Bridge.CaiGorenstein

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ} (boundary : ParabolicBoundary n)

/-- The local gadget edges selected at one crossing site. -/
def crossingCellFiber
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (site : BoundaryCrossing n) : Finset (Fin 7) :=
  (cells.filter (fun entry => entry.1 = site)).image Prod.snd

theorem crossingCellFiber_mem
    (cells : Finset (BoundaryCrossing n × Fin 7))
    (site : BoundaryCrossing n) (edge : Fin 7) :
    edge ∈ crossingCellFiber cells site ↔
      (site, edge) ∈ cells := by
  classical
  simp only [crossingCellFiber, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨entry, ⟨hmem, hsite⟩, hedge⟩
    rcases entry with ⟨site', edge'⟩
    simp only at hsite hedge
    subst site'
    subst edge'
    exact hmem
  · intro hmem
    exact ⟨(site, edge), ⟨hmem, rfl⟩, rfl⟩

/-- Assemble one local edge subset at every crossing. -/
def crossingCellUnion
    (selected : BoundaryCrossing n → Finset (Fin 7)) :
    Finset (BoundaryCrossing n × Fin 7) :=
  letI := Fintype.ofFinite (BoundaryCrossing n)
  Finset.univ.biUnion (fun site =>
    (selected site).image (fun edge => (site, edge)))

theorem crossingCellUnion_mem
    (selected : BoundaryCrossing n → Finset (Fin 7))
    (site : BoundaryCrossing n) (edge : Fin 7) :
    (site, edge) ∈ crossingCellUnion selected ↔
      edge ∈ selected site := by
  classical
  simp [crossingCellUnion]

/-- Exact equivalence between the global finite cell-edge set and
its family of local seven-edge sets. -/
def crossingCellFiberEquiv :
    Finset (BoundaryCrossing n × Fin 7) ≃
      (BoundaryCrossing n → Finset (Fin 7)) where
  toFun cells := crossingCellFiber cells
  invFun selected := crossingCellUnion selected
  left_inv cells := by
    ext entry
    rcases entry with ⟨site, edge⟩
    rw [crossingCellUnion_mem, crossingCellFiber_mem]
  right_inv selected := by
    funext site
    ext edge
    rw [crossingCellFiber_mem, crossingCellUnion_mem]

/-- Every independent local-cell weight factors over the crossing
sites when summed over all global selected cell-edge sets. -/
theorem crossingCell_sum_product {K : Type} [CommSemiring K]
    (localWeight : BoundaryCrossing n → Finset (Fin 7) → K) :
    letI := Fintype.ofFinite (BoundaryCrossing n)
    letI := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
    ∑ cells : Finset (BoundaryCrossing n × Fin 7),
        ∏ site : BoundaryCrossing n,
          localWeight site (crossingCellFiber cells site) =
      ∏ site : BoundaryCrossing n,
        ∑ chosen : Finset (Fin 7), localWeight site chosen := by
  let := Fintype.ofFinite (BoundaryCrossing n)
  let := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
  calc
    _ = ∑ selected : BoundaryCrossing n → Finset (Fin 7),
        ∏ site : BoundaryCrossing n, localWeight site (selected site) := by
      apply Fintype.sum_equiv crossingCellFiberEquiv
      intro cells
      rfl
    _ = _ := (Fintype.prod_sum localWeight).symm

/-- The global product of selected signed-cell edge weights is the
product of each crossing's local selected-edge weight. -/
theorem crossingCell_weightProduct {K : Type} [CommMonoid K]
    (weight : Fin 7 → K)
    (cells : Finset (BoundaryCrossing n × Fin 7)) :
    letI := Fintype.ofFinite (BoundaryCrossing n)
    ∏ cell ∈ cells, weight cell.2 =
      ∏ site : BoundaryCrossing n,
        ∏ edge ∈ crossingCellFiber cells site, weight edge := by
  let := Fintype.ofFinite (BoundaryCrossing n)
  apply Finset.prod_finset_product cells Finset.univ
    (crossingCellFiber cells)
  intro pair
  rcases pair with ⟨site, edge⟩
  simpa only [Finset.mem_univ, true_and] using
    (crossingCellFiber_mem cells site edge).symm

/-- A local acceptance predicate and local weight can be summed at
each crossing independently, with every global cell-edge subset
counted exactly once. -/
theorem crossingCell_sum_local {K : Type} [CommSemiring K]
    (accept : BoundaryCrossing n → Finset (Fin 7) → Prop)
    (weight : BoundaryCrossing n → Finset (Fin 7) → K) :
    letI := Fintype.ofFinite (BoundaryCrossing n)
    letI := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
    ∑ cells : Finset (BoundaryCrossing n × Fin 7),
      ∏ site : BoundaryCrossing n,
        (if accept site (crossingCellFiber cells site) then
          weight site (crossingCellFiber cells site) else 0) =
    ∏ site : BoundaryCrossing n,
      ∑ chosen : Finset (Fin 7),
        (if accept site chosen then weight site chosen else 0) :=
  crossingCell_sum_product
    (fun site chosen => if accept site chosen then weight site chosen else 0)

/-- The seven-edge finite sum in one cell is its actual open-graph signature. -/
theorem crossingCell_localSignature {K : Type} [Field K]
    (word : Fin 4 → Fin 2) :
    (∑ chosen : Finset (Fin 7),
      if (caiGorensteinCrossoverGraph K).IsPerfectMatching word chosen then
        ∏ edge ∈ chosen, (caiGorensteinCrossoverGraph K).weight edge else 0) =
      (caiGorensteinCrossoverGraph K).signature word := by
  classical
  rw [OrderedOpenWeightedGraph.signature, Finset.sum_filter]

/-- Independent perfect-matching choices in all cells multiply their
actual signed crossover signatures. -/
theorem crossingCell_sum_signature {K : Type} [Field K]
    (word : BoundaryCrossing n → Fin 4 → Fin 2) :
    letI := Fintype.ofFinite (BoundaryCrossing n)
    letI := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
    (∑ cells : Finset (BoundaryCrossing n × Fin 7),
      ∏ site : BoundaryCrossing n,
        (if (caiGorensteinCrossoverGraph K).IsPerfectMatching (word site)
            (crossingCellFiber cells site) then
          ∏ edge ∈ crossingCellFiber cells site,
            (caiGorensteinCrossoverGraph K).weight edge else 0)) =
      ∏ site : BoundaryCrossing n,
        (caiGorensteinCrossoverGraph K).signature (word site) := by
  let := Fintype.ofFinite (BoundaryCrossing n)
  let := Fintype.ofFinite (BoundaryCrossing n × Fin 7)
  calc
    _ = ∏ site : BoundaryCrossing n,
          ∑ chosen : Finset (Fin 7),
            (if (caiGorensteinCrossoverGraph K).IsPerfectMatching (word site) chosen then
              ∏ edge ∈ chosen, (caiGorensteinCrossoverGraph K).weight edge else 0) :=
      crossingCell_sum_local
        (accept := fun site chosen =>
          (caiGorensteinCrossoverGraph K).IsPerfectMatching (word site) chosen)
        (weight := fun _ chosen =>
          ∏ edge ∈ chosen, (caiGorensteinCrossoverGraph K).weight edge)
    _ = _ := Finset.prod_congr rfl (fun site _ => crossingCell_localSignature (word site))

end

end SymPlGH.Bridge.CaiGorenstein
