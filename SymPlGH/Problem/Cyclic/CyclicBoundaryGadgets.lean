module

public import SymPlGH.Problem.Cyclic.CyclicTaggedInstances
public import SymPlGH.Problem.TwoSorted.TwoSortedStripTerminalMarks

/-!
# Cyclic tags on ordered open graphs

Interior vertices close at the full period. Each exposed vertex
records the residual grade after its marks. The output orientation is
encoded by the shore of the port.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Classical

variable {l r n : ℕ} {P : Presentation l r} (R : ResiduePalette P) (period : ℕ)
  (word : Fin n → Bool)

/-- A graph gadget carrying full-period mark tags and distinct ordered exposed vertices. -/
structure CyclicBoundaryGadget where
  graph : PlaneInput
  ports : Fin n ↪ ShoreVertices graph.val
  typed : ∀ i, shoreSide (ports i) = word i
  ordered : graph.HasOrderedBoundary ports
  left : Fin graph.val.leftVertices → List (Fin P.leftFields.length × Fin period)
  right : Fin graph.val.rightVertices → List (Fin P.rightFields.length × Fin period)
  leftLift : ∀ v entry, entry ∈ left v → entry.2.val ≡ R.left_grade entry.1 [MOD R.leftOrder]
  rightLift : ∀ v entry, entry ∈ right v → entry.2.val ≡ R.right_grade entry.1 [MOD R.rightOrder]
  leftClosed : ∀ v, Sum.inl v ∉ Set.range ports →
    ((left v).map fun entry => entry.2.val).sum ≡ graph.val.leftDegree v [MOD period]
  rightClosed : ∀ v, Sum.inr v ∉ Set.range ports →
    ((right v).map fun entry => entry.2.val).sum ≡ graph.val.rightDegree v [MOD period]

namespace CyclicBoundaryGadget

variable {R period word}

/-- Erasure of the tags keeps the actual graph, ports and every underlying label. -/
def toLocal (G : CyclicBoundaryGadget R period word)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) :
    ResidueBoundaryGadget R word where
  input := ⟨G.graph,fun v => (G.left v).map Prod.fst,fun v => (G.right v).map Prod.fst⟩
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  legal := ⟨fun v off => cyclicTaggedWord_erase_legal R.left_grade leftDivides (G.left v)
      (fun _ inside => G.leftLift v _ inside) (G.leftClosed v off),
    fun v off => cyclicTaggedWord_erase_legal R.right_grade rightDivides (G.right v)
      (fun _ inside => G.rightLift v _ inside) (G.rightClosed v off)⟩

/-- The tag that balances the incident degree at each exposed node. -/
def terminalTag (G : CyclicBoundaryGadget R period word) (positive : 0 < period) :
    Fin n → Fin period := fun i =>
  let degree := TwinPhaseCompletionData.boundaryVertexDegree G.graph.val (G.ports i)
  let mass := Sum.elim (fun v => ((G.left v).map fun mark => mark.2.val).sum)
    (fun v => ((G.right v).map fun mark => mark.2.val).sum) (G.ports i)
  ⟨(degree + period - mass % period) % period, Nat.mod_lt _ positive⟩

def tagRow {A : Type*} (grade : A → ℕ) (unit : A) {order period : ℕ}
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (interior : Prop) (degree : ℕ) (row : List A) : List (A × Fin period) :=
  if interior then cyclicTaggedWord grade unit positive localPositive divides degree row
  else row.map fun mark => (mark, ⟨grade mark % period, Nat.mod_lt _ positive⟩)

theorem tagRow_lifts {A : Type*} (grade : A → ℕ) (unit : A) {order period : ℕ}
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (unitGrade : grade unit = 0) (interior : Prop) (degree : ℕ) (row : List A)
    (legal : interior → (row.map grade).sum ≡ degree [MOD order]) :
    ∀ entry ∈ tagRow grade unit positive localPositive divides interior degree row,
      entry.2.val ≡ grade entry.1 [MOD order] := by
  intro entry inside
  by_cases h : interior
  · rw [tagRow,ite_eq_left h] at inside
    exact (cyclicTaggedWord_legal grade unit positive localPositive divides unitGrade degree row
      (legal h)).1 entry inside
  · rw [tagRow,ite_eq_right h] at inside
    obtain ⟨mark,_,rfl⟩ := List.mem_map.mp inside
    exact (Nat.mod_modEq _ period).of_dvd divides

private theorem tagRow_product {A K : Type*} [Monoid K]
    (grade : A → ℕ) (unit : A) {order period : ℕ}
    (positive : 0 < period) (localPositive : 0 < order) (divides : order ∣ period)
    (interior : Prop) (degree : ℕ) (row : List A) (f : A → K) (unitValue : f unit = 1) :
    ((tagRow grade unit positive localPositive divides interior degree row).map
      (fun entry => f entry.1)).prod = (row.map f).prod := by
  by_cases h : interior
  · rw [tagRow,ite_eq_left h]
    exact cyclicTaggedWord_product grade unit positive localPositive divides degree row f unitValue
  · simp only [tagRow,ite_eq_right h,List.map_map,Function.comp_def]

/-- Keep the graph and ports, closing each interior row with full tags. -/
def ofLocal (positive : 0 < period) (leftDivides : R.leftOrder ∣ period)
    (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (G : ResidueBoundaryGadget R word) : CyclicBoundaryGadget R period word where
  graph := G.input.graph
  ports := G.ports
  typed := G.typed
  ordered := G.ordered
  left v := tagRow R.left_grade leftUnit positive R.leftPositive leftDivides
    (Sum.inl v ∉ Set.range G.ports) (G.input.graph.val.leftDegree v) (G.input.leftMarks v)
  right v := tagRow R.right_grade rightUnit positive R.rightPositive rightDivides
    (Sum.inr v ∉ Set.range G.ports) (G.input.graph.val.rightDegree v) (G.input.rightMarks v)
  leftLift v := tagRow_lifts R.left_grade leftUnit positive R.leftPositive leftDivides
    left_grade _ _ _ (G.legal.1 v)
  rightLift v := tagRow_lifts R.right_grade rightUnit positive R.rightPositive rightDivides
    right_grade _ _ _ (G.legal.2 v)
  leftClosed v off := by
    simp only [tagRow,ite_eq_left off]
    exact (cyclicTaggedWord_legal R.left_grade leftUnit positive R.leftPositive leftDivides
      left_grade _ _ (G.legal.1 v off)).2
  rightClosed v off := by
    simp only [tagRow,ite_eq_left off]
    exact (cyclicTaggedWord_legal R.right_grade rightUnit positive R.rightPositive rightDivides
      right_grade _ _ (G.legal.2 v off)).2

set_option backward.isDefEq.respectTransparency false in
/-- Erasing the added tags preserves the entire pinned read. -/
theorem ofLocal_tensor (positive : 0 < period) (leftDivides : R.leftOrder ∣ period)
    (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (leftValue : P.leftFields.get leftUnit = 1) (rightValue : P.rightFields.get rightUnit = 1)
    (G : ResidueBoundaryGadget R word) :
    ((ofLocal positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade G).toLocal
      leftDivides rightDivides).tensor = G.tensor := by
  let H := (ofLocal positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade G).toLocal
    leftDivides rightDivides
  have left (v : Fin G.input.graph.val.leftVertices) :
      gradedProductTable P.leftFields (H.input.leftMarks v) =
        gradedProductTable P.leftFields (G.input.leftMarks v) := by
    funext x
    simpa only [H,ofLocal,toLocal,gradedProductTable_apply,List.map_map,Function.comp_def] using
      tagRow_product R.left_grade leftUnit positive R.leftPositive leftDivides
        (Sum.inl v ∉ Set.range G.ports) _ (G.input.leftMarks v)
        (fun mark => P.leftFields.get mark x) (congrFun leftValue x)
  have right (v : Fin G.input.graph.val.rightVertices) :
      gradedProductTable P.rightFields (H.input.rightMarks v) =
        gradedProductTable P.rightFields (G.input.rightMarks v) := by
    funext y
    simpa only [H,ofLocal,toLocal,gradedProductTable_apply,List.map_map,Function.comp_def] using
      tagRow_product R.right_grade rightUnit positive R.rightPositive rightDivides
        (Sum.inr v ∉ Set.range G.ports) _ (G.input.rightMarks v)
        (fun mark => P.rightFields.get mark y) (congrFun rightValue y)
  funext colour
  rw [H.tensor_eq_weightedRead,G.tensor_eq_weightedRead]
  simp only [left,right]
  rfl

/-- Subspaces of tensors on `n` ports. -/
abbrev RaySpace (P : Presentation l r) (n : ℕ) :=
  Submodule P.field.K ((Fin n → Fin l ⊕ Fin r) → P.field.K)

/-- Nonzero actual rays at one ordered shore word with all full tags allowed. -/
def rays (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) :
    Set (RaySpace P n) :=
  {ray | ∃ G : CyclicBoundaryGadget R period word,
    (G.toLocal leftDivides rightDivides).tensor ≠ 0 ∧
      projectiveRay P.field.K (G.toLocal leftDivides rightDivides).tensor = ray}

/-- Nonzero actual rays with the full tags fixed at the exposed vertices. -/
def raysAt (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (tags : Fin n → Fin period) : Set (RaySpace P n) :=
  {ray | ∃ G : CyclicBoundaryGadget R period word,
    G.terminalTag positive = tags ∧ (G.toLocal leftDivides rightDivides).tensor ≠ 0 ∧
      projectiveRay P.field.K (G.toLocal leftDivides rightDivides).tensor = ray}

/-- Finitely many rays exactly when every tag has finitely many. -/
theorem rays_finite_iff_all_tags (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period) :
    (rays (word := word) leftDivides rightDivides).Finite ↔
      ∀ tags, (raysAt (word := word) positive leftDivides rightDivides tags).Finite := by
  have union : rays (word := word) leftDivides rightDivides =
      ⋃ tags, raysAt (word := word) positive leftDivides rightDivides tags := by
    ext ray
    simp only [rays,raysAt,Set.mem_ofPred_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨G,live,read⟩
      exact ⟨G.terminalTag positive,G,rfl,live,read⟩
    · rintro ⟨_,G,_,live,read⟩
      exact ⟨G,live,read⟩
  rw [union]
  exact ⟨fun finite tags => finite.subset (Set.subset_iUnion _ tags), Set.finite_iUnion⟩

/-- All full-period tag words together give exactly the marked local rays. -/
theorem rays_eq_local (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (leftValue : P.leftFields.get leftUnit = 1) (rightValue : P.rightFields.get rightUnit = 1) :
    rays (word := word) leftDivides rightDivides = ResidueBoundaryGadget.rays R word := by
  apply Set.Subset.antisymm
  · rintro _ ⟨G,live,read⟩
    exact ⟨G.toLocal leftDivides rightDivides,live,read⟩
  · rintro _ ⟨G,live,read⟩
    refine ⟨ofLocal positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade G,?_⟩
    rw [ofLocal_tensor positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade
      leftValue rightValue G]
    exact ⟨live,read⟩

/-- Full cyclic tags and local degree residues give the same finite
raw type at all charge words. The local side can use unmarked ports. -/
theorem finite_raysAt_iff_local_unmarked (positive : 0 < period)
    (leftDivides : R.leftOrder ∣ period) (rightDivides : R.rightOrder ∣ period)
    (leftUnit : Fin P.leftFields.length) (rightUnit : Fin P.rightFields.length)
    (left_grade : R.left_grade leftUnit = 0) (right_grade : R.right_grade rightUnit = 0)
    (leftValue : P.leftFields.get leftUnit = 1) (rightValue : P.rightFields.get rightUnit = 1)
    (leftFold : ∀ row, ∃ mark : Fin P.leftFields.length,
      P.leftFields.get mark = gradedProductTable P.leftFields row)
    (rightFold : ∀ row, ∃ mark : Fin P.rightFields.length,
      P.rightFields.get mark = gradedProductTable P.rightFields row) :
    (∀ tags, (raysAt (word := word) positive leftDivides rightDivides tags).Finite) ↔
      ∀ degree : ResidueBoundaryGadget.ChargeWord R word,
        (ResidueBoundaryGadget.unmarkedRaysAt R word degree).Finite := by
  rw [← rays_finite_iff_all_tags positive leftDivides rightDivides,
    rays_eq_local positive leftDivides rightDivides leftUnit rightUnit left_grade right_grade leftValue rightValue,
    ResidueBoundaryGadget.finite_rays_iff_unmarked_of_terminalProducts leftFold rightFold,
    ResidueBoundaryGadget.unmarkedRays_finite_iff_all_charges]

end CyclicBoundaryGadget
end SymPlGH.TwoSorted
