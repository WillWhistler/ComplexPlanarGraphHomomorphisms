module

public import SymPlGH.Evaluation.Ordinary.ClassCodeAtoms
public import SymPlGH.Evaluation.Ordinary.StructuralBraid
public import SymPlGH.Evaluation.Structural.Transparency
public import SymPlGH.Problem.Ordinary.OrdinaryAnchoredUnitary

@[expose] public section

attribute [local simp] Function.swap

/-!
# Item 2 at the end rail

Theorem 17.5 (the coefficients of any two-anchor unitary on a strand are in `D`, by the
partial-isometry and fixed-algebra argument for anchored channels) and Lemma 17.6. The end-rail
factor `G = R₁₂ (R²)₂₃ R₁₂*` of the
double passage, read with its third rail first, is a placed unitary of the class library fixing
every vector constant on the host rail (unit flips) and the vector `η ⊗ η` on the ancilla rails.
`PlacedRectangular.anchored_host_expectation` makes its host channel a member of the
anchored expectation family. The common expectation of the uniform code model is below it, so
every fixed point of the common expectation is fixed by the host channel and commutes with its
Kraus operators, the third-rail coefficients; these therefore lie in the code
(`hostKraus_mem_code`, `endRailCoefficients_of_lift`).
-/

noncomputable section

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Kraus

variable {C : Type} [Fintype C] [DecidableEq C] [Nonempty C] {Lib : OrderedTensorLibrary C ℂ}
  (S : PlacedUniformCodeModel Lib (RingHom.id ℂ))

/-- **Maximality of the code** (for Lemma 17.6): the Kraus operators of an anchored host expectation
lie in the code. -/
theorem hostKraus_mem_code (T : Matrix (C × (C × C)) (C × (C × C)) ℂ) (iso : Tᴴ * T = 1)
    (coiso : T * Tᴴ = 1)
    (member : unitaryHostChannel T ∈ PlacedAnchoredChannel.expectationFamily Lib (RingHom.id ℂ))
    (z : (C × C) × (C × C)) :
    adjacentKraus (unitaryHostKraus T) z ∈ (codeAtomsOf S).code := by
  apply mem_code_of_fixed
  apply S.split.commutantChannel_fixes_of_commutes
  intro Y hY
  have fixF : unitaryHostChannel T *ᵥ ChannelProjection.entries Y =
      ChannelProjection.entries Y := by
    obtain ⟨_, h2⟩ := S.common _ member
    rw [← hY, Matrix.mulVec_mulVec, h2]
  have unit := unitaryHostChannel_identities T iso coiso
  exact ((normalizedGramChannel_fixed_iff_commutes_of_identities (unitaryHostKraus T)
    Fintype.card_pos unit.1 unit.2 Y).mp fixF z).1

end Kraus

section Rails

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Entrywise formula for `rail12 X` applied to a vector: `X` acts on the first two wires. -/
theorem rail12_mulVec (X : Matrix (V × V) (V × V) ℂ) (g : V × (V × V) → ℂ) (i j k : V) :
    (rail12 X *ᵥ g) (i, (j, k)) = ∑ i', ∑ j', X (i, j) (i', j') * g (i', (j', k)) := by
  simp only [Matrix.mulVec, dotProduct, rail12, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Entrywise formula for `rail23 X` applied to a vector: `X` acts on the last two wires. -/
theorem rail23_mulVec (X : Matrix (V × V) (V × V) ℂ) (g : V × (V × V) → ℂ) (i j k : V) :
    (rail23 X *ᵥ g) (i, (j, k)) = ∑ j', ∑ k', X (j, k) (j', k') * g (i, (j', k')) := by
  simp only [Matrix.mulVec, dotProduct, rail23, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
    simp [Ne.symm hb]
  · simp

end Rails

section Rails2

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The adjoint of `rail12 X` is `rail12 Xᴴ`. -/
theorem rail12_conjTranspose (X : Matrix (V × V) (V × V) ℂ) : (rail12 X)ᴴ = rail12 Xᴴ := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  by_cases h : k' = k
  · subst h; simp [rail12, Matrix.conjTranspose_apply]
  · simp [rail12, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- The adjoint of `rail23 X` is `rail23 Xᴴ`. -/
theorem rail23_conjTranspose (X : Matrix (V × V) (V × V) ℂ) : (rail23 X)ᴴ = rail23 Xᴴ := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  by_cases h : i' = i
  · subst h; simp [rail23, Matrix.conjTranspose_apply]
  · simp [rail23, Matrix.conjTranspose_apply, h, Ne.symm h]

/-- Multiplying by `rail12 X` and `rail12 Y` in turn is multiplying by `rail12 (X * Y)`. -/
theorem rail12_mul_assoc (X Y : Matrix (V × V) (V × V) ℂ) (Z : Matrix (V × (V × V)) (V × (V × V)) ℂ) :
    rail12 X * (rail12 Y * Z) = rail12 (X * Y) * Z := by
  rw [← Matrix.mul_assoc, rail12_mul]

/-- Multiplying by `rail23 X` and `rail23 Y` in turn is multiplying by `rail23 (X * Y)`. -/
theorem rail23_mul_assoc (X Y : Matrix (V × V) (V × V) ℂ) (Z : Matrix (V × (V × V)) (V × (V × V)) ℂ) :
    rail23 X * (rail23 Y * Z) = rail23 (X * Y) * Z := by
  rw [← Matrix.mul_assoc, rail23_mul]

/-- `rail12` of the identity is the identity. -/
theorem rail12_one : rail12 (1 : Matrix (V × V) (V × V) ℂ) = 1 := by
  rw [rail12_eq, Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- `rail23` of the identity is the identity. -/
theorem rail23_one : rail23 (1 : Matrix (V × V) (V × V) ℂ) = 1 := by
  rw [rail23_eq, Matrix.one_kronecker_one]

/-- `rail12 X` on a vector constant on the third rail. -/
theorem rail12_mulVec_const (X : Matrix (V × V) (V × V) ℂ) (h : V × V → ℂ) :
    rail12 X *ᵥ (fun p : V × (V × V) => h (p.1, p.2.1)) = fun p => (X *ᵥ h) (p.1, p.2.1) := by
  funext ⟨i, j, k⟩
  rw [rail12_mulVec]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- A two-rail operator whose sums over the second input are identities fixes vectors constant
on that rail. -/
theorem rail23_mulVec_const (X : Matrix (V × V) (V × V) ℂ)
    (col : ∀ j k j', ∑ k', X (j, k) (j', k') = if j = j' then 1 else 0) (h : V × V → ℂ) :
    rail23 X *ᵥ (fun p : V × (V × V) => h (p.1, p.2.1)) = fun p => h (p.1, p.2.1) := by
  funext ⟨i, j, k⟩
  rw [rail23_mulVec]
  simp only [← Finset.sum_mul, col]
  simp

end Rails2

section Four

variable {n : ℕ} (D : TriangleData n)

/-- The four-cycle is a coisometry. -/
theorem four_coisometry : fourCycle D * (fourCycle D)ᴴ = 1 := by
  rw [mul_eq_one_comm]
  exact fourCycle_unitary D

/-- `R(e_j ⊗ η) = η ⊗ e_j`. -/
theorem four_mulVec_left (j : Fin n) :
    fourCycle D *ᵥ (fun q : Fin n × Fin n => if q.1 = j then (1 : ℂ) else 0) =
      fun q => if q.2 = j then 1 else 0 := by
  funext ⟨y, e'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    exact fourCycle_unit_right D y e' j
  · intro b _ hb; simp [hb]
  · simp

/-- `R(η ⊗ e_j) = e_j ⊗ η`. -/
theorem four_mulVec_right (j : Fin n) :
    fourCycle D *ᵥ (fun q : Fin n × Fin n => if q.2 = j then (1 : ℂ) else 0) =
      fun q => if q.1 = j then 1 else 0 := by
  funext ⟨z, x'⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero]
  have : ∀ x, (∑ y : Fin n, if y = j then fourCycle D (z, x') (x, y) else 0) =
      fourCycle D (z, x') (x, j) := fun x => by simp
  simp only [this]
  exact fourCycle_unit_left D z x' j

/-- The rows of the four-cycle sum to `1`. -/
theorem four_rowSum (i j : Fin n) : ∑ i', ∑ j', fourCycle D (i, j) (i', j') = 1 := by
  have := fun i' => fourCycle_unit_right D i j i'
  simp only [this]
  simp

/-- The square of the four-cycle fixes the indicator of the first coordinate being `j`. -/
theorem four_sq_mulVec_left (j : Fin n) :
    (fourCycle D * fourCycle D) *ᵥ (fun q : Fin n × Fin n => if q.1 = j then (1 : ℂ) else 0) =
      fun q => if q.1 = j then 1 else 0 := by
  rw [← Matrix.mulVec_mulVec, four_mulVec_left, four_mulVec_right]

/-- The square of the four-cycle fixes the indicator of the second coordinate being `j`. -/
theorem four_sq_mulVec_right (j : Fin n) :
    (fourCycle D * fourCycle D) *ᵥ (fun q : Fin n × Fin n => if q.2 = j then (1 : ℂ) else 0) =
      fun q => if q.2 = j then 1 else 0 := by
  rw [← Matrix.mulVec_mulVec, four_mulVec_right, four_mulVec_left]

/-- The square of the four-cycle has column sums over the second output equal to the indicator of
    `j = j'`. -/
theorem four_sq_col (j k j' : Fin n) :
    ∑ k', (fourCycle D * fourCycle D) (j, k) (j', k') = if j = j' then 1 else 0 := by
  have := congrFun (four_sq_mulVec_left D j') (j, k)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at this
  rw [Finset.sum_eq_single j'] at this
  · simpa using this
  · intro b _ hb; simp [hb]
  · simp

/-- The square of the four-cycle has column sums over the first output equal to the indicator of `k
    = k'`. -/
theorem four_sq_colLeft (j k k' : Fin n) :
    ∑ j', (fourCycle D * fourCycle D) (j, k) (j', k') = if k = k' then 1 else 0 := by
  have := congrFun (four_sq_mulVec_right D k') (j, k)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_eq_single k']
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- The rows of the adjoint four-cycle sum to `1`. -/
theorem four_adj_rowSum (i j : Fin n) : ∑ i', ∑ j', (fourCycle D)ᴴ (i, j) (i', j') = 1 := by
  have one : fourCycle D *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    funext ⟨i, j⟩
    simp only [Matrix.mulVec, dotProduct, mul_one, Fintype.sum_prod_type]
    exact four_rowSum D i j
  have h : (fourCycle D)ᴴ *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1 := by
    conv_lhs => rw [← one]
    rw [Matrix.mulVec_mulVec, fourCycle_unitary, Matrix.one_mulVec]
  have := congrFun h (i, j)
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using this

/-- The square of the four-cycle is unitary. -/
theorem four_sq_unitary :
    (fourCycle D)ᴴ * (fourCycle D)ᴴ * (fourCycle D * fourCycle D) = 1 := by
  rw [Matrix.mul_assoc,
    ← Matrix.mul_assoc (fourCycle D)ᴴ (fourCycle D) (fourCycle D), fourCycle_unitary,
    Matrix.one_mul, fourCycle_unitary]

/-- The end-rail factor is unitary. -/
theorem endRailFactor_isometry : (endRailFactor D)ᴴ * endRailFactor D = 1 := by
  unfold endRailFactor
  simp only [Matrix.conjTranspose_mul, rail12_conjTranspose, rail23_conjTranspose,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [rail12_mul_assoc, fourCycle_unitary, rail12_one, Matrix.one_mul, rail23_mul_assoc,
    four_sq_unitary, rail23_one, Matrix.one_mul, rail12_mul, four_coisometry, rail12_one]

/-- The end-rail factor is a coisometry. -/
theorem endRailFactor_coisometry : endRailFactor D * (endRailFactor D)ᴴ = 1 := by
  rw [mul_eq_one_comm]
  exact endRailFactor_isometry D

/-- The end-rail factor fixes every vector constant on the third rail (two unit flips). -/
theorem endRailFactor_mulVec_const (h : Fin n × Fin n → ℂ) :
    endRailFactor D *ᵥ (fun p : Fin n × (Fin n × Fin n) => h (p.1, p.2.1)) =
      fun p => h (p.1, p.2.1) := by
  unfold endRailFactor
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rail12_mulVec_const,
    rail23_mulVec_const _ (four_sq_col D), rail12_mulVec_const, Matrix.mulVec_mulVec,
    four_coisometry, Matrix.one_mulVec]

/-- The end-rail factor fixes `η ⊗ η ⊗ v`. -/
theorem endRailFactor_mulVec_anchor (v : Fin n → ℂ) :
    endRailFactor D *ᵥ (fun p : Fin n × (Fin n × Fin n) => v p.2.2) = fun p => v p.2.2 := by
  unfold endRailFactor
  have s1 : rail12 (fourCycle D)ᴴ *ᵥ (fun p : Fin n × (Fin n × Fin n) => v p.2.2) = fun p => v p.2.2 := by
    funext ⟨i, j, k⟩
    rw [rail12_mulVec]
    simp only [← Finset.sum_mul]
    rw [four_adj_rowSum, one_mul]
  have s2 : rail23 (fourCycle D * fourCycle D) *ᵥ (fun p : Fin n × (Fin n × Fin n) => v p.2.2) = fun p => v p.2.2 := by
    funext ⟨i, j, k⟩
    rw [rail23_mulVec, Finset.sum_comm]
    simp only [← Finset.sum_mul, four_sq_colLeft]
    simp
  have s3 : rail12 (fourCycle D) *ᵥ (fun p : Fin n × (Fin n × Fin n) => v p.2.2) = fun p => v p.2.2 := by
    funext ⟨i, j, k⟩
    rw [rail12_mulVec]
    simp only [← Finset.sum_mul]
    rw [four_rowSum, one_mul]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, s1, s2, s3]

end Four

section Placement

variable {n : ℕ} (D : TriangleData n)

/-- An operator on the first two of three letters, as a structural diagram. -/
def railDiagram12 (X : Diagram (structuralAlphabet D).Gen (.tensor (.letter ()) (.letter ()))
    (.tensor (.letter ()) (.letter ()))) :
    Diagram (structuralAlphabet D).Gen (.tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
      (.tensor (.letter ()) (.tensor (.letter ()) (.letter ()))) :=
  .comp (.comp (.adjoint (.assoc (.letter ()) (.letter ()) (.letter ()))) (.tensor X (.id _)))
    (.assoc (.letter ()) (.letter ()) (.letter ()))

/-- The end-rail factor as a structural diagram. -/
def endRailDiagram : Diagram (structuralAlphabet D).Gen
    (.tensor (.letter ()) (.tensor (.letter ()) (.letter ())))
    (.tensor (.letter ()) (.tensor (.letter ()) (.letter ()))) :=
  .comp (.comp (railDiagram12 D (.adjoint (.gen StructuralGen.four)))
    (.tensor (.id _) (.comp (.gen StructuralGen.four) (.gen StructuralGen.four))))
    (railDiagram12 D (.gen StructuralGen.four))

/-- Right multiplication by the matrix of an equivalence reindexes the columns along it. -/
theorem mul_ofEquiv_apply' {α β ι : Type} [Fintype α] [DecidableEq β] [Fintype β] (e : α ≃ β)
    (B : Matrix ι β ℂ) (y : ι) (x : α) : (B * ofEquiv e) y x = B y (e x) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (e x)]
  · simp [ofEquiv_apply]
  · intro b _ hb
    simp [ofEquiv_apply, hb]
  · simp

/-- The structural reading of the rail diagram on the first two wires is `rail12` of the reading of
    the inner diagram. -/
theorem read_railDiagram12 (X) :
    (structuralAlphabet D).read' (railDiagram12 D X) =
      rail12 (V := Fin n) ((structuralAlphabet D).read' X : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ) := by
  ext ⟨i, j, k⟩ ⟨i', j', k'⟩
  simp only [railDiagram12, Alphabet.read', Matrix.mul_assoc]
  rw [ofEquiv_mul_apply, ofEquiv_adj, mul_ofEquiv_apply']
  simp [rail12, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : k = k'
  · simp only [h, ite_true]
    split_ifs with h2
    · rfl
    · exact absurd h h2
  · simp only [h]
    simp
    intro h'
    exact absurd h' h

/-- The reading of the end-rail diagram is the end-rail factor. -/
theorem read_endRailDiagram :
    (structuralAlphabet D).read' (endRailDiagram D) = endRailFactor D := by
  simp only [endRailDiagram, Alphabet.read']
  rw [read_railDiagram12, read_railDiagram12]
  unfold endRailFactor
  rw [rail23_eq, Matrix.mul_assoc]
  rfl

variable {C : Type} [Fintype C] [DecidableEq C] {Lib : OrderedTensorLibrary C ℂ}

/-- Reversing the order of both cuts of a three-by-three rectangle: a reflection and a
rotation of its contour. -/
def reversePlace {A : Matrix (Fin 3 → C) (Fin 3 → C) ℂ} (P : PlacedRectangular Lib (RingHom.id ℂ) A) :
    PlacedRectangular Lib (RingHom.id ℂ)
      (A.submatrix (fun y => y ∘ Fin.rev) (fun x => x ∘ Fin.rev)) where
  table := P.table.submatrix (fun y => y ∘ Fin.rev) (fun x => x ∘ Fin.rev)
  actual := by
    have h1 := Lib.reflect P.actual
    have h2 := Lib.rotateBlocks (a := 3) (b := 3) h1
    unfold OrderedTensorLibrary.Rectangular
    convert h2 using 1
    funext p
    simp only [ordinaryRectangularTensor, Matrix.submatrix_apply, Function.comp_def]
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  scale := P.scale
  nonzero := P.nonzero
  read := by
    ext y x
    exact congrFun (congrFun P.read _) _

end Placement

section Lift

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

/-- The rails read with the third first: `(k, (a₁, a₂)) ↦ (a₂, (a₁, k))`. -/
def hostFirst (n : ℕ) : Fin n × (Fin n × Fin n) ≃ Fin n × (Fin n × Fin n) where
  toFun p := (p.2.2, (p.2.1, p.1))
  invFun p := (p.2.2, (p.2.1, p.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Item 2 at the end rail on an ordinary sheet**: the third-rail coefficients of the end-rail
factor lie in the code of the class library. -/
theorem endRailCoefficients_of_lift (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1)
    (frt : OrdinaryFRT M) (S : PlacedUniformCodeModel (classLibrary L) (RingHom.id ℂ)) :
    EndRailCoefficients (triangleDataOfLift L hdiag) (codeAtomsOf S) := by
  set D := triangleDataOfLift L hdiag
  set W := endRailFactor D
  set T := W.submatrix (hostFirst L.order) (hostFirst L.order) with hT
  have iso : Tᴴ * T = 1 := by
    rw [hT, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, endRailFactor_isometry]
    exact Matrix.submatrix_one_equiv _
  have coiso : T * Tᴴ = 1 := by
    rw [hT, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, endRailFactor_coisometry]
    exact Matrix.submatrix_one_equiv _
  have uniform : ∀ w : Fin L.order × Fin L.order → ℂ,
      T *ᵥ (fun p => w p.2) = fun p => w p.2 := by
    intro w
    rw [hT, Matrix.submatrix_mulVec_equiv]
    have := endRailFactor_mulVec_const D (fun p => w (p.2, p.1))
    funext p
    have e := congrFun this (hostFirst L.order p)
    exact e
  have ancilla : ∃ xi : Fin L.order × Fin L.order → ℂ, xi ≠ 0 ∧
      ∀ v : Fin L.order → ℂ, T *ᵥ (fun p => v p.1 * xi p.2) = fun p => v p.1 * xi p.2 := by
    refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h (⟨0, L.order_pos⟩, ⟨0, L.order_pos⟩)), ?_⟩
    intro v
    rw [hT, Matrix.submatrix_mulVec_equiv]
    have := endRailFactor_mulVec_anchor D v
    funext p
    have e := congrFun this (hostFirst L.order p)
    simp only [mul_one]
    exact e
  -- the placement of the host-first factor and of its adjoint
  have hstar : ∀ m f, f ∈ (classLibrary L).values m → (fun y => star (f y)) ∈ (classLibrary L).values m :=
    fun _ _ hf => classLibrary_star L scale hf
  obtain ⟨P0⟩ := exists_placed_read D L.order_pos hstar (unit_mem L) (wire_mem L) (copy_mem L)
    (four_mem L) (endRailDiagram D)
  have same : (rectOf L.order ((structuralAlphabet D).read' (endRailDiagram D))).submatrix
      (fun y => y ∘ Fin.rev) (fun x => x ∘ Fin.rev) =
      T.submatrix (ordinaryHeadPairEquiv (Fin L.order)) (ordinaryHeadPairEquiv (Fin L.order)) := by
    ext y x
    exact congrFun (congrFun (read_endRailDiagram D) _) _
  let F := (reversePlace P0).congr same
  let mate := ((conjPlace hstar F).transpose).congr (by ext y x; rfl)
  have fin4 := pullLibrary_finite (M.map ι) L.row_card L.rowSize_pos
    ((ordinaryFRT_map_iff M ι).mpr frt) 4
  clear_value mate F T
  have member := PlacedRectangular.anchored_host_expectation T F mate iso coiso uniform ancilla fin4
  intro u v
  have := hostKraus_mem_code S T iso coiso member ((u.2, u.1), (v.2, v.1))
  convert this using 1
  ext k k'
  subst hT
  rfl

end Lift

end SymPlGH.Evaluation.Ordinary
