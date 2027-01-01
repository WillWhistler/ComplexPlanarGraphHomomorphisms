module

public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg
public import SymPlGH.Algebra.SuperStar.GradedStarMatrixUnits
public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreVectorMatrixUnits
public import SymPlGH.Evaluation.Ordinary.FermionPairOdd

/-!
# The matrix units of the neutral fibre as multiplications of the strand

See Section 17 and Lemmas 17.16 and 17.27.

Let `μ`, `η` be an associative unital Frobenius product of a letter `N`, `μ† μ = (1 ⊗ μ) α (μ† ⊗ 1)`, as matrices.
Its adjoint is the product on the second leg of the cup `κ = μ† η`, and on the first leg
(`adjoint_eq_cupL`, `adjoint_eq_cupR`), so the adjoint of a left (right) multiplication by a vector is the left
(right) multiplication by its star through the cup (`RegularFibre.vecL_conjTranspose`, `vecR_conjTranspose`). When the
counit `x ↦ ⟨1_a, x⟩` of the fibre at `(a, a)` is a trace, the two stars agree on the fibre at `(a, a)`
(`starR_eq_starL`): both are determined by `⟨x, w⟩ = ⟨1, x* w⟩ = ⟨1, w x†⟩`. So the homogeneous matrix units of the
neutral fibre (`exists_neutralUnitVecs`) are matrix-unit vectors for the product, the cup and the unit (`VecUnits`)
of the degrees `π_p + π_q` (`exists_neutralVecUnits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.Super
open scoped Kronecker BigOperators ComplexOrder

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)

/-- The cup of a product with a unit: `κ = μ† η`. -/
def cupOf : F.homSpan .empty (.tensor N N) := ⟨μ.1ᴴ * η.1, F.comp_mem η.2 (F.adjoint_mem μ.2)⟩

/-- The family of the product. -/
abbrev mulFam : R.Fam (.tensor N N) N := fun a c => R.map μ a c

/-- Left vector multiplication through the multiplication family is left multiplication. -/
theorem vecL_mulFam {a : Lab} (x : R.Idx N a a → ℂ) (b : Lab) : R.vecL (R.mulFam μ) x b = R.leftMulMat μ x b := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [vecL_mulVec, leftMulMat_mulVec]
  rfl

/-- Right vector multiplication through the multiplication family is right multiplication. -/
theorem vecR_mulFam {b : Lab} (x : R.Idx N b b → ℂ) (a : Lab) : R.vecR (R.mulFam μ) x a = R.rightMulMat μ x a := by
  refine ext_iff_mulVec.mpr fun v => ?_
  rw [vecR_mulVec, rightMulMat_mulVec]
  rfl

variable {μ η}
variable (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hfrob : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))

include hηL hfrob in
/-- **The adjoint of the product is the product on the second leg of the cup.** -/
theorem adjoint_eq_cupL : μ.1ᴴ = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) *
      (((cupOf μ η).1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))ᴴ)) := by
  have hu : ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit) * (ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))ᴴ =
      (1 : Mat F.dim N N) := OrderedCoordinateMatrix.mul_ofEquiv_adj _
  calc μ.1ᴴ = μ.1ᴴ * (μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) *
        (ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))ᴴ) := by rw [hηL, hu, Matrix.mul_one]
    _ = (μ.1ᴴ * μ.1) * ((η.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hfrob]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N)), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rfl

include hηR hfrob in
/-- **The adjoint of the product is the product on the first leg of the cup.** -/
theorem adjoint_eq_cupR : μ.1ᴴ = (μ.1 ⊗ₖ (1 : Mat F.dim N N)) *
    ((ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))ᴴ *
      (((1 : Mat F.dim N N) ⊗ₖ (cupOf μ η).1) * (ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))ᴴ)) := by
  have hu : ofEquiv (Equiv.prodUnique (Index F.dim N) Unit) * (ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))ᴴ =
      (1 : Mat F.dim N N) := OrderedCoordinateMatrix.mul_ofEquiv_adj _
  have hfrob' : μ.1ᴴ * μ.1 = (μ.1 ⊗ₖ (1 : Mat F.dim N N)) *
      ((ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))ᴴ *
        ((1 : Mat F.dim N N) ⊗ₖ μ.1ᴴ)) := by
    have h := congrArg conjTranspose hfrob
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
      conjTranspose_one] at h
    rw [h]
    simp only [Matrix.mul_assoc]
  calc μ.1ᴴ = μ.1ᴴ * (μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) *
        (ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))ᴴ) := by rw [hηR, hu, Matrix.mul_one]
    _ = (μ.1ᴴ * μ.1) * (((1 : Mat F.dim N N) ⊗ₖ η.1) * (ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hfrob']
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc ((1 : Mat F.dim N N) ⊗ₖ μ.1ᴴ), ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        rfl

/-- The fibres of the cup at the labels. -/
abbrev cupVec (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) : ∀ a : Lab, R.Idx (.tensor N N) a a → ℂ :=
  R.pointVec (cupOf μ η)

include hηL hfrob in
/-- **The adjoint of a left multiplication is the multiplication by the star through the cup.** -/
theorem leftMulMat_conjTranspose_cup {a : Lab} (x : R.Idx N a a → ℂ) (b : Lab) :
    (R.leftMulMat μ x b)ᴴ = R.leftMulMat μ (R.starL (R.cupVec μ η) x) b := by
  rw [← R.vecL_mulFam, ← R.vecL_mulFam]
  refine vecL_conjTranspose (R.natR_map μ) (R.natPt_map (cupOf μ η)) (fun a c => ?_) x b
  rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp, ← R.map_comp]
  exact R.map_congr_val (by rw [adjoint_eq_cupL hηL hfrob]; simp only [Matrix.mul_assoc]; rfl) _ _ a c

include hηL in
/-- **The unit vector multiplied on the right by a vector is the vector.** -/
theorem rightMul_unitVec_left {a : Lab} (x : R.Idx N a a → ℂ) :
    R.rightMul μ x a (R.unitVec η a) = x := by
  change R.map μ a a *ᵥ (R.J N N a a *ᵥ relTensorVec a (R.pointVec η a) x) = x
  rw [R.natPt_map (X := N) η a a x, mulVec_mulVec, ← R.map_comp]
  refine Eq.trans ?_ (R.J_unitL N a a x)
  congr 1
  exact R.map_congr_val hηL _ _ a a

/-- The adjoint identity `⟨M u, v⟩ = ⟨u, Mᴴ v⟩`. -/
theorem dot_mulVec_adj {m n : Type} [Fintype m] [Fintype n] (M : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    star (M *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Mᴴ *ᵥ v) := by
  rw [star_mulVec, dotProduct_mulVec]

include hμ hηL hηR hfrob in
/-- **The laws of the product of the strand acting on itself on both sides** (Lemma 17.27): associative over itself
on both sides and with itself, unital, and both adjoints the actions on the legs of the cup. -/
def actLaws_strand :
    ActLaws (R.mulFam μ) (R.cupVec μ η) (R.unitVec η) (R.mulFam μ) (R.mulFam μ) (fun _ _ => 1) where
  mL₁ := fun a c => R.map ⟨μ.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem μ.2 (F.one_mem N)⟩ a c
  mR₁ := fun a c => R.map ⟨(1 : Mat F.dim N N) ⊗ₖ μ.1, F.tensor_mem (F.one_mem N) μ.2⟩ a c
  actL₁ := fun a c => R.map ⟨(1 : Mat F.dim N N) ⊗ₖ μ.1, F.tensor_mem (F.one_mem N) μ.2⟩ a c
  actR₁ := fun a c => R.map ⟨μ.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem μ.2 (F.one_mem N)⟩ a c
  actRL₁ := fun a c => R.map ⟨(1 : Mat F.dim N N) ⊗ₖ μ.1, F.tensor_mem (F.one_mem N) μ.2⟩ a c
  actLR₁ := fun a c => R.map ⟨μ.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem μ.2 (F.one_mem N)⟩ a c
  eL₁ := fun a c => R.map ⟨η.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem η.2 (F.one_mem N)⟩ a c
  eR₁ := fun a c => R.map ⟨(1 : Mat F.dim N N) ⊗ₖ η.1, F.tensor_mem (F.one_mem N) η.2⟩ a c
  κL₁ := fun a c => R.map ⟨(cupOf μ η).1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem (cupOf μ η).2 (F.one_mem N)⟩ a c
  κR₁ := fun a c => R.map ⟨(1 : Mat F.dim N N) ⊗ₖ (cupOf μ η).1, F.tensor_mem (F.one_mem N) (cupOf μ η).2⟩ a c
  hmL := R.natL_map μ
  hmR := R.natR_map μ
  hactL := R.natR_map μ
  hactR := R.natL_map μ
  hactRL := R.natR_map μ
  hactLR := R.natL_map μ
  heL := R.natPt_map η
  heR := R.natPtR_map η
  hκL := R.natPt_map (cupOf μ η)
  hκR := R.natPtR_map (cupOf μ η)
  assocL a c := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [hμ]; simp only [Matrix.mul_assoc]; rfl) _ _ a c
  assocR a c := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [hμ]; simp only [Matrix.mul_assoc]; rfl) _ _ a c
  assocLR a c := by
    rw [← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val hμ.symm _ _ a c
  unitL b c := by
    rw [Matrix.one_mul, ← R.map_comp]
    exact R.map_congr_val hηL _ _ b c
  unitR a b := by
    rw [Matrix.one_mul, ← R.map_comp]
    exact R.map_congr_val hηR _ _ a b
  dagL a c := by
    rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [adjoint_eq_cupL hηL hfrob]; simp only [Matrix.mul_assoc]; rfl) _ _ a c
  dagR a c := by
    rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact R.map_congr_val (by rw [adjoint_eq_cupR hηR hfrob]; simp only [Matrix.mul_assoc]; rfl) _ _ a c

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (hstar : ∀ (a : Lab) (x : R.Idx N a a → ℂ), ∃ x', (R.leftMulMat μ x a)ᴴ = R.leftMulMat μ x' a)
  (hgr : ∀ (a : Lab) (x : R.Idx N a a → ℂ),
    gradingOp (par N a a) * R.leftMulMat μ x a * gradingOp (par N a a) =
      R.leftMulMat μ (gradingOp (par N a a) *ᵥ x) a)

end RegularFibre

end SymPlGH.Evaluation.Ordinary
