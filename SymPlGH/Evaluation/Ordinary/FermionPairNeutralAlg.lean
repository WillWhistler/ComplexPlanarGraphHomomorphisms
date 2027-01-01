module

public import SymPlGH.Evaluation.Ordinary.FibreStarAction
public import SymPlGH.Algebra.SuperStar.HomBasisAlgebra

/-!
# The neutral fibre at a pair as a finite `*`-superalgebra

See Section 17.

On a regular fibre an associative unital product `μ` on `N` multiplies the fibre at `(a, a)` faithfully on itself
(`leftMulMat_mulVec_unit`), so the multiplications form a unital subalgebra of the matrices on that fibre. When it is
closed under the adjoint and graded by a parity of the coordinates (`gradingOp par L_x gradingOp par = L_(Γ x)`), it
is a graded `*`-subalgebra (`neutralSub`), hence a finite `*`-superalgebra in a homogeneous trace-orthonormal basis
(`neutralAlg`), with the chart `x ↦ X e` sending a coordinate vector to its matrix applied to the unit
(`neutralChart`): the chart carries the product to `F'(μ) J` (`neutralChart_mul`) and the unit to the unit
(`neutralChart_unit`), and the multiplication by the image of `x` is the matrix of `x` (`leftMulMat_neutralChart`).

On a fibre graded so that every generated map is even and the tensor structure multiplies the signs, the unit vector
is even (`gradingOp_unitVec`), so odd elements go to odd vectors, and the neutral fibre with no block of matrix type
gives a chart of type Q (`queerChart`). On the fibre over the pairs the multiplications are graded by the exponent
(`pairLeftMulMat_parity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix

variable {A : FinSuperStarAlgebra}

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.Super
open scoped Kronecker

/-- The relative tensor of vectors is additive in its left factor. -/
theorem relTensorVec_add_left {Lab : Type} [DecidableEq Lab] {I₁ I₂ : Lab → Type} (b : Lab)
    (x x' : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (x + x') y = relTensorVec b x y + relTensorVec b x' y := by
  funext p
  simp only [relTensorVec, Pi.add_apply]
  split_ifs with h
  · subst h; ring
  · simp

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- The matrix of left multiplication is additive in the multiplier. -/
theorem leftMulMat_add {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} (u u' : R.Idx N a a → ℂ) (b : Lab) :
    R.leftMulMat μ (u + u') b = R.leftMulMat μ u b + R.leftMulMat μ u' b := by
  ext i j
  simp only [leftMulMat, leftMul, relTensorVec_add_left, mulVec_add, of_apply, Matrix.add_apply, Pi.add_apply]

/-- The matrix of left multiplication is homogeneous in the multiplier. -/
theorem leftMulMat_smul {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} (c : ℂ) (u : R.Idx N a a → ℂ)
    (b : Lab) : R.leftMulMat μ (c • u) b = c • R.leftMulMat μ u b := by
  ext i j
  simp only [leftMulMat, leftMul, RegularFermionFibre.relTensorVec_smul_left, mulVec_smul, of_apply,
    Matrix.smul_apply, Pi.smul_apply]

/-- The matrix of left multiplication by zero is zero. -/
theorem leftMulMat_zero {N A : Word L} (μ : F.homSpan (.tensor N A) A) (a b : Lab) :
    R.leftMulMat μ (0 : R.Idx N a a → ℂ) b = 0 := by
  simpa using R.leftMulMat_smul μ (0 : ℂ) (0 : R.Idx N a a → ℂ) b

/-- The unit vector of a unital product at a label. -/
def unitVec {N : Word L} (η : F.homSpan .empty N) (a : Lab) : R.Idx N a a → ℂ :=
  R.map η a a *ᵥ Pi.single (R.unitPt a) 1

/-- **The unit vector multiplies as the identity on the right** for `μ (1 ⊗ η) = ρ`. -/
theorem leftMul_unitVec_right {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hη : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    {a : Lab} (x : R.Idx N a a → ℂ) : R.leftMul μ x a (R.unitVec η a) = x := by
  simp only [leftMul, unitVec]
  have h1 := R.j_natural ⟨1, F.one_mem N⟩ η a a a x (Pi.single (R.unitPt a) 1)
  rw [R.map_one, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← R.map_comp]
  have e : (⟨μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1), F.comp_mem (F.tensor_mem (F.one_mem N) η.2) μ.2⟩ :
      F.homSpan (.tensor N .empty) N) = ⟨ofEquiv (Equiv.prodUnique (Index F.dim N) Unit), F.read_mem (.unitR N)⟩ :=
    Subtype.ext hη
  rw [e]
  exact R.J_unitR N a a x

/-- The multiplication by the unit vector is the identity. -/
theorem leftMulMat_unitVec {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hη : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit)) (a b : Lab) :
    R.leftMulMat μ (R.unitVec η a) b = 1 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [R.leftMulMat_mulVec, one_mulVec]
  exact R.leftMul_unit μ η hη a b _

/-- **The multiplications are faithful**: the multiplication by `x` applied to the unit vector is `x`. -/
theorem leftMulMat_mulVec_unit {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
    (hη : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
    {a : Lab} (x : R.Idx N a a → ℂ) : R.leftMulMat μ x a *ᵥ R.unitVec η a = x := by
  rw [R.leftMulMat_mulVec, R.leftMul_unitVec_right μ η hη]

section Algebra

variable {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (a : Lab) (par : R.Idx N a a → ZMod 2)
  (hstar : ∀ x : R.Idx N a a → ℂ, ∃ x', (R.leftMulMat μ x a)ᴴ = R.leftMulMat μ x' a)
  (hgr : ∀ x : R.Idx N a a → ℂ,
    gradingOp par * R.leftMulMat μ x a * gradingOp par = R.leftMulMat μ (gradingOp par *ᵥ x) a)

/-- The unital subalgebra of the multiplications by the fibre of `N` at `(a, a)`. -/
def neutralSubalg : Subalgebra ℂ (Matrix (R.Idx N a a) (R.Idx N a a) ℂ) where
  carrier := Set.range fun x => R.leftMulMat μ x a
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨R.leftMul μ x a y, (R.leftMulMat_mul μ hμ x y a).symm⟩
  one_mem' := ⟨R.unitVec η a, R.leftMulMat_unitVec μ η hηL a a⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, R.leftMulMat_add μ x y a⟩
  zero_mem' := ⟨0, R.leftMulMat_zero μ a a⟩
  algebraMap_mem' c := ⟨c • R.unitVec η a, by
    show R.leftMulMat μ (c • R.unitVec η a) a = _
    rw [R.leftMulMat_smul, R.leftMulMat_unitVec μ η hηL, Algebra.algebraMap_eq_smul_one]⟩

include hstar hgr in
/-- **The multiplications by the fibre of `N` form a graded `*`-subalgebra.** -/
def neutralSub : GradedStarSub par where
  carrier := R.neutralSubalg μ η hμ hηL a
  star_mem := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨x', hx'⟩ := hstar x
    exact ⟨x', hx'.symm⟩
  graded_mem := by
    rintro _ ⟨x, rfl⟩
    exact ⟨gradingOp par *ᵥ x, (hgr x).symm⟩

/-- A homogeneous trace-orthonormal basis of the multiplications. -/
def neutralBasis : HomBasis (R.neutralSub μ η hμ hηL a par hstar hgr) :=
  Classical.choice (exists_homBasis _)

/-- **The neutral fibre at `(a, a)` as a finite `*`-superalgebra.** -/
abbrev neutralAlg : FinSuperStarAlgebra := FinSuperStarAlgebra.ofHomBasis (R.neutralBasis μ η hμ hηL a par hstar hgr)

/-- **The chart of the neutral fibre**: a coordinate vector goes to its matrix applied to the unit vector. -/
def neutralChart : (Fin (R.neutralAlg μ η hμ hηL a par hstar hgr).N → ℂ) →ₗ[ℂ] (R.Idx N a a → ℂ) where
  toFun x := homMat (R.neutralBasis μ η hμ hηL a par hstar hgr) x *ᵥ R.unitVec η a
  map_add' x y := by rw [homMat_add, add_mulVec]
  map_smul' c x := by rw [homMat_smul, smul_mulVec, RingHom.id_apply]

variable (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))

include hηR in
/-- **The multiplication by the image of a coordinate vector is its matrix.** -/
theorem leftMulMat_neutralChart (x : Fin (R.neutralAlg μ η hμ hηL a par hstar hgr).N → ℂ) :
    R.leftMulMat μ (R.neutralChart μ η hμ hηL a par hstar hgr x) a =
      homMat (R.neutralBasis μ η hμ hηL a par hstar hgr) x := by
  obtain ⟨z, hz⟩ := homMat_mem (R.neutralBasis μ η hμ hηL a par hstar hgr) x
  show R.leftMulMat μ (homMat (R.neutralBasis μ η hμ hηL a par hstar hgr) x *ᵥ R.unitVec η a) a = _
  rw [← hz, R.leftMulMat_mulVec_unit μ η hηR]

include hηR in
/-- **The chart carries the product to `F'(μ) J`.** -/
theorem neutralChart_mul (x y : Fin (R.neutralAlg μ η hμ hηL a par hstar hgr).N → ℂ) :
    R.leftMul μ (R.neutralChart μ η hμ hηL a par hstar hgr x) a (R.neutralChart μ η hμ hηL a par hstar hgr y) =
      R.neutralChart μ η hμ hηL a par hstar hgr ((R.neutralAlg μ η hμ hηL a par hstar hgr).mul x y) := by
  rw [← R.leftMulMat_mulVec, R.leftMulMat_neutralChart μ η hμ hηL a par hstar hgr hηR]
  show _ = homMat _ ((R.neutralAlg μ η hμ hηL a par hstar hgr).mul x y) *ᵥ R.unitVec η a
  rw [FinSuperStarAlgebra.homMat_ofHomBasis_mul, ← mulVec_mulVec]
  rfl

/-- **The chart carries the unit to the unit vector.** -/
theorem neutralChart_unit :
    R.neutralChart μ η hμ hηL a par hstar hgr (R.neutralAlg μ η hμ hηL a par hstar hgr).u = R.unitVec η a := by
  show homMat _ (R.neutralAlg μ η hμ hηL a par hstar hgr).u *ᵥ R.unitVec η a = _
  rw [FinSuperStarAlgebra.homMat_ofHomBasis_u, one_mulVec]

/-- A coordinate vector homogeneous of sign `c` goes to a vector of that sign, when the unit vector is even. -/
theorem neutralChart_parity (hue : gradingOp par *ᵥ R.unitVec η a = R.unitVec η a)
    (x : Fin (R.neutralAlg μ η hμ hηL a par hstar hgr).N → ℂ) (c : ℂ)
    (hx : (R.neutralAlg μ η hμ hηL a par hstar hgr).γ *ᵥ x = c • x) :
    gradingOp par *ᵥ R.neutralChart μ η hμ hηL a par hstar hgr x = c • R.neutralChart μ η hμ hηL a par hstar hgr x := by
  have h := FinSuperStarAlgebra.homMat_ofHomBasis_γ (R.neutralBasis μ η hμ hηL a par hstar hgr) x
  rw [hx, homMat_smul] at h
  show gradingOp par *ᵥ (homMat _ x *ᵥ R.unitVec η a) = c • (homMat _ x *ᵥ R.unitVec η a)
  conv_lhs => rw [← hue]
  rw [mulVec_mulVec, mulVec_mulVec, ← h, smul_mulVec]

end Algebra

section Graded

open SymPlGH.Algebra.Super (gradingOp sgn)

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

include hparMap hparJ in
/-- **The unit vector of a graded fibre is even.** -/
theorem gradingOp_unitVec {N : Word L} (η : F.homSpan .empty N) (a : Lab) :
    gradingOp (par N a a) *ᵥ R.unitVec η a = R.unitVec η a := by
  set e : R.Idx .empty a a → ℂ := Pi.single (R.unitPt a) 1 with he
  set σ := sgn (par .empty a a (R.unitPt a)) with hσ
  have hΓ : gradingOp (par .empty a a) *ᵥ e = σ • e := gradingOp_mulVec_single _ _
  have hσ2 : σ = σ * σ := by
    have h1 := hparJ .empty .empty a a a e e σ σ hΓ hΓ
    have h2 := R.J_unitL .empty a a e
    have hm := hparMap (⟨ofEquiv (Equiv.uniqueProd (Index F.dim .empty) Unit), F.read_mem (.unitL .empty)⟩ :
      F.homSpan (.tensor .empty .empty) .empty) a a
    have h3 := congrArg (fun M => M *ᵥ (R.J .empty .empty a a *ᵥ relTensorVec a e e)) hm
    simp only [← mulVec_mulVec] at h3
    rw [h1, mulVec_smul, h2, hΓ] at h3
    have h4 := congrFun h3 (R.unitPt a)
    simp only [Pi.smul_apply, smul_eq_mul, he, Pi.single_eq_same, mul_one] at h4
    exact h4.symm
  have hσ1 : σ = 1 := hσ2.trans (SymPlGH.Algebra.Super.sgn_mul_self _)
  show gradingOp (par N a a) *ᵥ (R.map η a a *ᵥ e) = R.map η a a *ᵥ e
  rw [mulVec_mulVec, ← hparMap, ← mulVec_mulVec, hΓ, hσ1, one_smul]

section Chart

variable {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hstar : ∀ (a : Lab) (x : R.Idx N a a → ℂ), ∃ x', (R.leftMulMat μ x a)ᴴ = R.leftMulMat μ x' a)
  (hgr : ∀ (a : Lab) (x : R.Idx N a a → ℂ),
    gradingOp (par N a a) * R.leftMulMat μ x a * gradingOp (par N a a) =
      R.leftMulMat μ (gradingOp (par N a a) *ᵥ x) a)

/-- **The neutral fibre at a label of a graded fibre as a finite `*`-superalgebra** (Lemma 17.16). -/
abbrev gradedNeutralAlg (a : Lab) : FinSuperStarAlgebra :=
  R.neutralAlg μ η hμ hηL a (par N a a) (hstar a) (hgr a)

/-- The graded blocks of the neutral fibre at a label. -/
def gradedBlocks (a : Lab) : (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).EvenBlocks :=
  Classical.choice (FinSuperStarAlgebra.nonempty_evenBlocks _)

include hηR hparMap hparJ in
/-- **The chart of type Q of the neutral fibre** (Lemmas 17.16 and 17.19) when no graded block of the neutral
fibre at any label is of matrix type. -/
def queerChart (hq : ∀ a l, ¬ (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).MinimalCentral
      ((R.gradedBlocks par μ η hμ hηL hstar hgr a).z l)) :
    QueerNeutralChart R par N μ η where
  alg a := R.gradedNeutralAlg par μ η hμ hηL hstar hgr a
  blocks a := R.gradedBlocks par μ η hμ hηL hstar hgr a
  queer := hq
  chart a := R.neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a)
  mul a x y := R.neutralChart_mul μ η hμ hηL a (par N a a) (hstar a) (hgr a) hηR x y
  unit a := R.neutralChart_unit μ η hμ hηL a (par N a a) (hstar a) (hgr a)
  odd a x hx := by
    have h := R.neutralChart_parity μ η hμ hηL a (par N a a) (hstar a) (hgr a)
      (R.gradingOp_unitVec par hparMap hparJ η a) x (-1) (by rw [hx, neg_one_smul])
    rw [h, neg_one_smul]

end Chart

end Graded

end RegularFibre

namespace RegularFermionFibre

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- The parity of the exponent of a coordinate. -/
def pairPar (W : Word L) (a b : J₀) : R.fermionIdx W a b → ZMod 2 := fun p => if p.1 then 1 else 0

/-- The grading operator of the pair parities is the fermion parity. -/
theorem gradingOp_pairPar (W : Word L) (a b : J₀) : gradingOp (R.pairPar W a b) = R.fermionParity W a b := by
  ext ⟨s, i⟩ ⟨t, j⟩
  simp only [gradingOp, diagonal_apply, fermionParity, blockDiagonal'_apply, pairPar, Sigma.mk.inj_iff]
  by_cases hst : s = t
  · subst hst
    cases s <;> simp [sgn, Matrix.one_apply, Matrix.smul_apply]
  · simp [hst]

end RegularFermionFibre

end SymPlGH.Evaluation.Ordinary
