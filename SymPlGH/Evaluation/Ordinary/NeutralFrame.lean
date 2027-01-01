module

public import SymPlGH.Evaluation.Ordinary.FermionPairNeutralAlg
public import SymPlGH.Algebra.SuperStar.BlockTransport

/-!
# The neutral fibres at all labels are one algebra

`a ↦ a_b` is an isomorphism of superalgebras with involution from `N_cat` onto the fibre `F'(N)_(b,b)`;
hence `F'(N)` is a sum of copies of `N_cat`, one for each `b` in `J_0`, and each homogeneous element of a
fibre of `N` is the component of a unique homogeneous element of `N_cat`; therefore at every label the
graded-simple blocks of `N` in `F'` coincide with those of `N_cat` (Lemma 17.16).

A **neutral frame** of a graded fibre (`NeutralFrame`) is a basis of the fibre of the neutral letter at every label
`(a, a)`, homogeneous of one parity pattern, in which the product `F'(μ) J`, the unit vector and the parity have
coordinates not depending on the label: the components at the labels of one basis of `N_cat`. In a frame the fibres
at any two labels correspond (`NeutralFrame.transport`) by a linear bijection carrying the product, the unit vector
and the parity, so the finite `*`-superalgebras of the neutral fibres at any two labels are isomorphic through their
charts (`NeutralFrame.algEquiv`), and their graded blocks correspond (`NeutralFrame.exists_blocks`): with the same
dimension, the same parity trace of the corners, the same type, and block units that are transports of each other.
So a dimension, a parity trace or the type of the blocks at one label holds at every label (`NeutralFrame.k_eq`,
`NeutralFrame.blockCorner_trace_eq`, `NeutralFrame.not_minimalCentral`), and a family of block units at one label
numbers the blocks at every label by its transports (`NeutralFrame.exists_numbering`). An orthonormal frame
whose coordinate counit is a trace has a counit that is a trace at every label (`NeutralFrame.counit_trace`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.Super
open scoped Kronecker BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- Left multiplication in a regular fibre is additive over finite sums in the multiplied vector. -/
theorem leftMul_sum_right {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} {ι : Type} (s : Finset ι)
    (x : R.Idx N a a → ℂ) (b : Lab) (v : ι → R.Idx A a b → ℂ) :
    R.leftMul μ x b (∑ k ∈ s, v k) = ∑ k ∈ s, R.leftMul μ x b (v k) := by
  simp only [← leftMulMat_mulVec, mulVec_sum]

/-- Left multiplication in a regular fibre is homogeneous in the multiplied vector. -/
theorem leftMul_smul_right {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} (c : ℂ)
    (x : R.Idx N a a → ℂ) (b : Lab) (v : R.Idx A a b → ℂ) :
    R.leftMul μ x b (c • v) = c • R.leftMul μ x b v := by
  simp only [← leftMulMat_mulVec, mulVec_smul]

variable (par : ∀ W a b, R.Idx W a b → ZMod 2) {N : Word L} (μ : F.homSpan (.tensor N N) N)
  (η : F.homSpan .empty N)

/-- **A neutral frame of a graded fibre** (Lemma 17.16): at every label `(a, a)` a basis of the fibre of
`N`, homogeneous of one parity pattern, in which the product, the unit vector and the parity have coordinates not
depending on the label. -/
structure NeutralFrame (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The basis vectors at a label. -/
  c : ∀ a, ι → (R.Idx N a a → ℂ)
  /-- They form a basis at every label. -/
  bij : ∀ a, Function.Bijective fun x : ι → ℂ => ∑ i, x i • c a i
  /-- The structure constants of the product. -/
  M : ι → ι → ι → ℂ
  mul : ∀ a i j, R.leftMul μ (c a i) a (c a j) = ∑ k, M i j k • c a k
  /-- The coordinates of the unit vector. -/
  e : ι → ℂ
  unit : ∀ a, R.unitVec η a = ∑ k, e k • c a k
  /-- The parities of the basis vectors. -/
  π : ι → ZMod 2
  grade : ∀ a i, gradingOp (par N a a) *ᵥ c a i = sgn (π i) • c a i

namespace NeutralFrame

variable {R par μ η} {ι : Type} [Fintype ι] [DecidableEq ι] (Fr : R.NeutralFrame par μ η ι)

/-- The vector with given coordinates in the frame at a label. -/
def vecLin (a : Lab) : (ι → ℂ) →ₗ[ℂ] (R.Idx N a a → ℂ) where
  toFun x := ∑ i, x i • Fr.c a i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- The coordinates of the frame at a label, as a linear bijection. -/
def vecEquiv (a : Lab) : (ι → ℂ) ≃ₗ[ℂ] (R.Idx N a a → ℂ) := LinearEquiv.ofBijective (Fr.vecLin a) (Fr.bij a)

/-- The coordinate equivalence at label `a` sends coordinates `x` to the combination of the frame
    vectors `c a i`. -/
theorem vecEquiv_apply (a : Lab) (x : ι → ℂ) : Fr.vecEquiv a x = ∑ i, x i • Fr.c a i := rfl

/-- The product in the coordinates of a frame. -/
def coordMul (x y : ι → ℂ) : ι → ℂ := fun k => ∑ i, ∑ j, x i * y j * Fr.M i j k

/-- The parity in the coordinates of a frame. -/
def coordGr (x : ι → ℂ) : ι → ℂ := fun i => sgn (Fr.π i) * x i

/-- In frame coordinates, the neutral multiplication is the coordinate multiplication. -/
theorem vecEquiv_mul (a : Lab) (x y : ι → ℂ) :
    R.leftMul μ (Fr.vecEquiv a x) a (Fr.vecEquiv a y) = Fr.vecEquiv a (Fr.coordMul x y) := by
  rw [vecEquiv_apply, vecEquiv_apply, vecEquiv_apply, R.leftMul_sum_left]
  simp only [R.leftMul_smul_left, R.leftMul_sum_right, R.leftMul_smul_right, Fr.mul, Finset.smul_sum, smul_smul,
    coordMul, Finset.sum_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc]

/-- In frame coordinates, the unit is the coordinate unit `e`. -/
theorem vecEquiv_unit (a : Lab) : R.unitVec η a = Fr.vecEquiv a Fr.e := Fr.unit a

/-- The grading at label `a` acts in frame coordinates by the coordinate grading. -/
theorem vecEquiv_gr (a : Lab) (x : ι → ℂ) :
    gradingOp (par N a a) *ᵥ Fr.vecEquiv a x = Fr.vecEquiv a (Fr.coordGr x) := by
  simp only [vecEquiv_apply, coordGr, mulVec_sum, mulVec_smul, Fr.grade, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- **The transport of the fibre of `N` from one label to another** through the coordinates of the frame. -/
def transport (a a' : Lab) : (R.Idx N a a → ℂ) ≃ₗ[ℂ] (R.Idx N a' a' → ℂ) := (Fr.vecEquiv a).symm.trans (Fr.vecEquiv a')

/-- Transport between labels preserves frame coordinates. -/
theorem transport_vecEquiv (a a' : Lab) (x : ι → ℂ) : Fr.transport a a' (Fr.vecEquiv a x) = Fr.vecEquiv a' x := by
  simp [transport]

/-- Transport between labels preserves the neutral multiplication. -/
theorem transport_mul (a a' : Lab) (v w : R.Idx N a a → ℂ) :
    Fr.transport a a' (R.leftMul μ v a w) = R.leftMul μ (Fr.transport a a' v) a' (Fr.transport a a' w) := by
  obtain ⟨x, rfl⟩ := (Fr.vecEquiv a).surjective v
  obtain ⟨y, rfl⟩ := (Fr.vecEquiv a).surjective w
  rw [Fr.vecEquiv_mul, transport_vecEquiv, transport_vecEquiv, transport_vecEquiv, Fr.vecEquiv_mul]

/-- Transport between labels preserves the unit. -/
theorem transport_unit (a a' : Lab) : Fr.transport a a' (R.unitVec η a) = R.unitVec η a' := by
  rw [Fr.vecEquiv_unit, Fr.vecEquiv_unit, transport_vecEquiv]

/-- Transport between labels preserves the grading. -/
theorem transport_gr (a a' : Lab) (v : R.Idx N a a → ℂ) :
    Fr.transport a a' (gradingOp (par N a a) *ᵥ v) = gradingOp (par N a' a') *ᵥ Fr.transport a a' v := by
  obtain ⟨x, rfl⟩ := (Fr.vecEquiv a).surjective v
  rw [Fr.vecEquiv_gr, transport_vecEquiv, transport_vecEquiv, Fr.vecEquiv_gr]

end NeutralFrame

section Chart

variable {μ η}
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hstar : ∀ (a : Lab) (x : R.Idx N a a → ℂ), ∃ x', (R.leftMulMat μ x a)ᴴ = R.leftMulMat μ x' a)
  (hgr : ∀ (a : Lab) (x : R.Idx N a a → ℂ),
    gradingOp (par N a a) * R.leftMulMat μ x a * gradingOp (par N a a) =
      R.leftMulMat μ (gradingOp (par N a a) *ᵥ x) a)

include hηR in
/-- The neutral chart at each label is bijective. -/
theorem neutralChart_bijective (a : Lab) :
    Function.Bijective (R.neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a)) := by
  refine ⟨fun x y h => ?_, fun v => ?_⟩
  · have h' := congrArg (fun w => R.leftMulMat μ w a) h
    simp only [R.leftMulMat_neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a) hηR] at h'
    exact homMat_injective _ h'
  · refine ⟨homVec (R.neutralBasis μ η hμ hηL a (par N a a) (hstar a) (hgr a)) (R.leftMulMat μ v a), ?_⟩
    show homMat _ (homVec _ (R.leftMulMat μ v a)) *ᵥ R.unitVec η a = v
    rw [homMat_homVec _ (show R.leftMulMat μ v a ∈ R.neutralSubalg μ η hμ hηL a from ⟨v, rfl⟩),
      R.leftMulMat_mulVec_unit μ η hηR]

/-- The chart of the neutral fibre at a label as a linear bijection. -/
def neutralChartEquiv (a : Lab) :
    (Fin (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).N → ℂ) ≃ₗ[ℂ] (R.Idx N a a → ℂ) :=
  LinearEquiv.ofBijective (R.neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a))
    (R.neutralChart_bijective par hμ hηL hηR hstar hgr a)

variable (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

include hparMap hparJ in
/-- **The chart carries the parity of the algebra to the grading of the fibre.** -/
theorem neutralChart_γ (a : Lab) (x : Fin (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).N → ℂ) :
    R.neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a) ((R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).γ *ᵥ x) =
      gradingOp (par N a a) *ᵥ R.neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a) x := by
  have h := FinSuperStarAlgebra.homMat_ofHomBasis_γ (R.neutralBasis μ η hμ hηL a (par N a a) (hstar a) (hgr a)) x
  show homMat _ _ *ᵥ R.unitVec η a = gradingOp (par N a a) *ᵥ (homMat _ x *ᵥ R.unitVec η a)
  rw [h]
  conv_rhs => rw [← R.gradingOp_unitVec par hparMap hparJ η a]
  rw [mulVec_mulVec, mulVec_mulVec]

namespace NeutralFrame

variable {R par} {ι : Type} [Fintype ι] [DecidableEq ι] (Fr : R.NeutralFrame par μ η ι)

/-- **The isomorphism of the neutral algebras at two labels** through their charts and the transport. -/
def algEquiv (a a' : Lab) :
    (Fin (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).N → ℂ) ≃ₗ[ℂ]
      (Fin (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a').N → ℂ) :=
  (R.neutralChartEquiv par hμ hηL hηR hstar hgr a).trans
    ((Fr.transport a a').trans (R.neutralChartEquiv par hμ hηL hηR hstar hgr a').symm)

/-- The neutral charts at two labels are related by the algebra equivalence. -/
theorem neutralChart_algEquiv (a a' : Lab) (x : Fin (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).N → ℂ) :
    R.neutralChart μ η hμ hηL a' (par N a' a') (hstar a') (hgr a') (Fr.algEquiv hμ hηL hηR hstar hgr a a' x) =
      Fr.transport a a' (R.neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a) x) := by
  show R.neutralChartEquiv par hμ hηL hηR hstar hgr a' ((R.neutralChartEquiv par hμ hηL hηR hstar hgr a').symm
    (Fr.transport a a' (R.neutralChartEquiv par hμ hηL hηR hstar hgr a x))) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The algebra equivalence between labels is multiplicative. -/
theorem algEquiv_mul (a a' : Lab) (x y : Fin (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).N → ℂ) :
    Fr.algEquiv hμ hηL hηR hstar hgr a a' ((R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).mul x y) =
      (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a').mul (Fr.algEquiv hμ hηL hηR hstar hgr a a' x)
        (Fr.algEquiv hμ hηL hηR hstar hgr a a' y) := by
  apply (R.neutralChart_bijective par hμ hηL hηR hstar hgr a').1
  rw [neutralChart_algEquiv, ← R.neutralChart_mul μ η hμ hηL a' (par N a' a') (hstar a') (hgr a') hηR,
    neutralChart_algEquiv, neutralChart_algEquiv, ← R.neutralChart_mul μ η hμ hηL a (par N a a) (hstar a) (hgr a) hηR,
    Fr.transport_mul]

/-- The algebra equivalence between labels preserves the unit. -/
theorem algEquiv_u (a a' : Lab) :
    Fr.algEquiv hμ hηL hηR hstar hgr a a' (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).u =
      (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a').u := by
  apply (R.neutralChart_bijective par hμ hηL hηR hstar hgr a').1
  rw [neutralChart_algEquiv, R.neutralChart_unit, R.neutralChart_unit, Fr.transport_unit]

include hparMap hparJ in
/-- The algebra equivalence between labels preserves the grading. -/
theorem algEquiv_γ (a a' : Lab) (x : Fin (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).N → ℂ) :
    Fr.algEquiv hμ hηL hηR hstar hgr a a' ((R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).γ *ᵥ x) =
      (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a').γ *ᵥ Fr.algEquiv hμ hηL hηR hstar hgr a a' x := by
  apply (R.neutralChart_bijective par hμ hηL hηR hstar hgr a').1
  rw [neutralChart_algEquiv, R.neutralChart_γ par hμ hηL hstar hgr hparMap hparJ,
    R.neutralChart_γ par hμ hηL hstar hgr hparMap hparJ, neutralChart_algEquiv, Fr.transport_gr]

local notation "GB" => R.gradedBlocks par μ η hμ hηL hstar hgr

include hηR hparMap hparJ in
/-- **The graded blocks of the neutral fibres at two labels correspond** Lemma 17.16: by a bijection of the
blocks keeping the dimension, the parity trace of the corner and the type, the block units being transports of each
other. -/
theorem exists_blocks (a a' : Lab) :
    ∃ σ : Fin (GB a).r ≃ Fin (GB a').r, ∀ l,
      R.neutralChart μ η hμ hηL a' (par N a' a') (hstar a') (hgr a') ((GB a').z (σ l)) =
          Fr.transport a a' (R.neutralChart μ η hμ hηL a (par N a a) (hstar a) (hgr a) ((GB a).z l)) ∧
        (GB a').k (σ l) = (GB a).k l ∧
        ((GB a').blockCorner (σ l)).γ.trace = ((GB a).blockCorner l).γ.trace ∧
        ((R.gradedNeutralAlg par μ η hμ hηL hstar hgr a').MinimalCentral ((GB a').z (σ l)) ↔
          (R.gradedNeutralAlg par μ η hμ hηL hstar hgr a).MinimalCentral ((GB a).z l)) := by
  have hm := Fr.algEquiv_mul hμ hηL hηR hstar hgr a a'
  have hγ := Fr.algEquiv_γ hμ hηL hηR hstar hgr hparMap hparJ a a'
  obtain ⟨σ, hσ⟩ := (GB a).exists_blockEquiv (Fr.algEquiv hμ hηL hηR hstar hgr a a') hm hγ (GB a')
    (Fr.algEquiv_u hμ hηL hηR hstar hgr a a')
  refine ⟨σ, fun l => ⟨?_, (GB a).k_blockEquiv _ hm (GB a') hσ l,
    (GB a).blockCorner_trace_blockEquiv _ hm hγ (GB a') hσ l, (GB a).minimalCentral_blockEquiv _ hm (GB a') hσ l⟩⟩
  rw [hσ, neutralChart_algEquiv]

end NeutralFrame

end Chart

namespace NeutralFrame

variable {R par μ η} {ι : Type} [Fintype ι] [DecidableEq ι] (Fr : R.NeutralFrame par μ η ι)

end NeutralFrame

end RegularFibre

end SymPlGH.Evaluation.Ordinary
