module

public import SymPlGH.Evaluation.Ordinary.NeutralFrame

/-!
# Neutral frames of the range of a projection of the diagonal fibres

Lemma 17.16 (`a ↦ a_b` is an isomorphism of superalgebras with involution from `N_cat` onto the fibre
`F'(N)_(b,b)`), Theorem 17.23 (a stabilizer of a label may be nontrivial), Lemma 17.19 (grade laws without a
free action).

The neutral algebra `N = V_0` is the range of the vacuum projector of the strand. When the grades do not act freely on
the labels, the diagonal fibre of the strand at `(a, a)` also contains the coordinates of the grades fixing `a`, so
the neutral fibre is the range of the vacuum projection `Pr a` of the diagonal fibre, not the whole diagonal fibre.
A **range neutral frame** (`RangeNeutralFrame`) is a basis of that range at every label, homogeneous of one parity
pattern, in which the product, the unit vector and the parity have coordinates not depending on the label. The
coordinates are a linear bijection onto the range (`RangeNeutralFrame.vecEquiv`), and the ranges at any two labels
correspond by a linear bijection carrying the product, the unit vector and the parity
(`RangeNeutralFrame.transport`). When `Pr a = 1` at every label this is a neutral frame (`RangeNeutralFrame.toFrame`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.SuperStar SymPlGH.Algebra.Super
open scoped BigOperators

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
variable (par : ∀ W a b, R.Idx W a b → ZMod 2) {N : Word L} (μ : F.homSpan (.tensor N N) N)
  (η : F.homSpan .empty N)

/-- The range of a matrix on the diagonal fibre of `N` at a label: the vectors it fixes. -/
def fixRange {a : Lab} (Pr : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) : Submodule ℂ (R.Idx N a a → ℂ) where
  carrier := {v | Pr *ᵥ v = v}
  add_mem' {v w} hv hw := by
    change Pr *ᵥ (v + w) = v + w
    rw [mulVec_add, hv, hw]
  zero_mem' := mulVec_zero Pr
  smul_mem' c v hv := by
    change Pr *ᵥ (c • v) = c • v
    rw [mulVec_smul, hv]

/-- **A neutral frame of the range of a projection of the diagonal fibres** (Lemmas 17.16 and 17.27): at
every label `(a, a)` a basis of the range of `Pr a`, homogeneous of one parity pattern, in which the product, the unit
vector and the parity have coordinates not depending on the label. -/
structure RangeNeutralFrame (Pr : ∀ a, Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (ι : Type) [Fintype ι]
    [DecidableEq ι] where
  /-- The basis vectors at a label. -/
  c : ∀ a, ι → (R.Idx N a a → ℂ)
  /-- They lie in the range. -/
  mem : ∀ a i, Pr a *ᵥ c a i = c a i
  /-- They are linearly independent. -/
  inj : ∀ a, Function.Injective fun x : ι → ℂ => ∑ i, x i • c a i
  /-- They span the range. -/
  span : ∀ a (v : R.Idx N a a → ℂ), Pr a *ᵥ v = v → ∃ x : ι → ℂ, ∑ i, x i • c a i = v
  /-- The structure constants of the product. -/
  M : ι → ι → ι → ℂ
  mul : ∀ a i j, R.leftMul μ (c a i) a (c a j) = ∑ k, M i j k • c a k
  /-- The coordinates of the unit vector. -/
  e : ι → ℂ
  unit : ∀ a, R.unitVec η a = ∑ k, e k • c a k
  /-- The parities of the basis vectors. -/
  π : ι → ZMod 2
  grade : ∀ a i, gradingOp (par N a a) *ᵥ c a i = sgn (π i) • c a i

namespace RangeNeutralFrame

variable {R par μ η} {Pr : ∀ a, Matrix (R.Idx N a a) (R.Idx N a a) ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (Fr : R.RangeNeutralFrame par μ η Pr ι)

/-- The vector with given coordinates in the frame at a label. -/
def vecLin (a : Lab) : (ι → ℂ) →ₗ[ℂ] (R.Idx N a a → ℂ) where
  toFun x := ∑ i, x i • Fr.c a i
  map_add' x y := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]

/-- The coordinate map sends coordinates to the combination of the frame vectors. -/
theorem vecLin_apply (a : Lab) (x : ι → ℂ) : Fr.vecLin a x = ∑ i, x i • Fr.c a i := rfl

/-- The coordinate map lands in the fixed range. -/
theorem vecLin_mem (a : Lab) (x : ι → ℂ) : Pr a *ᵥ Fr.vecLin a x = Fr.vecLin a x := by
  simp only [vecLin_apply, mulVec_sum, mulVec_smul, Fr.mem]

/-- **The coordinates of the frame at a label**, as a linear bijection onto the range. -/
def vecEquiv (a : Lab) : (ι → ℂ) ≃ₗ[ℂ] R.fixRange (Pr a) :=
  LinearEquiv.ofBijective ((Fr.vecLin a).codRestrict (R.fixRange (Pr a)) (Fr.vecLin_mem a))
    ⟨fun _ _ h => Fr.inj a (congrArg Subtype.val h), fun v =>
      (Fr.span a v.1 v.2).elim fun x hx => ⟨x, Subtype.ext hx⟩⟩

/-- The coordinate equivalence at label `a` sends coordinates to the combination of the frame
    vectors. -/
theorem vecEquiv_apply (a : Lab) (x : ι → ℂ) : (Fr.vecEquiv a x : R.Idx N a a → ℂ) = ∑ i, x i • Fr.c a i := rfl

/-- The product in the coordinates of a frame. -/
def coordMul (x y : ι → ℂ) : ι → ℂ := fun k => ∑ i, ∑ j, x i * y j * Fr.M i j k

/-- The parity in the coordinates of a frame. -/
def coordGr (x : ι → ℂ) : ι → ℂ := fun i => sgn (Fr.π i) * x i

/-- In frame coordinates, the neutral multiplication is the coordinate multiplication. -/
theorem vecLin_mul (a : Lab) (x y : ι → ℂ) :
    R.leftMul μ (Fr.vecLin a x) a (Fr.vecLin a y) = Fr.vecLin a (Fr.coordMul x y) := by
  rw [vecLin_apply, vecLin_apply, vecLin_apply, R.leftMul_sum_left]
  simp only [R.leftMul_smul_left, R.leftMul_sum_right, R.leftMul_smul_right, Fr.mul, Finset.smul_sum, smul_smul,
    coordMul, Finset.sum_smul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_assoc]

/-- In frame coordinates, the unit is the coordinate unit. -/
theorem vecLin_unit (a : Lab) : R.unitVec η a = Fr.vecLin a Fr.e := Fr.unit a

/-- In frame coordinates, the grading is the coordinate grading. -/
theorem vecLin_gr (a : Lab) (x : ι → ℂ) :
    gradingOp (par N a a) *ᵥ Fr.vecLin a x = Fr.vecLin a (Fr.coordGr x) := by
  simp only [vecLin_apply, coordGr, mulVec_sum, mulVec_smul, Fr.grade, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

include Fr in
/-- The unit vector lies in the range. -/
theorem unit_mem (a : Lab) : Pr a *ᵥ R.unitVec η a = R.unitVec η a := by
  rw [Fr.vecLin_unit]
  exact Fr.vecLin_mem a _

include Fr in
/-- The range is closed under the product. -/
theorem mul_mem (a : Lab) {v w : R.Idx N a a → ℂ} (hv : Pr a *ᵥ v = v) (hw : Pr a *ᵥ w = w) :
    Pr a *ᵥ R.leftMul μ v a w = R.leftMul μ v a w := by
  obtain ⟨x, rfl⟩ := Fr.span a v hv
  obtain ⟨y, rfl⟩ := Fr.span a w hw
  rw [← vecLin_apply, ← vecLin_apply, Fr.vecLin_mul]
  exact Fr.vecLin_mem a _

/-- **The transport of the range from one label to another** through the coordinates of the frame. -/
def transport (a a' : Lab) : R.fixRange (Pr a) ≃ₗ[ℂ] R.fixRange (Pr a') :=
  (Fr.vecEquiv a).symm.trans (Fr.vecEquiv a')

/-- Transport between labels preserves frame coordinates. -/
theorem transport_vecEquiv (a a' : Lab) (x : ι → ℂ) : Fr.transport a a' (Fr.vecEquiv a x) = Fr.vecEquiv a' x := by
  simp [transport]

/-- Transport between labels preserves the neutral multiplication. -/
theorem transport_mul (a a' : Lab) (v w : R.fixRange (Pr a)) :
    (Fr.transport a a' ⟨R.leftMul μ v.1 a w.1, Fr.mul_mem a v.2 w.2⟩ : R.Idx N a' a' → ℂ) =
      R.leftMul μ (Fr.transport a a' v).1 a' (Fr.transport a a' w).1 := by
  obtain ⟨x, rfl⟩ := (Fr.vecEquiv a).surjective v
  obtain ⟨y, rfl⟩ := (Fr.vecEquiv a).surjective w
  have e : (⟨R.leftMul μ (Fr.vecEquiv a x).1 a (Fr.vecEquiv a y).1, Fr.mul_mem a (Fr.vecEquiv a x).2
      (Fr.vecEquiv a y).2⟩ : R.fixRange (Pr a)) = Fr.vecEquiv a (Fr.coordMul x y) :=
    Subtype.ext (Fr.vecLin_mul a x y)
  rw [e, transport_vecEquiv, transport_vecEquiv, transport_vecEquiv]
  exact (Fr.vecLin_mul a' x y).symm

/-- Transport between labels preserves the unit. -/
theorem transport_unit (a a' : Lab) :
    (Fr.transport a a' ⟨R.unitVec η a, Fr.unit_mem a⟩ : R.Idx N a' a' → ℂ) = R.unitVec η a' := by
  have e : (⟨R.unitVec η a, Fr.unit_mem a⟩ : R.fixRange (Pr a)) = Fr.vecEquiv a Fr.e := Subtype.ext (Fr.unit a)
  rw [e, transport_vecEquiv]
  exact (Fr.unit a').symm

include Fr in
/-- The range is closed under the parity. -/
theorem gr_mem (a : Lab) {v : R.Idx N a a → ℂ} (hv : Pr a *ᵥ v = v) :
    Pr a *ᵥ (gradingOp (par N a a) *ᵥ v) = gradingOp (par N a a) *ᵥ v := by
  obtain ⟨x, rfl⟩ := Fr.span a v hv
  rw [← vecLin_apply, Fr.vecLin_gr]
  exact Fr.vecLin_mem a _

/-- Transport between labels preserves the grading. -/
theorem transport_gr (a a' : Lab) (v : R.fixRange (Pr a)) :
    (Fr.transport a a' ⟨gradingOp (par N a a) *ᵥ v.1, Fr.gr_mem a v.2⟩ : R.Idx N a' a' → ℂ) =
      gradingOp (par N a' a') *ᵥ (Fr.transport a a' v : R.Idx N a' a' → ℂ) := by
  obtain ⟨x, rfl⟩ := (Fr.vecEquiv a).surjective v
  have e : (⟨gradingOp (par N a a) *ᵥ (Fr.vecEquiv a x).1, Fr.gr_mem a (Fr.vecEquiv a x).2⟩ :
      R.fixRange (Pr a)) = Fr.vecEquiv a (Fr.coordGr x) := Subtype.ext (Fr.vecLin_gr a x)
  rw [e, transport_vecEquiv, transport_vecEquiv]
  exact (Fr.vecLin_gr a' x).symm

end RangeNeutralFrame

end RegularFibre

end SymPlGH.Evaluation.Ordinary
