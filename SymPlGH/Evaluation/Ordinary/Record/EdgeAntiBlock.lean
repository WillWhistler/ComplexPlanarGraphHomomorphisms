module

public import SymPlGH.Evaluation.Ordinary.Record.EdgeTwistVec
public import SymPlGH.Algebra.SuperStar.BlockOntoAnti

/-!
# The images under the edge maps cover every graded block at a label

See Lemma 17.20 and its proof and Lemmas 17.19 and 17.27.

Let an edge `E` of a graded module letter `Y`, unitary up to a nonzero scalar on the range of the read projection,
carry the right multiplication by a homogeneous element `x` of the strand to the left multiplication by `v_x` at a
fixed row label `a`, after the grading to the degree of `x`: `E R_x = L_(v_x) Γ^|x| E`. Applying this to `x`, `y` and
`x y` and cancelling `E` gives `v_(x y) = ± v_y v_x` when the left action on the row of `a` is faithful
(`edge_anti`), and the unit goes to the unit (`edge_unit`). The mirror statements hold for `E L_x = R_(v_x) Γ^|x| E` at
a fixed column label with the right action faithful on the column (`edge_anti'`, `edge_unit'`).

Read through a coordinate superalgebra `A` whose components at every label carry its product, unit and parity to
those of the fibre, the map `Ψ` at the label `a` becomes a unital even anti-homomorphism up to signs of `A`; when the
graded blocks of `A` have one dimension, every element times a block unit `z` is `Ψ(n)` times `z` for some `n`
(`exists_edge_mul_block`, `exists_edge_mul_block'`, by `FinSuperStarAlgebra.exists_anti_mul_block`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp)
open SymPlGH.Algebra.SuperStar
open scoped Matrix Kronecker

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (Pr : F.homSpan Y Y)
  (act : F.homSpan (.tensor N Y) Y)
  (hact : act.1 * (μ.1 ⊗ₖ (1 : Mat F.dim Y Y)) =
    act.1 * ((1 : Mat F.dim N N) ⊗ₖ act.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)))
  (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
  (ν : F.homSpan (.tensor Y N) Y)
  (hν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1) =
    ν.1 * (ν.1 ⊗ₖ (1 : Mat F.dim N N)) * (ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ)
  (hηPν : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
  (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (E : ∀ a c : Lab, Matrix (R.Idx Y a c) (R.Idx Y a c) ℂ) (κ : Lab → Lab → ℂ) (hκ : ∀ a c, κ a c ≠ 0)
  (hEE : ∀ a c, E a c * (E a c)ᴴ = κ a c • R.map Pr a c)
  (hPE : ∀ a c, R.map Pr a c * E a c = E a c) (hEP : ∀ a c, E a c * R.map Pr a c = E a c)

/-- **Right multiplication of the strand by itself is the left multiplication read the other way.** -/
theorem rightMulMat_self_mulVec {a : Lab} (x v : R.Idx N a a → ℂ) :
    R.rightMulMat μ x a *ᵥ v = R.leftMul μ v a x := by
  rw [R.rightMulMat_mulVec]
  rfl

/-- The grading of `Y` to the power of a bit. -/
abbrev gradPow (b : Bool) (a c : Lab) : Matrix (R.Idx Y a c) (R.Idx Y a c) ℂ :=
  if b then gradingOp (par Y a c) else 1

/-- Grading powers multiply by adding exponents. -/
theorem gradPow_mul (b b' : Bool) (a c : Lab) :
    R.gradPow par b a c * R.gradPow par b' a c = R.gradPow (Y := Y) par (xor b b') a c := by
  cases b <;> cases b' <;> simp [gradPow, SymPlGH.Algebra.Super.gradingOp_mul_self]

/-- Grading powers are self-adjoint. -/
theorem gradPow_herm (b : Bool) (a c : Lab) : (R.gradPow (Y := Y) par b a c)ᴴ = R.gradPow par b a c := by
  cases b <;> simp [gradPow, SymPlGH.Algebra.Super.gradingOp_herm]

include hparMap hEE in
/-- The edge map after a grading power, times its adjoint, is `κ a c` times the fibre map of `Pr`. -/
theorem gradPow_edge_adj (b : Bool) (a c : Lab) :
    (R.gradPow par b a c * E a c) * (R.gradPow par b a c * E a c)ᴴ = κ a c • R.map Pr a c := by
  have hGP : R.gradPow par b a c * R.map Pr a c = R.map Pr a c * R.gradPow par b a c := by
    cases b
    · simp [gradPow]
    · exact (hparMap Pr a c).symm
  rw [Matrix.conjTranspose_mul, gradPow_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (E a c), hEE, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.mul_assoc, hGP, Matrix.mul_assoc, gradPow_mul, Bool.xor_self]
  simp [gradPow]

include hparMap hparJ in
/-- Grading powers commute with left multiplication by homogeneous vectors, up to sign. -/
theorem gradPow_leftMulMat (b b' : Bool) {a : Lab} (x : R.Idx N a a → ℂ)
    (hx : gradingOp (par N a a) *ᵥ x = if b' then -x else x) (c : Lab) :
    R.gradPow par b a c * R.leftMulMat act x c =
      (if b && b' then -1 else 1 : ℂ) • (R.leftMulMat act x c * R.gradPow par b a c) := by
  cases b
  · simp [gradPow]
  · have hG := R.leftMulMat_grading par hparMap hparJ act x c
    have hGG : gradingOp (par Y a c) * gradingOp (par Y a c) = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
    have h : gradingOp (par Y a c) * R.leftMulMat act x c =
        R.leftMulMat act (gradingOp (par N a a) *ᵥ x) c * gradingOp (par Y a c) := by
      rw [← hG, Matrix.mul_assoc, hGG, Matrix.mul_one]
    cases b'
    · simp only [gradPow, ite_true, Bool.and_false, Bool.false_eq_true, ite_false, one_smul]
      rw [h, hx]
      simp
    · simp only [gradPow, ite_true, Bool.and_self, neg_smul, one_smul]
      rw [h, hx]
      simp only [ite_true]
      rw [show -x = (-1 : ℂ) • x from (neg_one_smul ℂ x).symm, R.leftMulMat_smul, neg_one_smul, Matrix.neg_mul]

include hparMap hparJ in
/-- Grading powers commute with right multiplication by homogeneous vectors, up to sign. -/
theorem gradPow_rightMulMat (b b' : Bool) {c : Lab} (x : R.Idx N c c → ℂ)
    (hx : gradingOp (par N c c) *ᵥ x = if b' then -x else x) (a : Lab) :
    R.gradPow par b a c * R.rightMulMat ν x a =
      (if b && b' then -1 else 1 : ℂ) • (R.rightMulMat ν x a * R.gradPow par b a c) := by
  cases b
  · simp [gradPow]
  · have hG := R.rightMulMat_grading par hparMap hparJ ν x a
    have hGG : gradingOp (par Y a c) * gradingOp (par Y a c) = 1 := SymPlGH.Algebra.Super.gradingOp_mul_self
    have h : gradingOp (par Y a c) * R.rightMulMat ν x a =
        R.rightMulMat ν (gradingOp (par N c c) *ᵥ x) a * gradingOp (par Y a c) := by
      rw [← hG, Matrix.mul_assoc, hGG, Matrix.mul_one]
    cases b'
    · simp only [gradPow, ite_true, Bool.and_false, Bool.false_eq_true, ite_false, one_smul]
      rw [h, hx]
      simp
    · simp only [gradPow, ite_true, Bool.and_self, neg_smul, one_smul]
      rw [h, hx]
      simp only [ite_true]
      rw [R.rightMulMat_neg, Matrix.neg_mul]

section Rows

variable (hfaith : ∀ a (w : R.Idx N a a → ℂ), (∀ c, R.leftMulMat act w c * R.map Pr a c = 0) → w = 0)

include hact hν hparMap hparJ hκ hEE hfaith in
/-- **The edge reverses products at a row label** (Lemma 17.20): if `E`
carries the right multiplications by `X`, `Y` and `X Y` to the left multiplications by `v_X`, `v_Y`, `v_W` at the row
`a`, after the grading to their degrees, then `v_W = ± v_Y v_X`. -/
theorem edge_anti (a : Lab) (X Y' W : ∀ c, R.Idx N c c → ℂ) (bx by' : Bool) (vX vY vW : R.Idx N a a → ℂ)
    (hW : ∀ c, W c = R.leftMul μ (X c) c (Y' c))
    (hlX : ∀ c, E a c * R.rightMulMat ν (X c) a = R.leftMulMat act vX c * R.gradPow par bx a c * E a c)
    (hlY : ∀ c, E a c * R.rightMulMat ν (Y' c) a = R.leftMulMat act vY c * R.gradPow par by' a c * E a c)
    (hlW : ∀ c, E a c * R.rightMulMat ν (W c) a =
      R.leftMulMat act vW c * R.gradPow par (xor bx by') a c * E a c)
    (hpX : gradingOp (par N a a) *ᵥ vX = if bx then -vX else vX) :
    vW = (if by' && bx then -1 else 1 : ℂ) • R.leftMul μ vY a vX := by
  set s : ℂ := if by' && bx then -1 else 1
  refine sub_eq_zero.mp (hfaith a _ fun c => ?_)
  have hcomp : (R.leftMulMat act vW c - s • (R.leftMulMat act vY c * R.leftMulMat act vX c)) *
      (R.gradPow par (xor bx by') a c * E a c) = 0 := by
    have e1 : R.leftMulMat act vW c * (R.gradPow par (xor bx by') a c * E a c) =
        E a c * R.rightMulMat ν (Y' c) a * R.rightMulMat ν (X c) a := by
      rw [← Matrix.mul_assoc, ← hlW, hW, ← R.rightMulMat_act_mul μ ν hν, Matrix.mul_assoc]
    have e2 : E a c * R.rightMulMat ν (Y' c) a * R.rightMulMat ν (X c) a =
        s • (R.leftMulMat act vY c * R.leftMulMat act vX c * (R.gradPow par (xor bx by') a c * E a c)) := by
      rw [hlY, Matrix.mul_assoc, Matrix.mul_assoc, hlX, ← Matrix.mul_assoc (R.gradPow par by' a c),
        ← Matrix.mul_assoc (R.gradPow par by' a c), R.gradPow_leftMulMat act par hparMap hparJ by' bx vX hpX c,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      refine congrArg (s • ·) ?_
      rw [Bool.xor_comm bx by', ← R.gradPow_mul par by' bx]
      simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, e1, e2, Matrix.smul_mul, sub_self]
  have h := cancel_edge (hκ a c) (R.gradPow_edge_adj Pr par hparMap E κ hEE (xor bx by') a c) hcomp
  rw [R.leftMulMat_sub', R.leftMulMat_smul, ← R.leftMulMat_act_mul μ act hact]
  exact h

include hηP hηPν hκ hEE hPE hEP hfaith in
/-- **The edge keeps the unit at a row label**: if `E R_e = L_v E` for the unit `e`, then `v = e`. -/
theorem edge_unit (a : Lab) (v : R.Idx N a a → ℂ)
    (hl : ∀ c, E a c * R.rightMulMat ν (R.unitVec η c) a = R.leftMulMat act v c * E a c) :
    v = R.unitVec η a := by
  refine sub_eq_zero.mp (hfaith a _ fun c => ?_)
  have hcomp : (R.leftMulMat act v c - R.leftMulMat act (R.unitVec η a) c) * E a c = 0 := by
    rw [Matrix.sub_mul, ← hl, R.rightMulMat_act_unit_proj η Pr ν hηPν, hEP, R.leftMulMat_act_unit_proj η Pr act hηP,
      hPE, sub_self]
  rw [R.leftMulMat_sub']
  exact cancel_edge (hκ a c) (hEE a c) hcomp

end Rows

section Columns

variable (hfaith' : ∀ c (w : R.Idx N c c → ℂ), (∀ a, R.rightMulMat ν w a * R.map Pr a c = 0) → w = 0)

include hact hν hparMap hparJ hκ hEE hfaith' in
/-- **The edge reverses products at a column label**, the mirror of `edge_anti`: if `E` carries the left
multiplications by `X`, `Y` and `X Y` to the right multiplications by `v_X`, `v_Y`, `v_W` at the column `c`, after the
grading to their degrees, then `v_W = ± v_Y v_X`. -/
theorem edge_anti' (c : Lab) (X Y' W : ∀ a, R.Idx N a a → ℂ) (bx by' : Bool) (vX vY vW : R.Idx N c c → ℂ)
    (hW : ∀ a, W a = R.leftMul μ (X a) a (Y' a))
    (hlX : ∀ a, E a c * R.leftMulMat act (X a) c = R.rightMulMat ν vX a * R.gradPow par bx a c * E a c)
    (hlY : ∀ a, E a c * R.leftMulMat act (Y' a) c = R.rightMulMat ν vY a * R.gradPow par by' a c * E a c)
    (hlW : ∀ a, E a c * R.leftMulMat act (W a) c =
      R.rightMulMat ν vW a * R.gradPow par (xor bx by') a c * E a c)
    (hpY : gradingOp (par N c c) *ᵥ vY = if by' then -vY else vY) :
    vW = (if bx && by' then -1 else 1 : ℂ) • R.leftMul μ vY c vX := by
  set s : ℂ := if bx && by' then -1 else 1
  refine sub_eq_zero.mp (hfaith' c _ fun a => ?_)
  have hcomp : (R.rightMulMat ν vW a - s • (R.rightMulMat ν vX a * R.rightMulMat ν vY a)) *
      (R.gradPow par (xor bx by') a c * E a c) = 0 := by
    have e1 : R.rightMulMat ν vW a * (R.gradPow par (xor bx by') a c * E a c) =
        E a c * R.leftMulMat act (X a) c * R.leftMulMat act (Y' a) c := by
      rw [← Matrix.mul_assoc, ← hlW, hW, ← R.leftMulMat_act_mul μ act hact, Matrix.mul_assoc]
    have e2 : E a c * R.leftMulMat act (X a) c * R.leftMulMat act (Y' a) c =
        s • (R.rightMulMat ν vX a * R.rightMulMat ν vY a * (R.gradPow par (xor bx by') a c * E a c)) := by
      rw [hlX, Matrix.mul_assoc, Matrix.mul_assoc, hlY, ← Matrix.mul_assoc (R.gradPow par bx a c),
        ← Matrix.mul_assoc (R.gradPow par bx a c), R.gradPow_rightMulMat ν par hparMap hparJ bx by' vY hpY a,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      refine congrArg (s • ·) ?_
      rw [← R.gradPow_mul par bx by']
      simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, e1, e2, Matrix.smul_mul, sub_self]
  have h := cancel_edge (hκ a c) (R.gradPow_edge_adj Pr par hparMap E κ hEE (xor bx by') a c) hcomp
  rw [R.rightMulMat_sub'' ν, TypedRecord.rightMulMat_smul' R ν, ← R.rightMulMat_act_mul μ ν hν]
  exact h

include hηP hηPν hκ hEE hPE hEP hfaith' in
/-- **The edge keeps the unit at a column label**: if `E L_e = R_v E` for the unit `e`, then `v = e`. -/
theorem edge_unit' (c : Lab) (v : R.Idx N c c → ℂ)
    (hl : ∀ a, E a c * R.leftMulMat act (R.unitVec η a) c = R.rightMulMat ν v a * E a c) :
    v = R.unitVec η c := by
  refine sub_eq_zero.mp (hfaith' c _ fun a => ?_)
  have hcomp : (R.rightMulMat ν v a - R.rightMulMat ν (R.unitVec η c) a) * E a c = 0 := by
    rw [Matrix.sub_mul, ← hl, R.leftMulMat_act_unit_proj η Pr act hηP, hEP, R.rightMulMat_act_unit_proj η Pr ν hηPν,
      hPE, sub_self]
  rw [R.rightMulMat_sub'' ν]
  exact cancel_edge (hκ a c) (hEE a c) hcomp

end Columns

section Coords

variable {A : FinSuperStarAlgebra} (sc : ∀ c : Lab, (Fin A.N → ℂ) →ₗ[ℂ] (R.Idx N c c → ℂ))
  (hmul : ∀ c x y, sc c (A.mul x y) = R.leftMul μ (sc c x) c (sc c y)) (hunit : ∀ c, sc c A.u = R.unitVec η c)
  (hgr : ∀ c x, gradingOp (par N c c) *ᵥ sc c x = sc c (A.γ *ᵥ x))

/-- The parity bit of a homogeneous coordinate vector. -/
theorem homog_bit {x : Fin A.N → ℂ} (hx : A.Homog x) : ∃ b : Bool, A.γ *ᵥ x = if b then -x else x := by
  rcases hx with h | h
  · exact ⟨false, by simpa using h⟩
  · exact ⟨true, by simpa using h⟩

/-- The grading of a product of homogeneous elements has the sum of their bits. -/
theorem γ_mul_bit {x y : Fin A.N → ℂ} {bx by' : Bool} (hx : A.γ *ᵥ x = if bx then -x else x)
    (hy : A.γ *ᵥ y = if by' then -y else y) :
    A.γ *ᵥ A.mul x y = if xor bx by' then -A.mul x y else A.mul x y := by
  rw [FinSuperStarAlgebra.γ_mul, hx, hy]
  cases bx <;> cases by' <;> simp [FinSuperStarAlgebra.mul_neg, FinSuperStarAlgebra.neg_mul]

/-- **The coordinate form of a map preserving the components at a label**, as a linear map. -/
def coordMap (a : Lab) (hinj : ∀ x, sc a x = 0 → x = 0) (Ψ : Matrix (R.Idx N a a) (R.Idx N a a) ℂ)
    (hΨr : ∀ x, ∃ x', Ψ *ᵥ sc a x = sc a x') : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ) where
  toFun x := Classical.choose (hΨr x)
  map_add' x y := by
    refine sub_eq_zero.mp (hinj _ ?_)
    rw [_root_.map_sub, (sc a).map_add (Classical.choose (hΨr x)) (Classical.choose (hΨr y))]
    refine sub_eq_zero.mpr ((Classical.choose_spec (hΨr (x + y))).symm.trans ?_)
    rw [(sc a).map_add x y, mulVec_add]
    exact congrArg₂ (· + ·) (Classical.choose_spec (hΨr x)) (Classical.choose_spec (hΨr y))
  map_smul' c x := by
    rw [RingHom.id_apply]
    refine sub_eq_zero.mp (hinj _ ?_)
    rw [_root_.map_sub, (sc a).map_smul c (Classical.choose (hΨr x))]
    refine sub_eq_zero.mpr ((Classical.choose_spec (hΨr (c • x))).symm.trans ?_)
    rw [(sc a).map_smul c x, mulVec_smul]
    exact congrArg (c • ·) (Classical.choose_spec (hΨr x))

/-- The chart of the coordinate map of `x` is `Ψ` applied to the chart of `x`. -/
theorem sc_coordMap (a : Lab) (hinj : ∀ x, sc a x = 0 → x = 0) (Ψ : Matrix (R.Idx N a a) (R.Idx N a a) ℂ)
    (hΨr : ∀ x, ∃ x', Ψ *ᵥ sc a x = sc a x') (x : Fin A.N → ℂ) :
    sc a (R.coordMap sc a hinj Ψ hΨr x) = Ψ *ᵥ sc a x :=
  (Classical.choose_spec (hΨr x)).symm

/-- An injective chart is injective on coordinates. -/
theorem sc_inj (a : Lab) (hinj : ∀ x, sc a x = 0 → x = 0) {x y : Fin A.N → ℂ} (h : sc a x = sc a y) : x = y :=
  sub_eq_zero.mp (hinj _ (by rw [_root_.map_sub, h, sub_self]))

variable (hfaith : ∀ a (w : R.Idx N a a → ℂ), (∀ c, R.leftMulMat act w c * R.map Pr a c = 0) → w = 0)

include hact hν hηP hηPν hparMap hparJ hκ hEE hPE hEP hfaith hmul hunit hgr in
/-- **Every element times a block unit is an image under `Ψ` times the block unit, at a row label**
(Lemmas 17.20, 17.19 and 17.27): when `E` carries the right multiplications by the components of
homogeneous coordinate vectors to
the left multiplications by their images under `Ψ` at the row `a`, after the grading to their degrees, `Ψ` preserves
the components and commutes with the grading at `a`, and the graded blocks of the coordinate algebra have one
dimension. -/
theorem exists_edge_mul_block (a : Lab) (hinj : ∀ x, sc a x = 0 → x = 0)
    (Ψ : Matrix (R.Idx N a a) (R.Idx N a a) ℂ) (hΨr : ∀ x, ∃ x', Ψ *ᵥ sc a x = sc a x')
    (hΨγ : ∀ x, Ψ *ᵥ sc a (A.γ *ᵥ x) = gradingOp (par N a a) *ᵥ (Ψ *ᵥ sc a x))
    (hlaw : ∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) → ∀ c,
      E a c * R.rightMulMat ν (sc c x) a = R.leftMulMat act (Ψ *ᵥ sc a x) c * R.gradPow par b a c * E a c)
    (Z : A.EvenBlocks) (hk : ∀ l l', Z.k l = Z.k l') (l : Fin Z.r) (x : Fin A.N → ℂ) :
    ∃ n, R.leftMul μ (Ψ *ᵥ sc a n) a (sc a (Z.z l)) = R.leftMul μ (sc a x) a (sc a (Z.z l)) := by
  set ψ := R.coordMap sc a hinj Ψ hΨr
  have hsc := R.sc_coordMap sc a hinj Ψ hΨr
  have hγψ : ∀ x, ψ (A.γ *ᵥ x) = A.γ *ᵥ ψ x := fun x => R.sc_inj sc a hinj (by rw [hsc, hΨγ, ← hsc, hgr])
  have huψ : ψ A.u = A.u := by
    refine R.sc_inj sc a hinj ?_
    rw [hsc, hunit]
    refine R.edge_unit η Pr act hηP ν hηPν E κ hκ hEE hPE hEP hfaith a _ fun c => ?_
    have h := hlaw A.u false (by simp [FinSuperStarAlgebra.γ_u]) c
    rw [hunit, hunit] at h
    simpa [gradPow] using h
  have hanti : ∀ x y, A.Homog x → A.Homog y → ∃ t : ℂ, ψ (A.mul x y) = t • A.mul (ψ y) (ψ x) := by
    intro x y hx hy
    obtain ⟨bx, hbx⟩ := homog_bit hx
    obtain ⟨by', hby⟩ := homog_bit hy
    refine ⟨if by' && bx then -1 else 1, R.sc_inj sc a hinj ?_⟩
    rw [hsc, _root_.map_smul, hmul a (ψ y) (ψ x), hsc, hsc]
    refine R.edge_anti μ Pr act hact ν hν par hparMap hparJ E κ hκ hEE hfaith a (fun c => sc c x) (fun c => sc c y)
      (fun c => sc c (A.mul x y)) bx by' _ _ _ (fun c => hmul c x y) (hlaw x bx hbx) (hlaw y by' hby)
      (hlaw _ _ (γ_mul_bit hbx hby)) ?_
    rw [← hΨγ, hbx]
    cases bx <;> simp [mulVec_neg]
  obtain ⟨n, hn⟩ := FinSuperStarAlgebra.exists_anti_mul_block Z ψ hγψ huψ hanti hk l x
  refine ⟨n, ?_⟩
  rw [← hsc, ← hmul, hn, hmul]

end Coords

section CoordsCol

variable {A : FinSuperStarAlgebra} (sc : ∀ c : Lab, (Fin A.N → ℂ) →ₗ[ℂ] (R.Idx N c c → ℂ))
  (hmul : ∀ c x y, sc c (A.mul x y) = R.leftMul μ (sc c x) c (sc c y)) (hunit : ∀ c, sc c A.u = R.unitVec η c)
  (hgr : ∀ c x, gradingOp (par N c c) *ᵥ sc c x = sc c (A.γ *ᵥ x))
  (hfaith' : ∀ c (w : R.Idx N c c → ℂ), (∀ a, R.rightMulMat ν w a * R.map Pr a c = 0) → w = 0)

include hact hν hηP hηPν hparMap hparJ hκ hEE hPE hEP hfaith' hmul hunit hgr in
/-- **Every element times a block unit is an image under `Φ` times the block unit, at a column label**, the mirror
of `exists_edge_mul_block`. -/
theorem exists_edge_mul_block' (c : Lab) (hinj : ∀ x, sc c x = 0 → x = 0)
    (Φ : Matrix (R.Idx N c c) (R.Idx N c c) ℂ) (hΦr : ∀ x, ∃ x', Φ *ᵥ sc c x = sc c x')
    (hΦγ : ∀ x, Φ *ᵥ sc c (A.γ *ᵥ x) = gradingOp (par N c c) *ᵥ (Φ *ᵥ sc c x))
    (hlaw : ∀ x (b : Bool), A.γ *ᵥ x = (if b then -x else x) → ∀ a,
      E a c * R.leftMulMat act (sc a x) c = R.rightMulMat ν (Φ *ᵥ sc c x) a * R.gradPow par b a c * E a c)
    (Z : A.EvenBlocks) (hk : ∀ l l', Z.k l = Z.k l') (l : Fin Z.r) (x : Fin A.N → ℂ) :
    ∃ n, R.leftMul μ (Φ *ᵥ sc c n) c (sc c (Z.z l)) = R.leftMul μ (sc c x) c (sc c (Z.z l)) := by
  set ψ := R.coordMap sc c hinj Φ hΦr
  have hsc := R.sc_coordMap sc c hinj Φ hΦr
  have hγψ : ∀ x, ψ (A.γ *ᵥ x) = A.γ *ᵥ ψ x := fun x => R.sc_inj sc c hinj (by rw [hsc, hΦγ, ← hsc, hgr])
  have huψ : ψ A.u = A.u := by
    refine R.sc_inj sc c hinj ?_
    rw [hsc, hunit]
    refine R.edge_unit' η Pr act hηP ν hηPν E κ hκ hEE hPE hEP hfaith' c _ fun a => ?_
    have h := hlaw A.u false (by simp [FinSuperStarAlgebra.γ_u]) a
    rw [hunit, hunit] at h
    simpa [gradPow] using h
  have hanti : ∀ x y, A.Homog x → A.Homog y → ∃ t : ℂ, ψ (A.mul x y) = t • A.mul (ψ y) (ψ x) := by
    intro x y hx hy
    obtain ⟨bx, hbx⟩ := homog_bit hx
    obtain ⟨by', hby⟩ := homog_bit hy
    refine ⟨if bx && by' then -1 else 1, R.sc_inj sc c hinj ?_⟩
    rw [hsc, _root_.map_smul, hmul c (ψ y) (ψ x), hsc, hsc]
    refine R.edge_anti' μ Pr act hact ν hν par hparMap hparJ E κ hκ hEE hfaith' c (fun a => sc a x) (fun a => sc a y)
      (fun a => sc a (A.mul x y)) bx by' _ _ _ (fun a => hmul a x y) (hlaw x bx hbx) (hlaw y by' hby)
      (hlaw _ _ (γ_mul_bit hbx hby)) ?_
    rw [← hΦγ, hby]
    cases by' <;> simp [mulVec_neg]
  obtain ⟨n, hn⟩ := FinSuperStarAlgebra.exists_anti_mul_block Z ψ hγψ huψ hanti hk l x
  refine ⟨n, ?_⟩
  rw [← hsc, ← hmul, hn, hmul]

end CoordsCol

end RegularFibre

end SymPlGH.Evaluation.Ordinary
