module

public import SymPlGH.Core.Matrix.MatrixOperatorFamily

/-!
The visible category of a matrix operator family: visible linear spaces of operators between
widths, the visible class of a concrete operator, and matrix multiplication as a bilinear
composition on these spaces.
-/

@[expose] public section

namespace SymPlGH

namespace MatrixOperatorFamily

variable {F : Type*} [Field F] {d : ℕ}
variable (P : MatrixOperatorFamily F d)

/-- The visible linear space of operators from width `a` to width `b`. -/
abbrev visibleHom (a b : ℕ) : Type _ :=
  P.hom a b ⧸ P.negligible a b

/-- The class of a concrete operator already known to be in the family. -/
def visibleMark {a b : ℕ} (x : P.hom a b) : P.visibleHom a b :=
  Submodule.Quotient.mk x

/-- The mark of zero is zero. -/
@[simp] theorem visibleMark_zero {a b : ℕ} :
    P.visibleMark (0 : P.hom a b) = 0 := rfl


/-- Matrix multiplication as a bilinear map on the operator spaces. -/
def composeBilinear {a b c : ℕ} :
    P.hom b c →ₗ[F] P.hom a b →ₗ[F] P.hom a c where
  toFun y := {
    toFun := fun x => ⟨y.1 * x.1, P.compose_mem x.2 y.2⟩
    map_add' := by
      intro x z
      apply Subtype.ext
      simp only [Submodule.coe_add, Matrix.mul_add]
    map_smul' := by
      intro t x
      apply Subtype.ext
      simp [Matrix.mul_smul]
  }
  map_add' := by
    intro y z
    ext x
    simp [Matrix.add_mul]
  map_smul' := by
    intro t y
    ext x
    simp [Matrix.smul_mul]

/-- Bilinear composition is matrix multiplication. -/
@[simp] theorem composeBilinear_apply {a b c : ℕ}
    (y : P.hom b c) (x : P.hom a b) :
    (P.composeBilinear y x).1 = y.1 * x.1 := rfl

/-- Bilinear composition followed by the visible quotient map. -/
def visibleComposeBilinear {a b c : ℕ} :
    P.hom b c →ₗ[F] P.hom a b →ₗ[F] P.visibleHom a c where
  toFun y := (Submodule.mkQ (P.negligible a c)).comp (P.composeBilinear y)
  map_add' := by
    intro y z
    ext x
    simp
  map_smul' := by
    intro t y
    ext x
    simp

/-- Visible bilinear composition is the mark of the composite. -/
@[simp] theorem visibleComposeBilinear_apply {a b c : ℕ}
    (y : P.hom b c) (x : P.hom a b) :
    P.visibleComposeBilinear y x =
      P.visibleMark (P.composeBilinear y x) := rfl


/-- The ordinary trace radical makes composition independent of both
representatives. -/
def visibleCompose {a b c : ℕ} :
    P.visibleHom b c →ₗ[F] P.visibleHom a b →ₗ[F] P.visibleHom a c :=
  P.visibleComposeBilinear.liftQ₂
    (P.negligible b c) (P.negligible a b)
    (by
      intro y hy
      rw [LinearMap.mem_ker]
      ext x
      apply (Submodule.Quotient.mk_eq_zero (P.negligible a c)).mpr
      exact P.negligible_comp_right y hy x)
    (by
      intro x hx
      rw [LinearMap.mem_ker]
      ext y
      apply (Submodule.Quotient.mk_eq_zero (P.negligible a c)).mpr
      exact P.negligible_comp_left x hx y)

/-- Visible composition of marks is the mark of the composite. -/
@[simp] theorem visibleCompose_marks {a b c : ℕ}
    (y : P.hom b c) (x : P.hom a b) :
    P.visibleCompose (P.visibleMark y) (P.visibleMark x) =
      P.visibleMark (P.composeBilinear y x) := rfl


/-- The identity matrix has a distinguished visible class. -/
def visibleIdentity (a : ℕ) : P.visibleHom a a :=
  P.visibleMark ⟨1, P.identity_mem a⟩

/-- Composing the visible identity after a visible morphism gives that morphism. -/
@[simp] theorem visibleCompose_identity_left {a b : ℕ}
    (x : P.visibleHom a b) :
    P.visibleCompose (P.visibleIdentity b) x = x := by
  induction x using Quotient.inductionOn' with
  | _ x =>
    change P.visibleMark
        (P.composeBilinear ⟨1, P.identity_mem b⟩ x) = P.visibleMark x
    congr 1
    apply Subtype.ext
    exact Matrix.one_mul x.1

/-- Composing a visible morphism after the visible identity gives that morphism. -/
@[simp] theorem visibleCompose_identity_right {a b : ℕ}
    (x : P.visibleHom a b) :
    P.visibleCompose x (P.visibleIdentity a) = x := by
  induction x using Quotient.inductionOn' with
  | _ x =>
    change P.visibleMark
        (P.composeBilinear x ⟨1, P.identity_mem a⟩) = P.visibleMark x
    congr 1
    apply Subtype.ext
    exact Matrix.mul_one x.1

end MatrixOperatorFamily

end SymPlGH
