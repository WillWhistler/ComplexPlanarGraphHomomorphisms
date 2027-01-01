module

public import SymPlGH.Decision.Spaces.Pair.Strictify
public import SymPlGH.Decision.Spaces.Pair.RangeIsometry
public import SymPlGH.Decision.Spaces.Pair.Realize

/-!
# The self-adjoint ranges of matrices on words, realized by matrices

See Theorem 45.2. The self-adjoint ranges of the matrices on words of an alphabet
`F` (`TargetRanges (Obj.monoidalDagger F)`) are pairs of a word and a projection matrix `p`;
their maps are matrices `f` with `f = q f p`. An isometry `v_P` onto the range of each projection
(`isoMat`, with `v v^* = p`, `v^* v = 1`) reads a map `f : P → Q` as the matrix `v_Q^* f v_P`.
This reading is faithful, linear, multiplicative and preserves adjoints; it is monoidal up to
the unitary tensorators `μ_{P,Q} = v_{P Q}^* (v_P ⊗ v_Q)`, and the unit has dimension one
(`rangeRealization`). Strictified, it is a word functor into the matrices on words
(`rangeWordFunctor`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {Lt : Type} {F : Alphabet Lt}

namespace RangeCoords

/-- The coordinates of the underlying word of a range. -/
abbrev Ix (P : TargetRanges (Obj.monoidalDagger F)) : Type := Word.Index F.dim P.obj.X.word

/-- The projection matrix of a range. -/
abbrev proj (P : TargetRanges (Obj.monoidalDagger F)) : Matrix (Ix P) (Ix P) ℂ :=
  Obj.read P.obj.p

/-- The matrix of a map of ranges. -/
abbrev rd {P Q : TargetRanges (Obj.monoidalDagger F)} (f : P ⟶ Q) : Matrix (Ix Q) (Ix P) ℂ :=
  Obj.read f.hom.f

/-- The projection of every target range is self-adjoint. -/
theorem proj_herm (P : TargetRanges (Obj.monoidalDagger F)) : (proj P)ᴴ = proj P :=
  congrArg Obj.read P.property

/-- The projection of every target range is idempotent. -/
theorem proj_idem (P : TargetRanges (Obj.monoidalDagger F)) : proj P * proj P = proj P :=
  congrArg Obj.read P.obj.idem

/-- The isometry onto the range. -/
abbrev vv (P : TargetRanges (Obj.monoidalDagger F)) : Matrix (Ix P) (Fin (isoRank (proj P))) ℂ :=
  isoMat (proj P)

/-- The isometry of a range is an isometry. -/
theorem vv_iso (P : TargetRanges (Obj.monoidalDagger F)) : (vv P)ᴴ * vv P = 1 :=
  (isoMat_spec (proj_herm P) (proj_idem P)).1

/-- The range projection of the isometry of a range is its projection. -/
theorem vv_proj (P : TargetRanges (Obj.monoidalDagger F)) : vv P * (vv P)ᴴ = proj P :=
  (isoMat_spec (proj_herm P) (proj_idem P)).2

/-- The adjoint isometry of a range is fixed by its projection. -/
theorem vvH_mul_proj (P : TargetRanges (Obj.monoidalDagger F)) : (vv P)ᴴ * proj P = (vv P)ᴴ := by
  have h := congrArg ((vv P)ᴴ * ·) (vv_proj P)
  simp only [← Matrix.mul_assoc, vv_iso, Matrix.one_mul] at h
  exact h.symm

/-- The reading of a map of ranges is fixed by the projections. -/
theorem rd_eq {P Q : TargetRanges (Obj.monoidalDagger F)} (f : P ⟶ Q) :
    rd f = proj Q * rd f * proj P := by
  have h := congrArg Obj.read f.hom.comm
  simp only [Obj.read_comp] at h
  exact h.symm

/-- The matrix of a composite of range maps is the product in reverse order. -/
theorem rd_comp {P Q R : TargetRanges (Obj.monoidalDagger F)} (f : P ⟶ Q) (g : Q ⟶ R) :
    rd (f ≫ g) = rd g * rd f := rfl

end RangeCoords

section Algebra

open Matrix

variable {A B C A' B' : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq A'] [DecidableEq B']
variable {ra rb rc ra' rb' r r' : ℕ}

/-- The comparison of the tensor of two ranges with the range of the tensor projection is unitary. -/
theorem range_mu_unitary {v : Matrix A (Fin ra) ℂ} {w : Matrix B (Fin rb) ℂ}
    {u : Matrix (A × B) (Fin r) ℂ} (hv : vᴴ * v = 1) (hw : wᴴ * w = 1) (hu : uᴴ * u = 1)
    (hp : u * uᴴ = (v * vᴴ) ⊗ₖ (w * wᴴ)) :
    uᴴ * (v ⊗ₖ w) * (uᴴ * (v ⊗ₖ w))ᴴ = 1 ∧ (uᴴ * (v ⊗ₖ w))ᴴ * (uᴴ * (v ⊗ₖ w)) = 1 := by
  constructor
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker]
    calc uᴴ * (v ⊗ₖ w) * ((vᴴ ⊗ₖ wᴴ) * u) = uᴴ * ((v ⊗ₖ w) * (vᴴ ⊗ₖ wᴴ)) * u := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [← mul_kronecker_mul, ← hp, ← Matrix.mul_assoc, hu, Matrix.one_mul, hu]
  · rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker]
    calc (vᴴ ⊗ₖ wᴴ) * u * (uᴴ * (v ⊗ₖ w)) = (vᴴ ⊗ₖ wᴴ) * (u * uᴴ) * (v ⊗ₖ w) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hp, ← mul_kronecker_mul, ← mul_kronecker_mul, ← Matrix.mul_assoc vᴴ,
            ← Matrix.mul_assoc wᴴ, hv, hw, Matrix.one_mul, Matrix.one_mul, hv, hw,
            one_kronecker_one]

/-- The compressed tensor of maps is the tensor of the compressed maps between the comparisons. -/
theorem range_map_tensor {v : Matrix A (Fin ra) ℂ} {w : Matrix B (Fin rb) ℂ}
    {v' : Matrix A' (Fin ra') ℂ} {w' : Matrix B' (Fin rb') ℂ}
    {u : Matrix (A × B) (Fin r) ℂ} {u' : Matrix (A' × B') (Fin r') ℂ}
    (f : Matrix A' A ℂ) (g : Matrix B' B ℂ) (hf : v' * v'ᴴ * f * (v * vᴴ) = f)
    (hg : w' * w'ᴴ * g * (w * wᴴ) = g) :
    u'ᴴ * (f ⊗ₖ g) * u =
      u'ᴴ * (v' ⊗ₖ w') * ((v'ᴴ * f * v) ⊗ₖ (w'ᴴ * g * w)) * (uᴴ * (v ⊗ₖ w))ᴴ := by
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker]
  have e : (v' * v'ᴴ * f * (v * vᴴ)) ⊗ₖ (w' * w'ᴴ * g * (w * wᴴ)) =
      (v' ⊗ₖ w') * ((v'ᴴ * f * v) ⊗ₖ (w'ᴴ * g * w)) * (vᴴ ⊗ₖ wᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul]
    simp only [Matrix.mul_assoc]
  conv_lhs => rw [← hf, ← hg, e]
  simp only [Matrix.mul_assoc]

/-- The compressed associator is the associativity matrix between the comparisons. -/
theorem range_map_assoc {ra rb rc rxy ryz rl rr : ℕ} {vX : Matrix A (Fin ra) ℂ}
    {vY : Matrix B (Fin rb) ℂ} {vZ : Matrix C (Fin rc) ℂ} {pX : Matrix A A ℂ} {pY : Matrix B B ℂ}
    {pZ : Matrix C C ℂ} {uXY : Matrix (A × B) (Fin rxy) ℂ} {uYZ : Matrix (B × C) (Fin ryz) ℂ}
    {uL : Matrix ((A × B) × C) (Fin rl) ℂ} {uR : Matrix (A × (B × C)) (Fin rr) ℂ}
    (hpX : vX * vXᴴ = pX) (hpY : vY * vYᴴ = pY) (hpZ : vZ * vZᴴ = pZ)
    (hvX : vXᴴ * vX = 1) (hvY : vYᴴ * vY = 1) (hvZ : vZᴴ * vZ = 1)
    (hXY : uXY * uXYᴴ = pX ⊗ₖ pY) (hYZ : uYZ * uYZᴴ = pY ⊗ₖ pZ) :
    uRᴴ * (ofEquiv (Equiv.prodAssoc A B C) * ((pX ⊗ₖ pY) ⊗ₖ pZ)) * uL =
      uRᴴ * (vX ⊗ₖ uYZ) * (1 ⊗ₖ (uYZᴴ * (vY ⊗ₖ vZ))) * assocMat ra rb rc *
        ((uXYᴴ * (vX ⊗ₖ vY))ᴴ ⊗ₖ 1) * (uLᴴ * (uXY ⊗ₖ vZ))ᴴ := by
  have hpvY : pY * vY = vY := by rw [← hpY, Matrix.mul_assoc, hvY, Matrix.mul_one]
  have hpvZ : pZ * vZ = vZ := by rw [← hpZ, Matrix.mul_assoc, hvZ, Matrix.mul_one]
  have hvpX : vXᴴ * pX = vXᴴ := by rw [← hpX, ← Matrix.mul_assoc, hvX, Matrix.one_mul]
  have hvpY : vYᴴ * pY = vYᴴ := by rw [← hpY, ← Matrix.mul_assoc, hvY, Matrix.one_mul]
  have hR : uRᴴ * (vX ⊗ₖ uYZ) * (1 ⊗ₖ (uYZᴴ * (vY ⊗ₖ vZ))) = uRᴴ * (vX ⊗ₖ (vY ⊗ₖ vZ)) := by
    rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc uYZ, hYZ,
      ← mul_kronecker_mul, hpvY, hpvZ]
  have hL : ((uXYᴴ * (vX ⊗ₖ vY))ᴴ ⊗ₖ (1 : Matrix (Fin rc) (Fin rc) ℂ)) * (uLᴴ * (uXY ⊗ₖ vZ))ᴴ =
      ((vXᴴ ⊗ₖ vYᴴ) ⊗ₖ vZᴴ) * uL := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, conjTranspose_kronecker, conjTranspose_kronecker,
      ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, hXY,
      ← mul_kronecker_mul, hvpX, hvpY]
  have hM : (vX ⊗ₖ (vY ⊗ₖ vZ)) * assocMat ra rb rc * ((vXᴴ ⊗ₖ vYᴴ) ⊗ₖ vZᴴ) =
      ofEquiv (Equiv.prodAssoc A B C) * ((pX ⊗ₖ pY) ⊗ₖ pZ) := by
    rw [assocMat_eq, kronecker_assoc_ofEquiv, Matrix.mul_assoc, ← mul_kronecker_mul,
      ← mul_kronecker_mul, hpX, hpY, hpZ]
  symm
  calc _ = (uRᴴ * (vX ⊗ₖ uYZ) * (1 ⊗ₖ (uYZᴴ * (vY ⊗ₖ vZ)))) * assocMat ra rb rc *
        (((uXYᴴ * (vX ⊗ₖ vY))ᴴ ⊗ₖ 1) * (uLᴴ * (uXY ⊗ₖ vZ))ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = uRᴴ * (vX ⊗ₖ (vY ⊗ₖ vZ)) * assocMat ra rb rc * (((vXᴴ ⊗ₖ vYᴴ) ⊗ₖ vZᴴ) * uL) := by
        rw [hR, hL]
    _ = uRᴴ * ((vX ⊗ₖ (vY ⊗ₖ vZ)) * assocMat ra rb rc * ((vXᴴ ⊗ₖ vYᴴ) ⊗ₖ vZᴴ)) * uL := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hM]

/-- The compressed left unitor is the left unit matrix after the comparison. -/
theorem range_map_leftUnitor {re ra r : ℕ} {ve : Matrix Unit (Fin re) ℂ}
    {vX : Matrix A (Fin ra) ℂ} {pX : Matrix A A ℂ} {u : Matrix (Unit × A) (Fin r) ℂ}
    (hve : ∀ k, ve () k = 1) (hre : re = 1)
    (hu : u * uᴴ = (1 : Matrix Unit Unit ℂ) ⊗ₖ pX) (huu : uᴴ * u = 1) :
    vXᴴ * (ofEquiv (Equiv.uniqueProd A Unit) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ pX)) * u =
      leftUnitMat re ra * (uᴴ * (ve ⊗ₖ vX))ᴴ := by
  subst hre
  have hK : leftUnitMat 1 ra * (veᴴ ⊗ₖ vXᴴ) = vXᴴ * ofEquiv (Equiv.uniqueProd A Unit) := by
    rw [mul_ofEquiv]
    ext i ⟨⟨⟩, x⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [leftUnitMat, Matrix.one_apply, hve]
  have hpu : ((1 : Matrix Unit Unit ℂ) ⊗ₖ pX) * u = u := by
    rw [← hu, Matrix.mul_assoc, huu, Matrix.mul_one]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    ← Matrix.mul_assoc (leftUnitMat 1 ra), hK]
  simp only [Matrix.mul_assoc, hpu]

/-- The compressed right unitor is the right unit matrix after the comparison. -/
theorem range_map_rightUnitor {re ra r : ℕ} {ve : Matrix Unit (Fin re) ℂ}
    {vX : Matrix A (Fin ra) ℂ} {pX : Matrix A A ℂ} {u : Matrix (A × Unit) (Fin r) ℂ}
    (hve : ∀ k, ve () k = 1) (hre : re = 1)
    (hu : u * uᴴ = pX ⊗ₖ (1 : Matrix Unit Unit ℂ)) (huu : uᴴ * u = 1) :
    vXᴴ * (ofEquiv (Equiv.prodUnique A Unit) * (pX ⊗ₖ (1 : Matrix Unit Unit ℂ))) * u =
      rightUnitMat ra re * (uᴴ * (vX ⊗ₖ ve))ᴴ := by
  subst hre
  have hK : rightUnitMat ra 1 * (vXᴴ ⊗ₖ veᴴ) = vXᴴ * ofEquiv (Equiv.prodUnique A Unit) := by
    rw [mul_ofEquiv]
    ext i ⟨x, ⟨⟩⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp [rightUnitMat, Matrix.one_apply, hve]
  have hpu : (pX ⊗ₖ (1 : Matrix Unit Unit ℂ)) * u = u := by
    rw [← hu, Matrix.mul_assoc, huu, Matrix.mul_one]
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    ← Matrix.mul_assoc (rightUnitMat ra 1), hK]
  simp only [Matrix.mul_assoc, hpu]

/-- Compression of a composite passes through the middle range. -/
theorem comp_through {ra rb rc : ℕ} (vZ : Matrix C (Fin rc) ℂ) (vY : Matrix B (Fin rb) ℂ)
    (vX : Matrix A (Fin ra) ℂ) (g : Matrix C B ℂ) (f : Matrix B A ℂ) (hg : g * (vY * vYᴴ) = g) :
    vZᴴ * (g * f) * vX = vZᴴ * g * vY * (vYᴴ * f * vX) := by
  conv_lhs => rw [← hg]
  simp only [Matrix.mul_assoc]

end Algebra

namespace RangeCoords

/-- The reading of a map is fixed by the source projection. -/
theorem rd_mul_proj {P Q : TargetRanges (Obj.monoidalDagger F)} (f : P ⟶ Q) :
    rd f * proj P = rd f := by
  conv_lhs => rw [rd_eq f]
  rw [Matrix.mul_assoc, proj_idem, ← rd_eq f]

/-- The reading of a map is fixed by the range projections on both sides. -/
theorem vv_rd_vv {P Q : TargetRanges (Obj.monoidalDagger F)} (f : P ⟶ Q) :
    vv Q * (vv Q)ᴴ * rd f * (vv P * (vv P)ᴴ) = rd f := by
  rw [vv_proj, vv_proj]; exact (rd_eq f).symm

variable {L : Type} (V : L → TargetRanges (Obj.monoidalDagger F))

/-- The reading of a map between words in the coordinates of the isometries. -/
def rangeMap {X Y : Word L} : (real V X ⟶ real V Y) →ₗ[ℂ]
    Matrix (Fin (isoRank (proj (real V Y)))) (Fin (isoRank (proj (real V X)))) ℂ where
  toFun f := (vv (real V Y))ᴴ * rd f * vv (real V X)
  map_add' f g := by
    show (vv (real V Y))ᴴ * (rd f + rd g) * vv (real V X) = _
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c f := by
    show (vv (real V Y))ᴴ * (c • rd f) * vv (real V X) = _
    rw [Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- The isometry of a product of two words, with the product coordinates. -/
def vvT {X Y : Word L} : Matrix (Ix (real V X) × Ix (real V Y))
    (Fin (isoRank (proj (real V (.tensor X Y))))) ℂ :=
  vv (real V (.tensor X Y))

/-- The tensor isometry of two words is an isometry. -/
theorem vvT_iso (X Y : Word L) : (vvT V (X := X) (Y := Y))ᴴ * vvT V (X := X) (Y := Y) = 1 :=
  vv_iso _

/-- The range projection of the tensor isometry is the tensor of the projections. -/
theorem vvT_proj (X Y : Word L) :
    vvT V (X := X) (Y := Y) * (vvT V (X := X) (Y := Y))ᴴ =
      proj (real V X) ⊗ₖ proj (real V Y) := vv_proj _

end RangeCoords

open RangeCoords in
/-- **The self-adjoint ranges of matrices on words, realized by matrices** in the coordinates
of isometries onto the ranges, monoidal up to the unitary tensorators
`μ_{X,Y} = v_{X Y}^* (v_X ⊗ v_Y)`. -/
def rangeRealization {L : Type} (V : L → TargetRanges (Obj.monoidalDagger F)) :
    WordRealization (DaggerKaroubi.monoidalDagger (Obj.monoidalDagger F)) V where
  dim X := isoRank (proj (real V X))
  dim_empty := isoRank_one_unit
  map := rangeMap V
  injective := by
    intro X Y f g h
    apply DaggerKaroubi.underlying_injective
    apply Obj.read_injective
    have e : ∀ k : real V X ⟶ real V Y,
        rd k = vv (real V Y) * rangeMap V k * (vv (real V X))ᴴ := by
      intro k
      conv_lhs => rw [← vv_rd_vv k]
      show _ = vv (real V Y) * ((vv (real V Y))ᴴ * rd k * vv (real V X)) * (vv (real V X))ᴴ
      simp only [Matrix.mul_assoc]
    exact (e f).trans ((congrArg (fun m => vv (real V Y) * m * (vv (real V X))ᴴ) h).trans (e g).symm)
  map_id X := by
    show (vv (real V X))ᴴ * proj (real V X) * vv (real V X) = 1
    rw [vvH_mul_proj, vv_iso]
  map_comp f g := by
    show (vv _)ᴴ * (rd g * rd f) * vv _ = (vv _)ᴴ * rd g * vv _ * ((vv _)ᴴ * rd f * vv _)
    refine comp_through _ _ _ _ _ ?_
    rw [vv_proj]
    exact rd_mul_proj g
  map_adjoint f := by
    show (vv _)ᴴ * (rd f)ᴴ * vv _ = ((vv _)ᴴ * rd f * vv _)ᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  μ X Y := (vvT V (X := X) (Y := Y))ᴴ * (vv (real V X) ⊗ₖ vv (real V Y))
  μ_unitary X Y := by
    refine range_mu_unitary (vv_iso _) (vv_iso _) (vvT_iso V X Y) ?_
    rw [vv_proj, vv_proj, vvT_proj]
  map_tensor {X Y X' Y'} f g :=
    range_map_tensor (u := vvT V (X := X) (Y := X')) (u' := vvT V (X := Y) (Y := Y'))
      (rd f) (rd g) (vv_rd_vv f) (vv_rd_vv g)
  map_associator X Y Z :=
    range_map_assoc (uXY := vvT V (X := X) (Y := Y)) (uYZ := vvT V (X := Y) (Y := Z))
      (uL := vvT V (X := .tensor X Y) (Y := Z)) (uR := vvT V (X := X) (Y := .tensor Y Z))
      (vv_proj _) (vv_proj _) (vv_proj _) (vv_iso _) (vv_iso _) (vv_iso _)
      (vvT_proj V X Y) (vvT_proj V Y Z)
  map_leftUnitor X :=
    range_map_leftUnitor (u := vvT V (X := .empty) (Y := X)) isoMat_one_unit isoRank_one_unit
      (vvT_proj V .empty X) (vvT_iso V .empty X)
  map_rightUnitor X :=
    range_map_rightUnitor (u := vvT V (X := X) (Y := .empty)) isoMat_one_unit isoRank_one_unit
      (vvT_proj V X .empty) (vvT_iso V X .empty)

end SymPlGH.Decision.Spaces.Pair
