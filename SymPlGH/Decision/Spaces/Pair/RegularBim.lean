module

public import SymPlGH.Decision.Spaces.Pair.LabelBim
public import SymPlGH.Decision.Spaces.Pair.BimFunctor
public import SymPlGH.Evaluation.Symmetric.LabelUnits

@[expose] public section

attribute [local simp] Function.swap

/-!
# The regular bimodule realization of a category with pointed labels

See Lemma 17.16 and Section 43.

A monoidal dagger category `Q` with finite-dimensional Hom spaces and pointed labels `L_a` (scalar
endomorphisms, no arrows between distinct labels, every object an orthogonal sum of labels) is realized
in the bimodules over `ℂ^Lab` (`PointedLabels.regularBim`): an object `X` goes to the label bimodule of the
Hom spaces `Hom(L_a, X ⊗ L_b)` in orthonormal bases, an arrow `f` to the blocks of postcomposition by
`f ▷ L_b`, and the tensor comparison is the join `u ⊗ v ↦ (X ◁ v) u`, reassociated, which is unitary on
the matching pairs by the resolutions of the labels. The realization is faithful by the resolutions of
`X ⊗ L_b` and of the unit, and the dimension of the bimodule of `X` is the sum of the dimensions of the
Hom spaces (`PointedLabels.regularBim_card`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Decision.Spaces.Pair
open scoped Kronecker

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab]

namespace PointedLabels

variable (P : PointedLabels d Lab)

/-- The block family of an object: the Hom spaces `Hom(L_a, X ⊗ L_b)` in orthonormal bases. -/
abbrev fam (X : Q) (p : Lab × Lab) : Type := P.Idx p.1 (X ⊗ P.obj p.2)

/-- The bimodule of an object. -/
abbrev regObj (X : Q) : BimCat (labelRef Lab) := labelObj (P.fam X)

/-- The blocks of an arrow: postcomposition by `f ▷ L_b`. -/
def regBlock {X Y : Q} (f : X ⟶ Y) (p : Lab × Lab) : Matrix (P.fam Y p) (P.fam X p) ℂ :=
  P.readHom p.1 (f ▷ P.obj p.2)

/-- The bimodule map of an arrow. -/
def regMap {X Y : Q} (f : X ⟶ Y) : P.regObj X ⟶ P.regObj Y := labelHom (P.regBlock f)

/-- The regular blocks are additive. -/
theorem regBlock_add {X Y : Q} (f g : X ⟶ Y) : P.regBlock (f + g) = P.regBlock f + P.regBlock g := by
  funext p; unfold regBlock; rw [MonoidalPreadditive.add_whiskerRight, P.readHom_add]; rfl

/-- The regular blocks commute with scalars. -/
theorem regBlock_smul {X Y : Q} (c : ℂ) (f : X ⟶ Y) : P.regBlock (c • f) = c • P.regBlock f := by
  funext p; unfold regBlock; rw [MonoidalLinear.smul_whiskerRight, P.readHom_smul]; rfl

/-- The bimodule maps of the arrows, as a linear map. -/
def regMapLinear (X Y : Q) : (X ⟶ Y) →ₗ[ℂ] (P.regObj X ⟶ P.regObj Y) where
  toFun := P.regMap
  map_add' f g := by
    apply BimHom.ext
    change blockDiagonal' (P.regBlock (f + g)) = blockDiagonal' (P.regBlock f) + blockDiagonal' (P.regBlock g)
    rw [regBlock_add, blockDiagonal'_add]
  map_smul' c f := by
    apply BimHom.ext
    change blockDiagonal' (P.regBlock (c • f)) = c • blockDiagonal' (P.regBlock f)
    rw [regBlock_smul, blockDiagonal'_smul]

/-! ### The join -/

/-- **Naturality of the join** in both arrows. -/
theorem joinHom_natural {X X' Y Y' : Q} (f : X ⟶ X') (g : Y ⟶ Y') {a b c : Lab}
    (u : P.obj a ⟶ X ⊗ P.obj b) (w : P.obj b ⟶ Y ⊗ P.obj c) :
    P.joinHom u w ≫ ((f ⊗ₘ g) ▷ P.obj c) = P.joinHom (u ≫ (f ▷ P.obj b)) (w ≫ (g ▷ P.obj c)) := by
  simp only [joinHom, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [tensorHom_def, comp_whiskerRight, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, associator_inv_naturality_middle]

/-- The join of two vectors. -/
def joinV (X Y : Q) (a b c : Lab) :
    P.Vec a (X ⊗ P.obj b) →ₗ[ℂ] P.Vec b (Y ⊗ P.obj c) →ₗ[ℂ] P.Vec a ((X ⊗ Y) ⊗ P.obj c) :=
  LinearMap.mk₂ ℂ
    (fun x y => (P.rowState a).vector _ (P.joinHom (((P.rowState a).vector _).symm x)
      (((P.rowState b).vector _).symm y)))
    (fun x x' y => by simp only [map_add, P.joinHom_add_left])
    (fun r x y => by simp only [map_smul, P.joinHom_smul_left])
    (fun x y y' => by simp only [map_add, P.joinHom_add_right])
    (fun r x y => by simp only [map_smul, P.joinHom_smul_right])

/-- The right action of the row state on joined vectors is the join of the actions on the factors. -/
theorem right_joinV {X X' Y Y' : Q} (f : X ⟶ X') (g : Y ⟶ Y') (a b c : Lab)
    (x : P.Vec a (X ⊗ P.obj b)) (y : P.Vec b (Y ⊗ P.obj c)) :
    (P.rowState a).right ((f ⊗ₘ g) ▷ P.obj c) (P.joinV X Y a b c x y) =
      P.joinV X' Y' a b c ((P.rowState a).right (f ▷ P.obj b) x) ((P.rowState b).right (g ▷ P.obj c) y) := by
  obtain ⟨x', rfl⟩ := ((P.rowState a).vector _).surjective x
  obtain ⟨y', rfl⟩ := ((P.rowState b).vector _).surjective y
  change (P.rowState a).right _ ((P.rowState a).vector _ (P.joinHom _ _)) = P.joinV X' Y' a b c
    ((P.rowState a).right _ ((P.rowState a).vector _ x')) ((P.rowState b).right _ ((P.rowState b).vector _ y'))
  rw [ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
    ComplexDagger.RowState.right_vector]
  change _ = (P.rowState a).vector _ (P.joinHom (((P.rowState a).vector _).symm ((P.rowState a).vector _ _))
    (((P.rowState b).vector _).symm ((P.rowState b).vector _ _)))
  simp only [LinearEquiv.symm_apply_apply]
  rw [P.joinHom_natural]

/-- The joins in the bases of the fibres as the blocks of the tensor comparison. -/
abbrev joinBlock (X Y : Q) (p : Lab × Lab) : Matrix (P.fam (X ⊗ Y) p) (midFam' (P.fam X) (P.fam Y) p) ℂ :=
  P.joinMat X Y p.1 p.2

/-! ### The unit -/

/-- The unit arrow from a label into the unit times a label: `λ⁻¹` at equal labels, zero otherwise. -/
def uMor (a b : Lab) : P.obj a ⟶ 𝟙_ Q ⊗ P.obj b :=
  if h : a = b then (λ_ (P.obj a)).inv ≫ (𝟙_ Q ◁ eqToHom (congrArg P.obj h)) else 0

/-- The unit vector of the unit fibre between two labels. -/
abbrev uVec (a b : Lab) : P.Vec a (𝟙_ Q ⊗ P.obj b) := (P.rowState a).vector _ (P.uMor a b)

/-- The label of a coordinate of the regular bimodule of `ℂ^Lab`. -/
abbrev rlab (r : Fin (labelRef Lab).k) : Lab := (Fintype.equivFin Lab).symm r

/-- The matrix of the unit comparison: the regular coordinate of a label goes to the unit vector of
the unit fibre at that label. -/
def unitMat : Matrix (P.regObj (𝟙_ Q)).bim.ι (unitObj (labelRef Lab)).bim.ι ℂ :=
  fun x r => if x.1.1 = rlab r then inner ℂ (P.onb x.1.1 _ x.2) (P.uVec x.1.1 x.1.2) else 0

/-- The coefficient of the unit vector on a coordinate of the unit fibre. -/
abbrev uc (x : (P.regObj (𝟙_ Q)).bim.ι) : ℂ := inner ℂ (P.onb x.1.1 _ x.2) (P.uVec x.1.1 x.1.2)

/-! ### The unitors -/

/-! ### The realization -/

end PointedLabels

end SymPlGH.Evaluation.Symmetric
