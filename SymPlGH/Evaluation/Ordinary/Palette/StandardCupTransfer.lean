module

public import SymPlGH.Evaluation.Ordinary.Palette.StandardCupCoords
public import SymPlGH.Evaluation.Ordinary.Palette.CutLoopWeights

@[expose] public section

attribute [local simp] Function.swap

/-!
# Standard cups are carried by unitary identifications of readings

Lemma 17.16,
Theorem 17.23.

The matrix of an antilinear map in orthonormal bases moves under changes of the bases by unitary matrices
(`antiMatrix₂_change`, `basisChange_unitary`), so it is unitary in all orthonormal bases as soon as it is in one
(`antiMatrix₂_unitary`). The component of a cup `ω` on the legs `Ab`, `A` at `(l, m)` is the matrix of the bending of
fibre vectors by the read cup (`cupComp_eq_antiMatrix₂`). If a cup `ω₂` of a second reading in the same pointed
category is identified with `ω` by unitaries `u`, `v` on its legs (`CupIdentified`), the bending by `ω₂` is the bending
by `ω` conjugated by the postcompositions with `u` and `v` (`bend₂_identified`), which carry orthonormal bases to
orthonormal bases. So `ω₂` is standard when `ω` is (`CupStandard.of_cupIdentified`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Ordinary
open scoped Matrix BigOperators InnerProductSpace

/-! ## Changes of orthonormal bases -/

section ChangeOfBases

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F] {ι κ ι' κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ι'] [DecidableEq ι'] [Fintype κ'] [DecidableEq κ']

/-- **The matrix of an antilinear map in orthonormal bases** of its target and its source. -/
def antiMatrix₂ (BF : OrthonormalBasis ι ℂ F) (β : E →ₗ⋆[ℂ] F) (BE : OrthonormalBasis κ ℂ E) : Matrix ι κ ℂ :=
  fun i j => ⟪BF i, β (BE j)⟫_ℂ

/-- The entries of the matrix of an antilinear map in orthonormal bases are the inner products `⟪BF
    i, β (BE j)⟫`. -/
theorem antiMatrix₂_apply (BF : OrthonormalBasis ι ℂ F) (β : E →ₗ⋆[ℂ] F) (BE : OrthonormalBasis κ ℂ E) (i : ι)
    (j : κ) : antiMatrix₂ BF β BE i j = ⟪BF i, β (BE j)⟫_ℂ := rfl

/-- **The matrix between two orthonormal bases** of a space. -/
def basisChange (B : OrthonormalBasis ι ℂ F) (B' : OrthonormalBasis ι' ℂ F) : Matrix ι' ι ℂ :=
  fun i a => ⟪B' i, B a⟫_ℂ

/-- The matrix between two orthonormal bases is unitary. -/
theorem basisChange_unitary (B : OrthonormalBasis ι ℂ F) (B' : OrthonormalBasis ι' ℂ F) :
    basisChange B B' * (basisChange B B')ᴴ = 1 ∧ (basisChange B B')ᴴ * basisChange B B' = 1 := by
  constructor
  · ext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [basisChange, conjTranspose_apply, Complex.star_def, inner_conj_symm]
    rw [B.sum_inner_mul_inner, orthonormal_iff_ite.mp B'.orthonormal]
  · ext a a'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [basisChange, conjTranspose_apply, Complex.star_def, inner_conj_symm]
    rw [B'.sum_inner_mul_inner, orthonormal_iff_ite.mp B.orthonormal]

/-- **The matrix of an antilinear map in new orthonormal bases**: `M' = P M Qᵀ` with the matrices `P`, `Q` between the
bases. -/
theorem antiMatrix₂_change (β : E →ₗ⋆[ℂ] F) (BF : OrthonormalBasis ι ℂ F) (BE : OrthonormalBasis κ ℂ E)
    (BF' : OrthonormalBasis ι' ℂ F) (BE' : OrthonormalBasis κ' ℂ E) :
    antiMatrix₂ BF' β BE' = basisChange BF BF' * antiMatrix₂ BF β BE * (basisChange BE BE')ᵀ := by
  ext i j
  simp only [antiMatrix₂, basisChange, Matrix.mul_apply, transpose_apply]
  conv_lhs => rw [← BE.sum_repr' (BE' j)]
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smulₛₗ, inner_smul_right, inner_conj_symm, ← BF.sum_inner_mul_inner (BF' i) (β (BE b)), mul_comm]

/-- **An antilinear map with a unitary matrix in one pair of orthonormal bases has a unitary matrix in every pair.** -/
theorem antiMatrix₂_unitary (β : E →ₗ⋆[ℂ] F) (BF : OrthonormalBasis ι ℂ F) (BE : OrthonormalBasis κ ℂ E)
    (BF' : OrthonormalBasis ι' ℂ F) (BE' : OrthonormalBasis κ' ℂ E)
    (h : antiMatrix₂ BF β BE * (antiMatrix₂ BF β BE)ᴴ = 1 ∧ (antiMatrix₂ BF β BE)ᴴ * antiMatrix₂ BF β BE = 1) :
    antiMatrix₂ BF' β BE' * (antiMatrix₂ BF' β BE')ᴴ = 1 ∧ (antiMatrix₂ BF' β BE')ᴴ * antiMatrix₂ BF' β BE' = 1 := by
  rw [antiMatrix₂_change β BF BE BF' BE']
  obtain ⟨hP, hP'⟩ := basisChange_unitary BF BF'
  obtain ⟨hQ, hQ'⟩ := basisChange_unitary BE BE'
  set P := basisChange BF BF'
  set Q := basisChange BE BE'
  set M := antiMatrix₂ BF β BE
  have hT : Qᵀ * (Qᵀ)ᴴ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hQ', transpose_one]
  have hT' : (Qᵀ)ᴴ * Qᵀ = 1 := by
    rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, hQ, transpose_one]
  constructor
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc P * M * Qᵀ * ((Qᵀ)ᴴ * (Mᴴ * Pᴴ)) = P * (M * (Qᵀ * (Qᵀ)ᴴ) * Mᴴ) * Pᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hT, Matrix.mul_one, h.1, Matrix.mul_one, hP]
  · rw [conjTranspose_mul, conjTranspose_mul]
    calc (Qᵀ)ᴴ * (Mᴴ * Pᴴ) * (P * M * Qᵀ) = (Qᵀ)ᴴ * (Mᴴ * (Pᴴ * P) * M) * Qᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hP', Matrix.mul_one, h.2, Matrix.mul_one, hT']

end ChangeOfBases

/-! ## Bending by a cup on two legs -/

section Bend

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {Ab A : Word L} (ω : F.homSpan .empty (.tensor Ab A))

/-- **The bending by a cup on two legs as an antilinear map** between the fibres `Hom(m, A ⊗ l)` and
`Hom(l, Ab ⊗ m)`. -/
def bendAnti₂ (l m : Lab) : P.Vec m (R.w A ⊗ P.obj l) →ₗ⋆[ℂ] P.Vec l (R.w Ab ⊗ P.obj m) where
  toFun x := (P.rowState l).vector _ (bendHom₂ P R ω (((P.rowState m).vector _).symm x))
  map_add' x y := by
    simp only [map_add, bendHom₂, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
  map_smul' c x := by
    simp only [map_smulₛₗ, bendHom₂, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    rfl

/-- The two-label antilinear bending map acts on row-state vectors through `bendHom₂`. -/
theorem bendAnti₂_apply (l m : Lab) (y : P.obj m ⟶ R.w A ⊗ P.obj l) :
    bendAnti₂ P R ω l m ((P.rowState m).vector _ y) = (P.rowState l).vector _ (bendHom₂ P R ω y) := rfl

/-- **The component of a cup on two legs is the matrix of the bending.** -/
theorem cupComp_eq_antiMatrix₂ (l m : Lab) :
    cupComp (R.regularFibre P) ω l m = antiMatrix₂ (R.basis P Ab l m) (bendAnti₂ P R ω l m) (R.basis P A m l) := by
  ext i j
  rw [cupComp_eq_inner_bend₂]
  rfl

end Bend

/-! ## Postcomposition by a unitary -/

section Post

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)

/-- **Postcomposition by a unitary on the first factor** is a linear isometry between fibres. -/
def postUnitary (a b : Lab) {W W' : Q} (w : W' ⟶ W) (hw : w ≫ d.adjoint w = 𝟙 _) (hw' : d.adjoint w ≫ w = 𝟙 _) :
    P.Vec a (W' ⊗ P.obj b) ≃ₗᵢ[ℂ] P.Vec a (W ⊗ P.obj b) :=
  (LinearEquiv.ofLinearMap ((P.rowState a).right (w ▷ P.obj b)) ((P.rowState a).right (d.adjoint w ▷ P.obj b))
    (by rw [← P.right_comp, ← comp_whiskerRight, hw', id_whiskerRight, P.right_id])
    (by rw [← P.right_comp, ← comp_whiskerRight, hw, id_whiskerRight, P.right_id])).isometryOfInner (by
      intro x y
      obtain ⟨x', rfl⟩ := ((P.rowState a).vector _).surjective x
      obtain ⟨y', rfl⟩ := ((P.rowState a).vector _).surjective y
      change inner ℂ ((P.rowState a).right (w ▷ P.obj b) ((P.rowState a).vector _ x'))
          ((P.rowState a).right (w ▷ P.obj b) ((P.rowState a).vector _ y')) = _
      rw [ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector, P.inner_eq_coeff,
        P.inner_eq_coeff, d.adjoint_comp, d.adjoint_whiskerRight, Category.assoc, ← comp_whiskerRight_assoc, hw,
        id_whiskerRight, Category.id_comp])

/-- Postcomposing with a unitary transfers row-state vectors. -/
theorem postUnitary_vector (a b : Lab) {W W' : Q} (w : W' ⟶ W) (hw : w ≫ d.adjoint w = 𝟙 _)
    (hw' : d.adjoint w ≫ w = 𝟙 _) (x : P.obj a ⟶ W' ⊗ P.obj b) :
    postUnitary P a b w hw hw' ((P.rowState a).vector _ x) = (P.rowState a).vector _ (x ≫ (w ▷ P.obj b)) := rfl

end Post

/-! ## Transfer along a unitary identification of cups -/

section Transfer

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {d : MonoidalDagger Q} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (P : PointedLabels d Lab)
  {L : Type} {F : Alphabet L} (R : GeneratedReading d F) {L₂ : Type} {F₂ : Alphabet L₂}
  (R₂ : GeneratedReading d F₂) {Ab A : Word L} {Ab₂ A₂ : Word L₂} (ω : F.homSpan .empty (.tensor Ab A))
  (ω₂ : F₂.homSpan .empty (.tensor Ab₂ A₂)) (u : R₂.w Ab₂ ⟶ R.w Ab) (v : R₂.w A₂ ⟶ R.w A)

/-- **The bending by an identified cup** is the bending by the cup conjugated by the unitaries: precomposition of the
fibre vector with `v` and postcomposition of the bent vector with `u*`. -/
theorem bend₂_identified (hid : CupIdentified R R₂ ω ω₂ u v) {l m : Lab} (y : P.obj m ⟶ R₂.w A₂ ⊗ P.obj l) :
    bendHom₂ P R₂ ω₂ y = bendHom₂ P R ω (y ≫ (v ▷ P.obj l)) ≫ (d.adjoint u ▷ P.obj m) := by
  obtain ⟨hu, -, hv, -, hcup⟩ := hid
  have hc : readCup₂ R₂ ω₂ = readCup₂ R ω ≫ (d.adjoint u ⊗ₘ d.adjoint v) := by
    simp only [readCup₂]
    rw [← hcup]
    simp only [Category.assoc]
    rw [tensorHom_comp_tensorHom, hu, hv, id_tensorHom_id, Category.comp_id]
  rw [bendHom₂, bendHom₂, hc, comp_whiskerRight, d.adjoint_comp, d.adjoint_whiskerRight]
  simp only [Category.assoc]
  congr 2
  rw [← tensorHom_id, associator_naturality_assoc, tensorHom_id, tensorHom_def', Category.assoc,
    ← whisker_exchange, ← whiskerLeft_comp_assoc]

/-- The entries of the component of an identified cup are the coordinates of the bending by the cup in the bases
moved by the unitaries. -/
theorem inner_bend₂_identified (hid : CupIdentified R R₂ ω ω₂ u v) (hu : u ≫ d.adjoint u = 𝟙 _)
    (hu' : d.adjoint u ≫ u = 𝟙 _) (hv : v ≫ d.adjoint v = 𝟙 _) (hv' : d.adjoint v ≫ v = 𝟙 _) (l m : Lab)
    (i : P.Idx l (R₂.w Ab₂ ⊗ P.obj m)) (j : P.Idx m (R₂.w A₂ ⊗ P.obj l)) :
    inner ℂ (R₂.basis P Ab₂ l m i)
        ((P.rowState l).vector _ (bendHom₂ P R₂ ω₂ (((P.rowState m).vector _).symm (R₂.basis P A₂ m l j)))) =
      antiMatrix₂ ((R₂.basis P Ab₂ l m).map (postUnitary P l m u hu hu')) (bendAnti₂ P R ω l m)
        ((R₂.basis P A₂ m l).map (postUnitary P m l v hv hv')) i j := by
  rw [antiMatrix₂_apply, OrthonormalBasis.map_apply, OrthonormalBasis.map_apply]
  obtain ⟨x, hx⟩ := ((P.rowState l).vector _).surjective (R₂.basis P Ab₂ l m i)
  obtain ⟨y, hy⟩ := ((P.rowState m).vector _).surjective (R₂.basis P A₂ m l j)
  rw [← hx, ← hy, LinearEquiv.symm_apply_apply, postUnitary_vector, postUnitary_vector, bendAnti₂_apply,
    P.inner_eq_coeff, P.inner_eq_coeff, bend₂_identified P R R₂ ω ω₂ u v hid y, d.adjoint_comp,
    d.adjoint_whiskerRight, Category.assoc]

/-- **A cup identified unitarily with a standard cup is standard** (Lemma 17.16): if unitaries `u`, `v` on the legs
carry the cup state of `ω₂` in a second
reading in the same pointed category to that of a standard cup `ω`, then `ω₂` is standard. -/
theorem _root_.SymPlGH.Evaluation.Ordinary.CupStandard.of_cupIdentified (hid : CupIdentified R R₂ ω ω₂ u v)
    (h : CupStandard (R.regularFibre P) ω) :
    CupStandard (R₂.regularFibre P) ω₂ := by
  have hid' := hid
  obtain ⟨hu, hu', hv, hv', -⟩ := hid'
  intro l m
  have e : cupComp (R₂.regularFibre P) ω₂ l m =
      antiMatrix₂ ((R₂.basis P Ab₂ l m).map (postUnitary P l m u hu hu')) (bendAnti₂ P R ω l m)
        ((R₂.basis P A₂ m l).map (postUnitary P m l v hv hv')) := by
    ext i j
    exact (cupComp_eq_inner_bend₂ P R₂ ω₂ l m i j).trans
      (inner_bend₂_identified P R R₂ ω ω₂ u v hid hu hu' hv hv' l m i j)
  have h1 := h l m
  rw [cupComp_eq_antiMatrix₂] at h1
  rw [e]
  exact antiMatrix₂_unitary (bendAnti₂ P R ω l m) (R.basis P Ab l m) (R.basis P A m l) _ _ h1

end Transfer

end SymPlGH.Evaluation.Ordinary.Palette
