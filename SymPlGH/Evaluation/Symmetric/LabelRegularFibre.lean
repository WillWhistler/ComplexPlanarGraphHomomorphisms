module

public import SymPlGH.Evaluation.Symmetric.LabelUnits
public import SymPlGH.Evaluation.Ordinary.FermionicFibre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The regular fibre of a pointed category

See Lemma 17.16. A pointed dagger category with labels
(`PointedLabels`) and a reading of the generated maps of a typed alphabet in it (`GeneratedReading`:
objects of words with unitary tensor and unit comparisons, a linear, multiplicative, adjoint- and
tensor-preserving faithful reading of generated maps, the structural maps read as the associator
and the unitors, closed values read as scalars) give the regular weak fibre
(`GeneratedReading.regularFibre`). The coordinates of a word `W` between labels `a, b` are an orthonormal
basis of `Hom(a, W ⊗ b)`, the generated maps act by postcomposition, and the tensor structure `J`
is the join `α ⊗ β ↦ (I_X ⊗ β) α`, which is unitary by semisimplicity. On the empty word the basis
at equal labels is the unit vector `λ⁻¹`, so the unit constraints hold on the nose.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open scoped Matrix Kronecker InnerProductSpace

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **A reading of generated maps in a pointed category** (for Lemma 17.16): objects of
words with unitary tensor and unit comparisons, and a faithful reading of the generated maps of
a typed alphabet that is linear, multiplicative, preserves adjoints and tensor products, reads the
structural reindexings as the associator and the unitors, and reads closed values as scalars. -/
structure GeneratedReading (d : MonoidalDagger Q) {L : Type} (F : Alphabet L) where
  w : Word L → Q
  e : ∀ X Y : Word L, w (.tensor X Y) ≅ w X ⊗ w Y
  e₀ : w .empty ≅ 𝟙_ Q
  e_unitary : ∀ X Y, d.adjoint (e X Y).hom = (e X Y).inv
  e₀_unitary : d.adjoint e₀.hom = e₀.inv
  G : ∀ {X Y : Word L}, F.homSpan X Y → (w X ⟶ w Y)
  G_add : ∀ {X Y : Word L} (f g : F.homSpan X Y), G (f + g) = G f + G g
  G_smul : ∀ {X Y : Word L} (r : ℂ) (f : F.homSpan X Y), G (r • f) = r • G f
  G_one : ∀ X : Word L, G ⟨1, F.one_mem X⟩ = 𝟙 _
  G_comp : ∀ {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z),
    G ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩ = G f ≫ G g
  G_adjoint : ∀ {X Y : Word L} (f : F.homSpan X Y), G ⟨f.1ᴴ, F.adjoint_mem f.2⟩ = d.adjoint (G f)
  G_tensor : ∀ {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y'),
    G ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ = (e X Y).hom ≫ (G f ⊗ₘ G g) ≫ (e X' Y').inv
  G_assoc : ∀ X Y Z : Word L,
    G ⟨ofEquiv (Equiv.prodAssoc (Word.Index F.dim X) (Word.Index F.dim Y) (Word.Index F.dim Z)),
      F.read_mem (.assoc X Y Z)⟩ =
      (e (.tensor X Y) Z).hom ≫ ((e X Y).hom ▷ w Z) ≫ (α_ (w X) (w Y) (w Z)).hom ≫
        (w X ◁ (e Y Z).inv) ≫ (e X (.tensor Y Z)).inv
  G_unitL : ∀ X : Word L,
    G ⟨ofEquiv (Equiv.uniqueProd (Word.Index F.dim X) Unit), F.read_mem (.unitL X)⟩ =
      (e .empty X).hom ≫ (e₀.hom ▷ w X) ≫ (λ_ (w X)).hom
  G_unitR : ∀ X : Word L,
    G ⟨ofEquiv (Equiv.prodUnique (Word.Index F.dim X) Unit), F.read_mem (.unitR X)⟩ =
      (e X .empty).hom ≫ (w X ◁ e₀.hom) ≫ (ρ_ (w X)).hom
  G_closed : ∀ z : F.homSpan .empty .empty, G z = e₀.hom ≫ (z.1 () () • 𝟙 (𝟙_ Q)) ≫ e₀.inv
  G_faithful : ∀ {X Y : Word L} (f : F.homSpan X Y), G f = 0 → f = 0

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]

namespace GeneratedReading

variable {d : MonoidalDagger Q} {Lab : Type} (P : PointedLabels d Lab)
variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- Postcomposition by an isomorphism identifies the Hom spaces from a label. -/
def vecIso (a : Lab) {X Y : Q} (i : X ≅ Y) : P.Vec a X ≃ₗ[ℂ] P.Vec a Y :=
  LinearEquiv.ofLinearMap ((P.rowState a).right i.hom) ((P.rowState a).right i.inv)
    (by rw [← P.right_comp, i.inv_hom_id, P.right_id]) (by rw [← P.right_comp, i.hom_inv_id, P.right_id])

/-- The unit vector of the empty word at a label. -/
def unitVecW (a : Lab) : P.Vec a (R.w .empty ⊗ P.obj a) :=
  (P.rowState a).vector _ ((λ_ (P.obj a)).inv ≫ (R.e₀.inv ▷ P.obj a))

/-- The unit vector has norm one. -/
theorem unitVecW_inner (a : Lab) : inner ℂ (R.unitVecW P a) (R.unitVecW P a) = 1 := by
  rw [unitVecW, ComplexDagger.RowState.inner_vector]
  change P.coeff a _ = 1
  have hl : d.adjoint (λ_ (P.obj a)).inv = (λ_ (P.obj a)).hom := by
    rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]
  have he : d.adjoint R.e₀.inv = R.e₀.hom := by
    rw [← R.e₀_unitary, d.adjoint_adjoint]
  have h : ((λ_ (P.obj a)).inv ≫ (R.e₀.inv ▷ P.obj a)) ≫
      d.adjoint ((λ_ (P.obj a)).inv ≫ (R.e₀.inv ▷ P.obj a)) = 𝟙 _ := by
    rw [d.adjoint_comp, d.adjoint_whiskerRight, he, hl, Category.assoc, ← comp_whiskerRight_assoc,
      Iso.inv_hom_id, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  rw [h]
  exact P.coeff_eq a (one_smul ℂ _).symm

/-- The unit vector at a label spans the Hom space of the empty word. -/
theorem unitVecW_span (a : Lab) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun _ : Fin 1 => R.unitVecW P a) := by
  intro x _
  obtain ⟨f, rfl⟩ := ((P.rowState a).vector _).surjective x
  have hf := P.unit_fibre_diag (f ≫ (R.e₀.hom ▷ P.obj a))
  have e : f = P.coeff a ((f ≫ (R.e₀.hom ▷ P.obj a)) ≫ (λ_ (P.obj a)).hom) •
      ((λ_ (P.obj a)).inv ≫ (R.e₀.inv ▷ P.obj a)) := by
    rw [← Linear.smul_comp, ← hf, Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  rw [e, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

/-- The unit vector at a label is a unit vector. -/
theorem unitVecW_orthonormal (a : Lab) : Orthonormal ℂ fun _ : Fin 1 => R.unitVecW P a := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [Subsingleton.elim i j, ite_eq_left rfl]
  exact R.unitVecW_inner P a

/-- The orthonormal basis `{λ⁻¹}` of the empty word at a label. -/
def unitBasisW (a : Lab) : OrthonormalBasis (Fin 1) ℂ (P.Vec a (R.w .empty ⊗ P.obj a)) :=
  OrthonormalBasis.mk (R.unitVecW_orthonormal P a) (R.unitVecW_span P a)

/-- The unit basis at a label consists of the unit vector. -/
theorem unitBasisW_apply (a : Lab) (i : Fin 1) : R.unitBasisW P a i = R.unitVecW P a := by
  simp [unitBasisW]

/-- **The unit fibre of the empty word is `k^{J₀}`.** -/
theorem finrank_empty [DecidableEq Lab] (a b : Lab) :
    Module.finrank ℂ (P.Vec a (R.w .empty ⊗ P.obj b)) = if a = b then 1 else 0 := by
  rw [← P.finrank_unit a b]
  exact (vecIso P a (whiskerRightIso R.e₀ (P.obj b))).finrank_eq

section Bases

variable [Fintype Lab] [DecidableEq Lab]

/-- The orthonormal bases of the fibres: the unit vector on the empty word at equal labels, the
standard basis otherwise. -/
def basis : ∀ (W : Word L) (a b : Lab),
    OrthonormalBasis (P.Idx a (R.w W ⊗ P.obj b)) ℂ (P.Vec a (R.w W ⊗ P.obj b))
  | .empty, a, b =>
    if h : a = b then by
      subst h
      exact (R.unitBasisW P a).reindex (finCongr (by rw [R.finrank_empty P a a]; simp))
    else P.onb a _
  | .letter _, a, _ => P.onb a _
  | .tensor _ _, a, _ => P.onb a _

/-- The basis of the empty word is the unit vector. -/
theorem basis_empty (a : Lab) (i : P.Idx a (R.w .empty ⊗ P.obj a)) :
    R.basis P .empty a a i = R.unitVecW P a := by
  simp [basis, unitBasisW_apply]

end Bases

section Matrices

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- The coordinates of a vector in an orthonormal basis. -/
def coord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (B : OrthonormalBasis ι ℂ E)
    (x : E) : ι → ℂ := fun i => inner ℂ (B i) x

/-- The vector with given coordinates. -/
def decode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (B : OrthonormalBasis ι ℂ E)
    (c : ι → ℂ) : E := ∑ i, c i • B i

/-- Decoding the coordinates of a vector recovers it. -/
theorem decode_coord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : OrthonormalBasis ι ℂ E) (x : E) : decode B (coord B x) = x :=
  B.sum_repr' x

/-- Taking coordinates of a decoded vector recovers the coordinates. -/
theorem coord_decode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : OrthonormalBasis ι ℂ E) (c : ι → ℂ) : coord B (decode B c) = c := by
  funext i
  simp only [coord, decode, inner_sum, inner_smul_right, orthonormal_iff_ite.mp B.orthonormal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Decoding a basis coordinate gives the basis vector. -/
theorem decode_single {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : OrthonormalBasis ι ℂ E) (i : ι) : decode B (Pi.single i 1) = B i := by
  simp [decode, Pi.single_apply]

/-- The matrix of a linear map in two orthonormal bases. -/
def basisMat {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
    [InnerProductSpace ℂ E'] (B : OrthonormalBasis ι ℂ E) (B' : OrthonormalBasis ι' ℂ E')
    (T : E →ₗ[ℂ] E') : Matrix ι' ι ℂ := fun i j => inner ℂ (B' i) (T (B j))

/-- The basis matrix of a linear map acts on coordinates as the map. -/
theorem basisMat_mulVec {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (B : OrthonormalBasis ι ℂ E)
    (B' : OrthonormalBasis ι' ℂ E') (T : E →ₗ[ℂ] E') (c : ι → ℂ) :
    basisMat B B' T *ᵥ c = coord B' (T (decode B c)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, basisMat, coord, decode, map_sum, map_smul, inner_sum,
    inner_smul_right]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The basis matrix is additive. -/
theorem basisMat_add {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (B : OrthonormalBasis ι ℂ E)
    (B' : OrthonormalBasis ι' ℂ E') (T T' : E →ₗ[ℂ] E') :
    basisMat B B' (T + T') = basisMat B B' T + basisMat B B' T' := by
  funext i j
  simp [basisMat, inner_add_right]

/-- The basis matrix is homogeneous. -/
theorem basisMat_smul {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (B : OrthonormalBasis ι ℂ E)
    (B' : OrthonormalBasis ι' ℂ E') (r : ℂ) (T : E →ₗ[ℂ] E') :
    basisMat B B' (r • T) = r • basisMat B B' T := by
  funext i j
  simp [basisMat, inner_smul_right]

/-- The basis matrix of the identity is the identity. -/
theorem basisMat_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (B : OrthonormalBasis ι ℂ E) : basisMat B B LinearMap.id = 1 := by
  funext i j
  simp only [basisMat, LinearMap.id_apply, orthonormal_iff_ite.mp B.orthonormal, Matrix.one_apply]

/-- The basis matrix of a composite is the product of the basis matrices. -/
theorem basisMat_comp {ι'' : Type*} [Fintype ι''] [DecidableEq ι''] {E E' E'' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    [NormedAddCommGroup E''] [InnerProductSpace ℂ E''] (B : OrthonormalBasis ι ℂ E)
    (B' : OrthonormalBasis ι' ℂ E') (B'' : OrthonormalBasis ι'' ℂ E'') (T : E →ₗ[ℂ] E')
    (T' : E' →ₗ[ℂ] E'') : basisMat B B'' (T' ∘ₗ T) = basisMat B' B'' T' * basisMat B B' T := by
  funext i j
  rw [Matrix.mul_apply]
  change inner ℂ (B'' i) (T' (T (B j))) = _
  conv_lhs => rw [← B'.sum_repr' (T (B j))]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, basisMat]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- The basis matrix of an adjoint is the conjugate transpose. -/
theorem basisMat_adjoint {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (B : OrthonormalBasis ι ℂ E)
    (B' : OrthonormalBasis ι' ℂ E') (T : E →ₗ[ℂ] E') (T' : E' →ₗ[ℂ] E)
    (adj : ∀ x y, inner ℂ x (T' y) = inner ℂ (T x) y) :
    basisMat B' B T' = (basisMat B B' T)ᴴ := by
  funext i j
  rw [Matrix.conjTranspose_apply]
  change inner ℂ (B i) (T' (B' j)) = star (inner ℂ (B' j) (T (B i)))
  rw [adj, ← inner_conj_symm]
  rfl

/-- A linear map with zero basis matrix is zero. -/
theorem eq_zero_of_basisMat {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] (B : OrthonormalBasis ι ℂ E)
    (B' : OrthonormalBasis ι' ℂ E') (T : E →ₗ[ℂ] E') (h : basisMat B B' T = 0) : T = 0 := by
  apply B.toBasis.ext
  intro j
  rw [OrthonormalBasis.coe_toBasis, LinearMap.zero_apply, ← B'.sum_repr' (T (B j))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hij := congrFun (congrFun h i) j
  change inner ℂ (B' i) (T (B j)) = 0 at hij
  rw [hij, zero_smul]

end Matrices

section Fibre

variable [Fintype Lab] [DecidableEq Lab]

/-- The reading of a generated map on the fibre between two labels: postcomposition by
`G f ▷ b` in the bases of the fibres. -/
def fibreMap {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    Matrix (P.Idx a (R.w Y ⊗ P.obj b)) (P.Idx a (R.w X ⊗ P.obj b)) ℂ :=
  basisMat (R.basis P X a b) (R.basis P Y a b) ((P.rowState a).right (R.G f ▷ P.obj b))

/-- The fibre map of a sum of arrows is the sum of the fibre maps. -/
theorem fibreMap_add {X Y : Word L} (f g : F.homSpan X Y) (a b : Lab) :
    R.fibreMap P (f + g) a b = R.fibreMap P f a b + R.fibreMap P g a b := by
  unfold fibreMap
  rw [R.G_add, MonoidalPreadditive.add_whiskerRight, P.right_add, basisMat_add]

/-- The fibre map of a scalar multiple is the scalar multiple of the fibre map. -/
theorem fibreMap_smul {X Y : Word L} (r : ℂ) (f : F.homSpan X Y) (a b : Lab) :
    R.fibreMap P (r • f) a b = r • R.fibreMap P f a b := by
  unfold fibreMap
  rw [R.G_smul, MonoidalLinear.smul_whiskerRight, P.right_smul, basisMat_smul]

/-- The fibre map of the identity is the identity matrix. -/
theorem fibreMap_one (X : Word L) (a b : Lab) : R.fibreMap P ⟨1, F.one_mem X⟩ a b = 1 := by
  unfold fibreMap
  rw [R.G_one, id_whiskerRight, P.right_id, basisMat_id]

/-- The fibre map of a composite is the product of the fibre maps. -/
theorem fibreMap_comp {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) (a b : Lab) :
    R.fibreMap P ⟨g.1 * f.1, F.comp_mem f.2 g.2⟩ a b = R.fibreMap P g a b * R.fibreMap P f a b := by
  unfold fibreMap
  rw [R.G_comp, comp_whiskerRight, P.right_comp, basisMat_comp (B' := R.basis P Y a b)]

/-- The fibre map of the adjoint is the conjugate transpose of the fibre map. -/
theorem fibreMap_adjoint {X Y : Word L} (f : F.homSpan X Y) (a b : Lab) :
    R.fibreMap P ⟨f.1ᴴ, F.adjoint_mem f.2⟩ a b = (R.fibreMap P f a b)ᴴ := by
  unfold fibreMap
  rw [R.G_adjoint, ← d.adjoint_whiskerRight]
  exact basisMat_adjoint _ _ _ _ (fun x y => P.inner_right_adjoint a _ x y)

/-- The fibre map acts on coordinates as composition. -/
theorem fibreMap_mulVec {X Y : Word L} (f : F.homSpan X Y) (a b : Lab)
    (c : P.Idx a (R.w X ⊗ P.obj b) → ℂ) :
    R.fibreMap P f a b *ᵥ c = coord (R.basis P Y a b)
      ((P.rowState a).right (R.G f ▷ P.obj b) (decode (R.basis P X a b) c)) :=
  basisMat_mulVec _ _ _ _

/-- The fibre map of a closed diagram at a label is its value times the identity. -/
theorem fibreMap_closed (z : F.homSpan .empty .empty) (b : Lab) :
    R.fibreMap P z b b = z.1 () () • 1 := by
  unfold fibreMap
  have hz : R.G z = z.1 () () • 𝟙 _ := by
    rw [R.G_closed, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id]
  rw [hz, MonoidalLinear.smul_whiskerRight, id_whiskerRight, P.right_smul, P.right_id, basisMat_smul,
    basisMat_id]

/-- A generated map reading as zero on every fibre is zero. -/
theorem fibreMap_faithful {X Y : Word L} (f : F.homSpan X Y) (h : ∀ a b, R.fibreMap P f a b = 0) :
    f = 0 := by
  apply R.G_faithful
  have hb : ∀ b, R.G f ▷ P.obj b = 0 := by
    intro b
    obtain ⟨n, l, v, _, total⟩ := P.resolve (R.w X ⊗ P.obj b)
    have kill : ∀ i, v i ≫ (R.G f ▷ P.obj b) = 0 := by
      intro i
      have hT := eq_zero_of_basisMat _ _ _ (h (l i) b)
      have := congrArg (fun T => T ((P.rowState (l i)).vector _ (v i))) hT
      simpa [ComplexDagger.RowState.right_vector] using this
    calc R.G f ▷ P.obj b = 𝟙 _ ≫ (R.G f ▷ P.obj b) := (Category.id_comp _).symm
      _ = 0 := by
        rw [← total, Preadditive.sum_comp]
        exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, kill i, Limits.comp_zero]
  obtain ⟨n, l, v, _, total⟩ := P.resolve (𝟙_ Q)
  calc R.G f = (ρ_ _).inv ≫ (R.w X ◁ 𝟙 (𝟙_ Q)) ≫ (R.G f ▷ 𝟙_ Q) ≫ (ρ_ _).hom := by
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
          Iso.inv_hom_id_assoc]
    _ = 0 := by
        rw [← total, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
        rw [whisker_exchange_assoc, hb]
        simp

/-- **The join of two fibre vectors** (Lemma 17.16): `α ⊗ β ↦ (I_X ⊗ β) α`, read on the tensor word
through the comparison `e`, bilinear. -/
def joinV (X Y : Word L) (a b c : Lab) :
    P.Vec a (R.w X ⊗ P.obj b) →ₗ[ℂ] P.Vec b (R.w Y ⊗ P.obj c) →ₗ[ℂ]
      P.Vec a (R.w (.tensor X Y) ⊗ P.obj c) :=
  LinearMap.mk₂ ℂ
    (fun u v => (P.rowState a).vector _ (P.joinHom (((P.rowState a).vector _).symm u)
      (((P.rowState b).vector _).symm v) ≫ ((R.e X Y).inv ▷ P.obj c)))
    (fun u u' v => by simp only [map_add, P.joinHom_add_left, Preadditive.add_comp])
    (fun r u v => by simp only [map_smul, P.joinHom_smul_left, Linear.smul_comp])
    (fun u v v' => by simp only [map_add, P.joinHom_add_right, Preadditive.add_comp])
    (fun r u v => by simp only [map_smul, P.joinHom_smul_right, Linear.smul_comp])

/-- The join of the row-state vectors of `u` and `v` is the row-state vector of their joined arrow
    followed by the inverse tensor comparison. -/
theorem joinV_apply (X Y : Word L) (a b c : Lab) (u : P.obj a ⟶ R.w X ⊗ P.obj b)
    (v : P.obj b ⟶ R.w Y ⊗ P.obj c) :
    R.joinV P X Y a b c ((P.rowState a).vector _ u) ((P.rowState b).vector _ v) =
      (P.rowState a).vector _ (P.joinHom u v ≫ ((R.e X Y).inv ▷ P.obj c)) := rfl

/-- The tensor structure of the fibre: the matrix of the joins of basis vectors. -/
def fibreJ (X Y : Word L) (a c : Lab) :
    Matrix (P.Idx a (R.w (.tensor X Y) ⊗ P.obj c))
      (Σ b : Lab, P.Idx a (R.w X ⊗ P.obj b) × P.Idx b (R.w Y ⊗ P.obj c)) ℂ :=
  fun i col => inner ℂ (R.basis P (.tensor X Y) a c i)
    (R.joinV P X Y a col.1 c (R.basis P X a col.1 col.2.1) (R.basis P Y col.1 c col.2.2))

/-- The tensor isometry acts on coordinates as joining. -/
theorem fibreJ_mulVec (X Y : Word L) (a c b : Lab) (x : P.Idx a (R.w X ⊗ P.obj b) → ℂ)
    (y : P.Idx b (R.w Y ⊗ P.obj c) → ℂ) :
    R.fibreJ P X Y a c *ᵥ Ordinary.relTensorVec b x y =
      coord (R.basis P (.tensor X Y) a c)
        (R.joinV P X Y a b c (decode (R.basis P X a b) x) (decode (R.basis P Y b c) y)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, coord, decode, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Ordinary.relTensorVec, fibreJ, dite_true]
    ring
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [Ordinary.relTensorVec, hb']
  · simp

/-- The comparison of a tensor word is an isometry after a label. -/
theorem e_inv_whisker_isometry (X Y : Word L) (c : Lab) :
    ((R.e X Y).inv ▷ P.obj c) ≫ d.adjoint ((R.e X Y).inv ▷ P.obj c) = 𝟙 _ := by
  have he : d.adjoint (R.e X Y).inv = (R.e X Y).hom := by
    rw [← R.e_unitary, d.adjoint_adjoint]
  rw [d.adjoint_whiskerRight, he, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]

/-- The inner product of joins through the same middle label is the product of the inner products. -/
theorem joinV_inner_same (X Y : Word L) (a b c : Lab) (u u' : P.Vec a (R.w X ⊗ P.obj b))
    (v v' : P.Vec b (R.w Y ⊗ P.obj c)) :
    inner ℂ (R.joinV P X Y a b c u v) (R.joinV P X Y a b c u' v') = inner ℂ v v' * inner ℂ u u' := by
  obtain ⟨f, rfl⟩ := ((P.rowState a).vector _).surjective u
  obtain ⟨f', rfl⟩ := ((P.rowState a).vector _).surjective u'
  obtain ⟨g, rfl⟩ := ((P.rowState b).vector _).surjective v
  obtain ⟨g', rfl⟩ := ((P.rowState b).vector _).surjective v'
  rw [R.joinV_apply, R.joinV_apply, P.inner_eq_coeff, P.inner_eq_coeff, P.inner_eq_coeff,
    d.adjoint_comp, Category.assoc, ← Category.assoc (_ ▷ P.obj c), R.e_inv_whisker_isometry,
    Category.id_comp, P.join_inner, P.coeff_eq a rfl]

/-- Joins through different middle labels are orthogonal. -/
theorem joinV_inner_ne (X Y : Word L) (a b b' c : Lab) (ne : b' ≠ b) (u : P.Vec a (R.w X ⊗ P.obj b))
    (u' : P.Vec a (R.w X ⊗ P.obj b')) (v : P.Vec b (R.w Y ⊗ P.obj c))
    (v' : P.Vec b' (R.w Y ⊗ P.obj c)) :
    inner ℂ (R.joinV P X Y a b c u v) (R.joinV P X Y a b' c u' v') = 0 := by
  obtain ⟨f, rfl⟩ := ((P.rowState a).vector _).surjective u
  obtain ⟨f', rfl⟩ := ((P.rowState a).vector _).surjective u'
  obtain ⟨g, rfl⟩ := ((P.rowState b).vector _).surjective v
  obtain ⟨g', rfl⟩ := ((P.rowState b').vector _).surjective v'
  rw [R.joinV_apply, R.joinV_apply, P.inner_eq_coeff, d.adjoint_comp, Category.assoc,
    ← Category.assoc (_ ▷ P.obj c), R.e_inv_whisker_isometry, Category.id_comp,
    P.join_orthogonal ne, P.coeff_eq a (zero_smul ℂ (𝟙 _)).symm]

/-- The joins of basis vectors. -/
def joinFamily (X Y : Word L) (a c : Lab)
    (col : Σ b : Lab, P.Idx a (R.w X ⊗ P.obj b) × P.Idx b (R.w Y ⊗ P.obj c)) :
    P.Vec a (R.w (.tensor X Y) ⊗ P.obj c) :=
  R.joinV P X Y a col.1 c (R.basis P X a col.1 col.2.1) (R.basis P Y col.1 c col.2.2)

/-- The join family of two words between two labels is orthonormal. -/
theorem joinFamily_orthonormal (X Y : Word L) (a c : Lab) : Orthonormal ℂ (R.joinFamily P X Y a c) := by
  rw [orthonormal_iff_ite]
  rintro ⟨b, j, k⟩ ⟨b', j', k'⟩
  unfold joinFamily
  by_cases hb : b = b'
  · subst hb
    rw [R.joinV_inner_same, orthonormal_iff_ite.mp (R.basis P Y b c).orthonormal,
      orthonormal_iff_ite.mp (R.basis P X a b).orthonormal]
    by_cases e1 : k = k' <;> by_cases e2 : j = j' <;> simp [e1, e2]
  · dsimp only
    rw [R.joinV_inner_ne P X Y a b b' c (Ne.symm hb)]
    exact (ite_eq_right_iff.mpr (fun h => (hb (congrArg Sigma.fst h)).elim)).symm

/-- The join family of two words between two labels spans the Hom space. -/
theorem joinFamily_span (X Y : Word L) (a c : Lab) :
    ⊤ ≤ Submodule.span ℂ (Set.range (R.joinFamily P X Y a c)) := by
  intro x _
  obtain ⟨h, rfl⟩ := ((P.rowState a).vector _).surjective x
  obtain ⟨n, l, f, g, hfg⟩ := P.join_span (X := R.w X) (Y := R.w Y) (h ≫ ((R.e X Y).hom ▷ P.obj c))
  have eh : h = (h ≫ ((R.e X Y).hom ▷ P.obj c)) ≫ ((R.e X Y).inv ▷ P.obj c) := by
    rw [Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  rw [eh, hfg, Preadditive.sum_comp, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have e := R.joinV_apply P X Y a (l i) c (f i) (g i)
  rw [← e, ← decode_coord (R.basis P X a (l i)) ((P.rowState a).vector _ (f i)),
    ← decode_coord (R.basis P Y (l i) c) ((P.rowState (l i)).vector _ (g i))]
  simp only [decode, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l i, k, j⟩, rfl⟩))

/-- The orthonormal basis of joins. -/
def joinONB (X Y : Word L) (a c : Lab) :
    OrthonormalBasis (Σ b : Lab, P.Idx a (R.w X ⊗ P.obj b) × P.Idx b (R.w Y ⊗ P.obj c)) ℂ
      (P.Vec a (R.w (.tensor X Y) ⊗ P.obj c)) :=
  OrthonormalBasis.mk (R.joinFamily_orthonormal P X Y a c) (R.joinFamily_span P X Y a c)

/-- **The tensor structure of the fibre is unitary** (Lemma 17.16). -/
theorem fibreJ_unitary (X Y : Word L) (a c : Lab) :
    (R.fibreJ P X Y a c)ᴴ * R.fibreJ P X Y a c = 1 ∧ R.fibreJ P X Y a c * (R.fibreJ P X Y a c)ᴴ = 1 := by
  constructor
  · funext col col'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, fibreJ, Complex.star_def, inner_conj_symm]
    rw [(R.basis P (.tensor X Y) a c).sum_inner_mul_inner]
    exact orthonormal_iff_ite.mp (R.joinFamily_orthonormal P X Y a c) col col'
  · funext i i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, fibreJ, Complex.star_def, inner_conj_symm]
    have h := (R.joinONB P X Y a c).sum_inner_mul_inner (R.basis P (.tensor X Y) a c i)
      (R.basis P (.tensor X Y) a c i')
    simp only [joinONB, OrthonormalBasis.coe_mk] at h
    rw [← orthonormal_iff_ite.mp (R.basis P (.tensor X Y) a c).orthonormal, ← h]
    rfl

/-- The join of arrows is natural in both words. -/
theorem join_natural_hom {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') {a b c : Lab}
    (u : P.obj a ⟶ R.w X ⊗ P.obj b) (v : P.obj b ⟶ R.w Y ⊗ P.obj c) :
    (P.joinHom u v ≫ ((R.e X Y).inv ▷ P.obj c)) ≫ (R.G ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ ▷ P.obj c) =
      P.joinHom (u ≫ (R.G f ▷ P.obj b)) (v ≫ (R.G g ▷ P.obj c)) ≫ ((R.e X' Y').inv ▷ P.obj c) := by
  rw [R.G_tensor]
  simp only [PointedLabels.joinHom, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [← comp_whiskerRight_assoc (R.e X Y).inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    tensorHom_def, comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← associator_inv_naturality_middle_assoc]

/-- The join is associative up to the associator. -/
theorem join_assoc_hom (X Y Z : Word L) {a b c e : Lab} (u : P.obj a ⟶ R.w X ⊗ P.obj b)
    (v : P.obj b ⟶ R.w Y ⊗ P.obj c) (t : P.obj c ⟶ R.w Z ⊗ P.obj e) :
    (P.joinHom (P.joinHom u v ≫ ((R.e X Y).inv ▷ P.obj c)) t ≫ ((R.e (.tensor X Y) Z).inv ▷ P.obj e)) ≫
        (R.G ⟨ofEquiv (Equiv.prodAssoc (Word.Index F.dim X) (Word.Index F.dim Y) (Word.Index F.dim Z)),
          F.read_mem (.assoc X Y Z)⟩ ▷ P.obj e) =
      P.joinHom u (P.joinHom v t ≫ ((R.e Y Z).inv ▷ P.obj e)) ≫ ((R.e X (.tensor Y Z)).inv ▷ P.obj e) := by
  rw [R.G_assoc]
  simp only [PointedLabels.joinHom, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [← comp_whiskerRight_assoc (R.e (.tensor X Y) Z).inv, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, id_whiskerRight, Category.id_comp]
  monoidal

/-- Joining with the unit on the left gives the arrow up to unitors. -/
theorem join_unitL_hom (X : Word L) {a c : Lab} (x : P.obj a ⟶ R.w X ⊗ P.obj c) :
    (P.joinHom ((λ_ (P.obj a)).inv ≫ (R.e₀.inv ▷ P.obj a)) x ≫ ((R.e .empty X).inv ▷ P.obj c)) ≫
        (R.G ⟨ofEquiv (Equiv.uniqueProd (Word.Index F.dim X) Unit), F.read_mem (.unitL X)⟩ ▷ P.obj c) =
      x := by
  rw [R.G_unitL]
  simp only [PointedLabels.joinHom, comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (R.e .empty X).inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight R.e₀.inv R.e₀.hom, Iso.inv_hom_id]
  simp only [id_whiskerRight, Category.id_comp]
  monoidal

/-- Joining with the unit on the right gives the arrow up to unitors. -/
theorem join_unitR_hom (X : Word L) {a c : Lab} (x : P.obj a ⟶ R.w X ⊗ P.obj c) :
    (P.joinHom x ((λ_ (P.obj c)).inv ≫ (R.e₀.inv ▷ P.obj c)) ≫ ((R.e X .empty).inv ▷ P.obj c)) ≫
        (R.G ⟨ofEquiv (Equiv.prodUnique (Word.Index F.dim X) Unit), F.read_mem (.unitR X)⟩ ▷ P.obj c) =
      x := by
  rw [R.G_unitR]
  simp only [PointedLabels.joinHom, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
  rw [← comp_whiskerRight_assoc (R.e X .empty).inv, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
    Category.assoc, ← comp_whiskerRight R.e₀.inv R.e₀.hom, Iso.inv_hom_id]
  simp only [id_whiskerRight, Category.comp_id]
  monoidal

/-- The join of vectors is natural in both words. -/
theorem joinV_natural {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a b c : Lab)
    (u : P.Vec a (R.w X ⊗ P.obj b)) (v : P.Vec b (R.w Y ⊗ P.obj c)) :
    (P.rowState a).right (R.G ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ ▷ P.obj c) (R.joinV P X Y a b c u v) =
      R.joinV P X' Y' a b c ((P.rowState a).right (R.G f ▷ P.obj b) u)
        ((P.rowState b).right (R.G g ▷ P.obj c) v) := by
  obtain ⟨u', rfl⟩ := ((P.rowState a).vector _).surjective u
  obtain ⟨v', rfl⟩ := ((P.rowState b).vector _).surjective v
  rw [R.joinV_apply, ComplexDagger.RowState.right_vector, ComplexDagger.RowState.right_vector,
    ComplexDagger.RowState.right_vector, R.joinV_apply, R.join_natural_hom]

/-- The join of vectors is associative. -/
theorem joinV_assoc (X Y Z : Word L) (a b c e : Lab) (u : P.Vec a (R.w X ⊗ P.obj b))
    (v : P.Vec b (R.w Y ⊗ P.obj c)) (t : P.Vec c (R.w Z ⊗ P.obj e)) :
    (P.rowState a).right (R.G ⟨ofEquiv (Equiv.prodAssoc (Word.Index F.dim X) (Word.Index F.dim Y)
        (Word.Index F.dim Z)), F.read_mem (.assoc X Y Z)⟩ ▷ P.obj e)
        (R.joinV P (.tensor X Y) Z a c e (R.joinV P X Y a b c u v) t) =
      R.joinV P X (.tensor Y Z) a b e u (R.joinV P Y Z b c e v t) := by
  obtain ⟨u', rfl⟩ := ((P.rowState a).vector _).surjective u
  obtain ⟨v', rfl⟩ := ((P.rowState b).vector _).surjective v
  obtain ⟨t', rfl⟩ := ((P.rowState c).vector _).surjective t
  rw [R.joinV_apply, R.joinV_apply, R.joinV_apply, R.joinV_apply, ComplexDagger.RowState.right_vector,
    R.join_assoc_hom]

/-- The unit point of the empty word at a label. -/
def unitPt (b : Lab) : P.Idx b (R.w .empty ⊗ P.obj b) :=
  ⟨0, by rw [R.finrank_empty P b b]; simp⟩

/-- Decoding the unit point gives the unit vector. -/
theorem decode_unitPt (a : Lab) :
    decode (R.basis P .empty a a) (Pi.single (R.unitPt P a) 1) = R.unitVecW P a := by
  rw [decode_single, R.basis_empty]

/-- The fibre join is natural in both words. -/
theorem fibreJ_natural {X X' Y Y' : Word L} (f : F.homSpan X X') (g : F.homSpan Y Y') (a c b : Lab)
    (x : P.Idx a (R.w X ⊗ P.obj b) → ℂ) (y : P.Idx b (R.w Y ⊗ P.obj c) → ℂ) :
    R.fibreMap P ⟨f.1 ⊗ₖ g.1, F.tensor_mem f.2 g.2⟩ a c *ᵥ
        (R.fibreJ P X Y a c *ᵥ Ordinary.relTensorVec b x y) =
      R.fibreJ P X' Y' a c *ᵥ Ordinary.relTensorVec b (R.fibreMap P f a b *ᵥ x) (R.fibreMap P g b c *ᵥ y) := by
  rw [R.fibreJ_mulVec, R.fibreMap_mulVec, decode_coord, R.fibreJ_mulVec, R.fibreMap_mulVec,
    R.fibreMap_mulVec, decode_coord, decode_coord, R.joinV_natural]

/-- The fibre join is associative. -/
theorem fibreJ_assoc (X Y Z : Word L) (a b c e : Lab) (x : P.Idx a (R.w X ⊗ P.obj b) → ℂ)
    (y : P.Idx b (R.w Y ⊗ P.obj c) → ℂ) (z : P.Idx c (R.w Z ⊗ P.obj e) → ℂ) :
    R.fibreMap P ⟨ofEquiv (Equiv.prodAssoc (Word.Index F.dim X) (Word.Index F.dim Y) (Word.Index F.dim Z)),
        F.read_mem (.assoc X Y Z)⟩ a e *ᵥ
      (R.fibreJ P (.tensor X Y) Z a e *ᵥ
        Ordinary.relTensorVec c (R.fibreJ P X Y a c *ᵥ Ordinary.relTensorVec b x y) z) =
      R.fibreJ P X (.tensor Y Z) a e *ᵥ
        Ordinary.relTensorVec b x (R.fibreJ P Y Z b e *ᵥ Ordinary.relTensorVec c y z) := by
  rw [R.fibreJ_mulVec P X Y a c b, R.fibreJ_mulVec, decode_coord, R.fibreMap_mulVec, decode_coord,
    R.fibreJ_mulVec P Y Z b e c, R.fibreJ_mulVec, decode_coord, R.joinV_assoc]

/-- The fibre join is left unital. -/
theorem fibreJ_unitL (X : Word L) (a c : Lab) (x : P.Idx a (R.w X ⊗ P.obj c) → ℂ) :
    R.fibreMap P ⟨ofEquiv (Equiv.uniqueProd (Word.Index F.dim X) Unit), F.read_mem (.unitL X)⟩ a c *ᵥ
      (R.fibreJ P .empty X a c *ᵥ Ordinary.relTensorVec a (Pi.single (R.unitPt P a) 1) x) = x := by
  rw [R.fibreJ_mulVec, R.fibreMap_mulVec, decode_coord, R.decode_unitPt]
  obtain ⟨x', hx'⟩ := ((P.rowState a).vector _).surjective (decode (R.basis P X a c) x)
  rw [← hx', unitVecW, R.joinV_apply, ComplexDagger.RowState.right_vector, R.join_unitL_hom, hx',
    coord_decode]

/-- The fibre join is right unital. -/
theorem fibreJ_unitR (X : Word L) (a c : Lab) (x : P.Idx a (R.w X ⊗ P.obj c) → ℂ) :
    R.fibreMap P ⟨ofEquiv (Equiv.prodUnique (Word.Index F.dim X) Unit), F.read_mem (.unitR X)⟩ a c *ᵥ
      (R.fibreJ P X .empty a c *ᵥ Ordinary.relTensorVec c x (Pi.single (R.unitPt P c) 1)) = x := by
  rw [R.fibreJ_mulVec, R.fibreMap_mulVec, decode_coord, R.decode_unitPt]
  obtain ⟨x', hx'⟩ := ((P.rowState a).vector _).surjective (decode (R.basis P X a c) x)
  rw [← hx', unitVecW, R.joinV_apply, ComplexDagger.RowState.right_vector, R.join_unitR_hom, hx',
    coord_decode]

/-- The fibre of the empty word has one index on the diagonal and none off it. -/
theorem card_empty (a b : Lab) :
    Fintype.card (P.Idx a (R.w .empty ⊗ P.obj b)) = if a = b then 1 else 0 := by
  rw [Fintype.card_fin, R.finrank_empty]

end Fibre

section Assembly

variable [Fintype Lab] [DecidableEq Lab]

/-- **The regular weak fibre of a pointed category** (Lemma 17.16): the coordinates of a word
between two labels are an orthonormal basis of `Hom(a, W ⊗ b)`, the generated maps act by
postcomposition, and the tensor structure is the join. -/
def regularFibre : Ordinary.RegularFibre F Lab where
  Idx W a b := P.Idx a (R.w W ⊗ P.obj b)
  idxFintype _ _ _ := inferInstance
  idxDecEq _ _ _ := inferInstance
  map f a b := R.fibreMap P f a b
  J X Y a c := R.fibreJ P X Y a c
  map_add f g a b := R.fibreMap_add P f g a b
  map_smul r f a b := R.fibreMap_smul P r f a b
  faithful f h := R.fibreMap_faithful P f h
  map_one X a b := R.fibreMap_one P X a b
  map_comp f g a b := R.fibreMap_comp P f g a b
  map_adjoint f a b := R.fibreMap_adjoint P f a b
  j_unitary X Y a c := R.fibreJ_unitary P X Y a c
  j_natural f g a c b x y := R.fibreJ_natural P f g a c b x y
  J_assoc X Y Z a b c e x y z := R.fibreJ_assoc P X Y Z a b c e x y z
  unitPt b := R.unitPt P b
  J_unitL X a c x := R.fibreJ_unitL P X a c x
  J_unitR X a c x := R.fibreJ_unitR P X a c x
  unit_dim a b := R.card_empty P a b
  closed z b := R.fibreMap_closed P z b

end Assembly

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
