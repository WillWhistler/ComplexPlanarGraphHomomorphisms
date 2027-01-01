module

public import SymPlGH.Evaluation.Symmetric.LabelShift
public import SymPlGH.Evaluation.Symmetric.LabelReindex
public import SymPlGH.Evaluation.Ordinary.FermionPairSplit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The regular fibre with the move of a fermion

See Lemma 17.16. Let a pointed dagger category have labels `(c, s)`, `s` the
exponent of a fermion `f` with a unitary `ε : f ⊗ f ≅ 𝟙`, and unitary isomorphisms `w ℓ : ℓ ⊗ f ≅ flip ℓ` that
contract twice through `ε` (`FermionMove`). The move of the fermion through a word `W` is
`α ↦ (I_W ⊗ w_c) α_assoc (α ⊗ I_f) w_a⁻¹` on `Hom(a, W ⊗ c)` (`FermionMove.moveHom`): the fermion is whiskered on
the right of both labels, so no braiding is needed. It preserves the inner products (`moveHom_inner`), commutes with
the generated maps (`moveHom_natural`) and with the composition map (`moveHom_join`), and moving twice is the identity
(`moveHom_moveHom`). In the orthonormal bases of the regular fibre this is the regular fibre with the fermion move
(`GeneratedReading.fermionFibre`).

Such moves exist for labels of a pointed dagger category with a fermion that moves every label, `ε ⊗ I_f = I_f ⊗ ε`
Lemma 17.16: the labels split into the pairs `{b, b ⊗ f}` (`pairSplit`), and on each pair the move of the first
label is the unitary of `b ⊗ f` with its label and the move of the second is forced by `ε`
(`PointedLabels.fermionMove`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel RegularFermionFibre relTensorVec PairQuot pairSplit pairSplit_flip)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}

section Contract

variable {f : Q} (ε : f ⊗ f ≅ 𝟙_ Q)

/-- **Whiskering twice by `f` and contracting through `ε` is the identity.** -/
theorem contract_square {A X C : Q} (u : A ⟶ X ⊗ C) :
    (ρ_ A).inv ≫ (A ◁ ε.inv) ≫ (α_ A f f).inv ≫ (u ▷ f ▷ f) ≫ ((α_ X C f).hom ▷ f) ≫ (α_ X (C ⊗ f) f).hom ≫
      (X ◁ (α_ C f f).hom) ≫ (X ◁ (C ◁ ε.hom)) ≫ (X ◁ (ρ_ C).hom) = u := by
  have h1 : (α_ A f f).inv ≫ (u ▷ f ▷ f) = (u ▷ (f ⊗ f)) ≫ (α_ (X ⊗ C) f f).inv := by
    rw [whiskerRight_tensor]
    simp
  have h2 : (α_ (X ⊗ C) f f).inv ≫ ((α_ X C f).hom ▷ f) ≫ (α_ X (C ⊗ f) f).hom ≫ (X ◁ (α_ C f f).hom) =
      (α_ X C (f ⊗ f)).hom := by
    monoidal
  have h3 : (α_ X C (f ⊗ f)).hom ≫ (X ◁ (C ◁ ε.hom)) = ((X ⊗ C) ◁ ε.hom) ≫ (α_ X C (𝟙_ Q)).hom := by
    rw [associator_naturality_right]
  calc _ = (ρ_ A).inv ≫ (A ◁ ε.inv) ≫ (u ▷ (f ⊗ f)) ≫ ((α_ (X ⊗ C) f f).inv ≫ ((α_ X C f).hom ▷ f) ≫
          (α_ X (C ⊗ f) f).hom ≫ (X ◁ (α_ C f f).hom)) ≫ (X ◁ (C ◁ ε.hom)) ≫ (X ◁ (ρ_ C).hom) := by
        rw [reassoc_of% h1]
        simp only [Category.assoc]
    _ = (ρ_ A).inv ≫ (u ▷ 𝟙_ Q) ≫ ((X ⊗ C) ◁ ε.inv) ≫ ((X ⊗ C) ◁ ε.hom) ≫ (α_ X C (𝟙_ Q)).hom ≫
          (X ◁ (ρ_ C).hom) := by
        rw [h2, reassoc_of% h3, whisker_exchange_assoc]
    _ = u := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
          Category.id_comp]
        simp

end Contract

/-- **The moves of the labels by a fermion** (Lemma 17.16): unitary isomorphisms `ℓ ⊗ f ≅ flip ℓ` of the labels
`(c, s)` that contract twice through `ε`. -/
structure FermionMove {J₀ : Type} (P : PointedLabels d (J₀ × Bool)) (f : Q) (ε : f ⊗ f ≅ 𝟙_ Q) where
  w : ∀ ℓ : J₀ × Bool, P.obj ℓ ⊗ f ≅ P.obj (flipLabel ℓ)
  unitary : ∀ ℓ, d.adjoint (w ℓ).hom = (w ℓ).inv
  square_false : ∀ c : J₀, ((w (c, false)).hom ▷ f) ≫ (w (c, true)).hom =
    (α_ (P.obj (c, false)) f f).hom ≫ (P.obj (c, false) ◁ ε.hom) ≫ (ρ_ (P.obj (c, false))).hom
  square_true : ∀ c : J₀, ((w (c, true)).hom ▷ f) ≫ (w (c, false)).hom =
    (α_ (P.obj (c, true)) f f).hom ≫ (P.obj (c, true) ◁ ε.hom) ≫ (ρ_ (P.obj (c, true))).hom

namespace FermionMove

variable {J₀ : Type} {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε)

/-- The adjoint of the inverse of a unitary move is the move. -/
theorem unitary_inv (ℓ : J₀ × Bool) : d.adjoint (Mv.w ℓ).inv = (Mv.w ℓ).hom := by
  rw [← Mv.unitary, d.adjoint_adjoint]

/-- **The move of the fermion on arrows**: whisker by `f` and attach the moves of the two labels. -/
def moveHom {X : Q} {a c : J₀ × Bool} (u : P.obj a ⟶ X ⊗ P.obj c) :
    P.obj (flipLabel a) ⟶ X ⊗ P.obj (flipLabel c) :=
  (Mv.w a).inv ≫ (u ▷ f) ≫ (α_ X (P.obj c) f).hom ≫ (X ◁ (Mv.w c).hom)

/-- The move of a sum of arrows is the sum of the moves. -/
theorem moveHom_add {X : Q} {a c : J₀ × Bool} (u u' : P.obj a ⟶ X ⊗ P.obj c) :
    Mv.moveHom (u + u') = Mv.moveHom u + Mv.moveHom u' := by
  simp only [moveHom, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The move is homogeneous. -/
theorem moveHom_smul {X : Q} {a c : J₀ × Bool} (r : ℂ) (u : P.obj a ⟶ X ⊗ P.obj c) :
    Mv.moveHom (r • u) = r • Mv.moveHom u := by
  simp only [moveHom, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- **The move preserves the scalar form**: `moveHom u ≫ (moveHom v)†` is `u ≫ v†` moved by `f`. -/
theorem moveHom_comp_adjoint {X : Q} {a c : J₀ × Bool} (u v : P.obj a ⟶ X ⊗ P.obj c) :
    Mv.moveHom u ≫ d.adjoint (Mv.moveHom v) = (Mv.w a).inv ≫ ((u ≫ d.adjoint v) ▷ f) ≫ (Mv.w a).hom := by
  simp only [moveHom, d.adjoint_comp, d.adjoint_whiskerLeft, d.adjoint_whiskerRight, d.adjoint_associator,
    Mv.unitary, Mv.unitary_inv, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]

/-- **The move commutes with postcomposition by an arrow whiskered on the right label.** -/
theorem moveHom_natural {X Y : Q} {a c : J₀ × Bool} (u : P.obj a ⟶ X ⊗ P.obj c) (g : X ⟶ Y) :
    Mv.moveHom (u ≫ (g ▷ P.obj c)) = Mv.moveHom u ≫ (g ▷ P.obj (flipLabel c)) := by
  simp only [moveHom, comp_whiskerRight, Category.assoc]
  rw [associator_naturality_left_assoc, whisker_exchange]

/-- **Moving twice is the identity**, for any two pairs of moves that contract twice through `ε`. -/
theorem moveHom_twice {A A' C C' X : Q} (wA : A ⊗ f ≅ A') (wA' : A' ⊗ f ≅ A) (wC : C ⊗ f ≅ C')
    (wC' : C' ⊗ f ≅ C) (hA : (wA.hom ▷ f) ≫ wA'.hom = (α_ A f f).hom ≫ (A ◁ ε.hom) ≫ (ρ_ A).hom)
    (hC : (wC.hom ▷ f) ≫ wC'.hom = (α_ C f f).hom ≫ (C ◁ ε.hom) ≫ (ρ_ C).hom) (u : A ⟶ X ⊗ C) :
    wA'.inv ≫ ((wA.inv ≫ (u ▷ f) ≫ (α_ X C f).hom ≫ (X ◁ wC.hom)) ▷ f) ≫ (α_ X C' f).hom ≫ (X ◁ wC'.hom) = u := by
  have hA' : wA'.hom = (wA.inv ▷ f) ≫ (α_ A f f).hom ≫ (A ◁ ε.hom) ≫ (ρ_ A).hom := by
    rw [← hA, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have eA : wA'.inv = (ρ_ A).inv ≫ (A ◁ ε.inv) ≫ (α_ A f f).inv ≫ (wA.hom ▷ f) := by
    apply Iso.inv_ext
    rw [hA']
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  have eC : (X ◁ (wC.hom ▷ f)) ≫ (X ◁ wC'.hom) = (X ◁ (α_ C f f).hom) ≫ (X ◁ (C ◁ ε.hom)) ≫
      (X ◁ (ρ_ C).hom) := by
    rw [← MonoidalCategory.whiskerLeft_comp, hC, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp]
  rw [eA]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc wA.hom wA.inv, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
    associator_naturality_middle_assoc, eC]
  exact contract_square ε u

/-- Moving an even-to-even arrow twice gives back the arrow. -/
theorem moveHom_moveHom_ff {X : Q} (c e : J₀) (u : P.obj (c, false) ⟶ X ⊗ P.obj (e, false)) :
    Mv.moveHom (a := (c, true)) (c := (e, true)) (Mv.moveHom u) = u :=
  moveHom_twice (Mv.w (c, false)) (Mv.w (c, true)) (Mv.w (e, false)) (Mv.w (e, true)) (Mv.square_false c)
    (Mv.square_false e) u

/-- Moving an even-to-odd arrow twice gives back the arrow. -/
theorem moveHom_moveHom_ft {X : Q} (c e : J₀) (u : P.obj (c, false) ⟶ X ⊗ P.obj (e, true)) :
    Mv.moveHom (a := (c, true)) (c := (e, false)) (Mv.moveHom u) = u :=
  moveHom_twice (Mv.w (c, false)) (Mv.w (c, true)) (Mv.w (e, true)) (Mv.w (e, false)) (Mv.square_false c)
    (Mv.square_true e) u

/-- Moving an odd-to-even arrow twice gives back the arrow. -/
theorem moveHom_moveHom_tf {X : Q} (c e : J₀) (u : P.obj (c, true) ⟶ X ⊗ P.obj (e, false)) :
    Mv.moveHom (a := (c, false)) (c := (e, true)) (Mv.moveHom u) = u :=
  moveHom_twice (Mv.w (c, true)) (Mv.w (c, false)) (Mv.w (e, false)) (Mv.w (e, true)) (Mv.square_true c)
    (Mv.square_false e) u

/-- Moving an odd-to-odd arrow twice gives back the arrow. -/
theorem moveHom_moveHom_tt {X : Q} (c e : J₀) (u : P.obj (c, true) ⟶ X ⊗ P.obj (e, true)) :
    Mv.moveHom (a := (c, false)) (c := (e, false)) (Mv.moveHom u) = u :=
  moveHom_twice (Mv.w (c, true)) (Mv.w (c, false)) (Mv.w (e, true)) (Mv.w (e, false)) (Mv.square_true c)
    (Mv.square_true e) u

/-- **The move commutes with the composition map of the regular fibre**: the moves of the middle label cancel. -/
theorem moveHom_join {X Y Z : Q} {a b c : J₀ × Bool} (u : P.obj a ⟶ X ⊗ P.obj b) (v : P.obj b ⟶ Y ⊗ P.obj c)
    (e : X ⊗ Y ⟶ Z) :
    Mv.moveHom (P.joinHom u v ≫ (e ▷ P.obj c)) =
      P.joinHom (Mv.moveHom u) (Mv.moveHom v) ≫ (e ▷ P.obj (flipLabel c)) := by
  have core : ((X ◁ v) ▷ f) ≫ ((α_ X Y (P.obj c)).inv ▷ f) ≫ (α_ (X ⊗ Y) (P.obj c) f).hom ≫
      ((X ⊗ Y) ◁ (Mv.w c).hom) = (α_ X (P.obj b) f).hom ≫ (X ◁ (v ▷ f)) ≫ (X ◁ (α_ Y (P.obj c) f).hom) ≫
        (X ◁ (Y ◁ (Mv.w c).hom)) ≫ (α_ X Y (P.obj (flipLabel c))).inv := by
    monoidal
  simp only [moveHom, PointedLabels.joinHom, comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [associator_naturality_left_assoc, ← whisker_exchange, reassoc_of% core]
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]

end FermionMove

section Fibre

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε)

namespace FermionMove

/-- **The move of the fermion on the vectors of the regular fibre.** -/
def moveLin (X : Q) (a c : J₀ × Bool) :
    P.Vec a (X ⊗ P.obj c) →ₗ[ℂ] P.Vec (flipLabel a) (X ⊗ P.obj (flipLabel c)) where
  toFun x := (P.rowState (flipLabel a)).vector _ (Mv.moveHom (((P.rowState a).vector _).symm x))
  map_add' x y := by rw [map_add, Mv.moveHom_add, map_add]
  map_smul' r x := by rw [map_smul, Mv.moveHom_smul, map_smul, RingHom.id_apply]

/-- The linear move on row-state vectors. -/
theorem moveLin_vector (X : Q) (a c : J₀ × Bool) (u : P.obj a ⟶ X ⊗ P.obj c) :
    Mv.moveLin X a c ((P.rowState a).vector _ u) = (P.rowState (flipLabel a)).vector _ (Mv.moveHom u) :=
  rfl

/-- **The move is isometric.** -/
theorem moveLin_inner (X : Q) (a c : J₀ × Bool) (x y : P.Vec a (X ⊗ P.obj c)) :
    inner ℂ (Mv.moveLin X a c x) (Mv.moveLin X a c y) = inner ℂ x y := by
  obtain ⟨u, rfl⟩ := ((P.rowState a).vector _).surjective x
  obtain ⟨v, rfl⟩ := ((P.rowState a).vector _).surjective y
  rw [Mv.moveLin_vector, Mv.moveLin_vector, ComplexDagger.RowState.inner_vector,
    ComplexDagger.RowState.inner_vector]
  change P.coeff (flipLabel a) (Mv.moveHom v ≫ d.adjoint (Mv.moveHom u)) = P.coeff a (v ≫ d.adjoint u)
  rw [Mv.moveHom_comp_adjoint]
  conv_lhs => rw [P.coeff_spec a (v ≫ d.adjoint u)]
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
    Iso.inv_hom_id]
  exact P.coeff_eq _ rfl

/-- The linear move is natural. -/
theorem moveLin_natural {X Y : Q} (g : X ⟶ Y) (a c : J₀ × Bool) :
    (P.rowState (flipLabel a)).right (g ▷ P.obj (flipLabel c)) ∘ₗ Mv.moveLin X a c =
      Mv.moveLin Y a c ∘ₗ (P.rowState a).right (g ▷ P.obj c) := by
  ext x
  obtain ⟨u, rfl⟩ := ((P.rowState a).vector _).surjective x
  simp only [LinearMap.comp_apply, Mv.moveLin_vector, ComplexDagger.RowState.right_vector, Mv.moveHom_natural]

end FermionMove

namespace GeneratedReading

variable {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **The matrix of the move of the fermion through a word**, in the orthonormal bases of the regular fibre. -/
def fermionMoveMat (W : Word L) (a c : J₀ × Bool) :
    Matrix (P.Idx (flipLabel a) (R.w W ⊗ P.obj (flipLabel c))) (P.Idx a (R.w W ⊗ P.obj c)) ℂ :=
  basisMat (R.basis P W a c) (R.basis P W (flipLabel a) (flipLabel c)) (Mv.moveLin (R.w W) a c)

/-- A linear isometry with a two-sided inverse has a unitary matrix in orthonormal bases. -/
theorem basisMat_unitary {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (B : OrthonormalBasis ι ℂ E) (B' : OrthonormalBasis ι' ℂ E') (T : E →ₗ[ℂ] E') (T' : E' →ₗ[ℂ] E)
    (iso : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y) (left : ∀ x, T' (T x) = x) (right : ∀ y, T (T' y) = y) :
    (basisMat B B' T)ᴴ * basisMat B B' T = 1 ∧ basisMat B B' T * (basisMat B B' T)ᴴ = 1 := by
  have adj : basisMat B' B T' = (basisMat B B' T)ᴴ :=
    basisMat_adjoint B B' T T' (fun x y => by rw [← iso x (T' y), right])
  have hl : T' ∘ₗ T = LinearMap.id := LinearMap.ext left
  have hr : T ∘ₗ T' = LinearMap.id := LinearMap.ext right
  rw [← adj, ← basisMat_comp, ← basisMat_comp, hl, hr, basisMat_id, basisMat_id]
  exact ⟨rfl, rfl⟩

/-- The fermion move matrix acts as the linear move. -/
theorem fermionMoveMat_mulVec (W : Word L) (a c : J₀ × Bool) (x : P.Idx a (R.w W ⊗ P.obj c) → ℂ) :
    R.fermionMoveMat Mv W a c *ᵥ x =
      coord (R.basis P W (flipLabel a) (flipLabel c)) (Mv.moveLin (R.w W) a c (decode (R.basis P W a c) x)) :=
  basisMat_mulVec _ _ _ _

/-- The move matrix of the fermion on each block is unitary. -/
theorem fermionMoveMat_unitary (W : Word L) (a c : J₀ × Bool) :
    (R.fermionMoveMat Mv W a c)ᴴ * R.fermionMoveMat Mv W a c = 1 ∧
      R.fermionMoveMat Mv W a c * (R.fermionMoveMat Mv W a c)ᴴ = 1 := by
  obtain ⟨a, s⟩ := a
  obtain ⟨c, t⟩ := c
  cases s <;> cases t
  · exact basisMat_unitary _ _ _ (Mv.moveLin (R.w W) (a, true) (c, true)) (Mv.moveLin_inner _ _ _)
      (fun x => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, false)).vector _).surjective x
        exact congrArg ((P.rowState (a, false)).vector _) (Mv.moveHom_moveHom_ff a c u))
      (fun y => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, true)).vector _).surjective y
        exact congrArg ((P.rowState (a, true)).vector _) (Mv.moveHom_moveHom_tt a c u))
  · exact basisMat_unitary _ _ _ (Mv.moveLin (R.w W) (a, true) (c, false)) (Mv.moveLin_inner _ _ _)
      (fun x => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, false)).vector _).surjective x
        exact congrArg ((P.rowState (a, false)).vector _) (Mv.moveHom_moveHom_ft a c u))
      (fun y => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, true)).vector _).surjective y
        exact congrArg ((P.rowState (a, true)).vector _) (Mv.moveHom_moveHom_tf a c u))
  · exact basisMat_unitary _ _ _ (Mv.moveLin (R.w W) (a, false) (c, true)) (Mv.moveLin_inner _ _ _)
      (fun x => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, true)).vector _).surjective x
        exact congrArg ((P.rowState (a, true)).vector _) (Mv.moveHom_moveHom_tf a c u))
      (fun y => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, false)).vector _).surjective y
        exact congrArg ((P.rowState (a, false)).vector _) (Mv.moveHom_moveHom_ft a c u))
  · exact basisMat_unitary _ _ _ (Mv.moveLin (R.w W) (a, false) (c, false)) (Mv.moveLin_inner _ _ _)
      (fun x => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, true)).vector _).surjective x
        exact congrArg ((P.rowState (a, true)).vector _) (Mv.moveHom_moveHom_tt a c u))
      (fun y => by
        obtain ⟨u, rfl⟩ := ((P.rowState (a, false)).vector _).surjective y
        exact congrArg ((P.rowState (a, false)).vector _) (Mv.moveHom_moveHom_ff a c u))

/-- The move matrix of the fermion commutes with the fibre maps of arrows. -/
theorem fermionMoveMat_natural {X Y : Word L} (g : F.homSpan X Y) (a c : J₀ × Bool) :
    R.fibreMap P g (flipLabel a) (flipLabel c) * R.fermionMoveMat Mv X a c =
      R.fermionMoveMat Mv Y a c * R.fibreMap P g a c := by
  unfold fibreMap fermionMoveMat
  rw [← basisMat_comp, ← basisMat_comp, Mv.moveLin_natural]

/-- **The move of the fermion through a tensor word is the move through both factors.** -/
theorem fermionMoveMat_J (X Y : Word L) (a b c : J₀ × Bool) (x : P.Idx a (R.w X ⊗ P.obj b) → ℂ)
    (y : P.Idx b (R.w Y ⊗ P.obj c) → ℂ) :
    R.fermionMoveMat Mv (.tensor X Y) a c *ᵥ (R.fibreJ P X Y a c *ᵥ relTensorVec b x y) =
      R.fibreJ P X Y (flipLabel a) (flipLabel c) *ᵥ
        relTensorVec (flipLabel b) (R.fermionMoveMat Mv X a b *ᵥ x) (R.fermionMoveMat Mv Y b c *ᵥ y) := by
  rw [R.fibreJ_mulVec, R.fibreJ_mulVec, fermionMoveMat_mulVec, fermionMoveMat_mulVec, fermionMoveMat_mulVec,
    decode_coord, decode_coord, decode_coord]
  congr 1
  obtain ⟨u, hu⟩ := ((P.rowState a).vector _).surjective (decode (R.basis P X a b) x)
  obtain ⟨v, hv⟩ := ((P.rowState b).vector _).surjective (decode (R.basis P Y b c) y)
  rw [← hu, ← hv, R.joinV_apply, Mv.moveLin_vector, Mv.moveLin_vector, Mv.moveLin_vector, R.joinV_apply,
    Mv.moveHom_join]

/-- **Moving twice is the identity** on the coordinates at two first labels of their pairs. -/
theorem fermionMoveMat_twice_ff (W : Word L) (c e : J₀) (y : P.Idx (c, false) (R.w W ⊗ P.obj (e, false)) → ℂ) :
    R.fermionMoveMat Mv W (flipLabel (c, false)) (flipLabel (e, false)) *ᵥ
      (R.fermionMoveMat Mv W (c, false) (e, false) *ᵥ y) = y := by
  rw [fermionMoveMat_mulVec, fermionMoveMat_mulVec, decode_coord]
  obtain ⟨u, hu⟩ := ((P.rowState (c, false)).vector _).surjective (decode (R.basis P W (c, false) (e, false)) y)
  rw [← hu, Mv.moveLin_vector, Mv.moveLin_vector]
  exact (congrArg (coord (R.basis P W (c, false) (e, false)))
    (congrArg ((P.rowState (c, false)).vector _) (Mv.moveHom_moveHom_ff c e u))).trans
    (by rw [hu, coord_decode])

/-- **Moving twice is the identity** on the coordinates at a first and a second label of their pairs. -/
theorem fermionMoveMat_twice_ft (W : Word L) (c e : J₀) (y : P.Idx (c, false) (R.w W ⊗ P.obj (e, true)) → ℂ) :
    R.fermionMoveMat Mv W (flipLabel (c, false)) (flipLabel (e, true)) *ᵥ
      (R.fermionMoveMat Mv W (c, false) (e, true) *ᵥ y) = y := by
  rw [fermionMoveMat_mulVec, fermionMoveMat_mulVec, decode_coord]
  obtain ⟨u, hu⟩ := ((P.rowState (c, false)).vector _).surjective (decode (R.basis P W (c, false) (e, true)) y)
  rw [← hu, Mv.moveLin_vector, Mv.moveLin_vector]
  exact (congrArg (coord (R.basis P W (c, false) (e, true)))
    (congrArg ((P.rowState (c, false)).vector _) (Mv.moveHom_moveHom_ft c e u))).trans
    (by rw [hu, coord_decode])

/-- **The regular fibre with the move of the fermion** (Lemma 17.16): the regular fibre of the reading over
the labels `(c, s)`, and the matrices of the move. -/
def fermionFibre : Ordinary.RegularFermionFibre F J₀ where
  toRegularFibre := R.regularFibre P
  move W a c := R.fermionMoveMat Mv W a c
  move_unitary W a c := R.fermionMoveMat_unitary Mv W a c
  move_natural g a c := R.fermionMoveMat_natural Mv g a c
  move_J X Y a b c x y := R.fermionMoveMat_J Mv X Y a b c x y
  move_move_ff W c e y := R.fermionMoveMat_twice_ff Mv W c e y
  move_move_ft W c e y := R.fermionMoveMat_twice_ft Mv W c e y

end GeneratedReading

end Fibre

section Split

variable {Lab : Type} (P : PointedLabels d Lab) {f : Q} (ε : f ⊗ f ≅ 𝟙_ Q) (hε : d.adjoint ε.hom = ε.inv)
  (hκ : (α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom = (ε.hom ▷ f) ≫ (λ_ f).hom)
  (hfree : ∀ a, P.labelShift ε a ≠ a)

namespace PointedLabels

/-- **The pairs of labels moved by the fermion**: the classes `{b, b ⊗ f}`. -/
abbrev FermionPairs : Type := PairQuot (P.labelShift ε) (P.labelShift_labelShift ε)

/-- The labels as pairs and exponents of the fermion. -/
def fermionSplit : FermionPairs P ε × Bool ≃ Lab :=
  (pairSplit (P.labelShift ε) (P.labelShift_labelShift ε) hfree).symm

/-- The label shift of a fermion split label. -/
theorem labelShift_fermionSplit (ℓ : FermionPairs P ε × Bool) :
    P.labelShift ε (P.fermionSplit ε hfree ℓ) = P.fermionSplit ε hfree (flipLabel ℓ) := by
  apply (pairSplit (P.labelShift ε) (P.labelShift_labelShift ε) hfree).injective
  rw [pairSplit_flip]
  simp only [fermionSplit, Equiv.apply_symm_apply]

/-- The labels over the pairs and exponents. -/
abbrev fermionLabels : PointedLabels d (FermionPairs P ε × Bool) := P.reindex (P.fermionSplit ε hfree)

/-- The move of a label by the fermion, from the unitary of `b ⊗ f` with its label. -/
def fermionBaseMove (ℓ : FermionPairs P ε × Bool) :
    (P.fermionLabels ε hfree).obj ℓ ⊗ f ≅ (P.fermionLabels ε hfree).obj (flipLabel ℓ) :=
  (P.labelShiftIso ε (P.fermionSplit ε hfree ℓ)).symm ≪≫
    eqToIso (congrArg P.obj (P.labelShift_fermionSplit ε hfree ℓ))


/-- The inverse of a unitary isomorphism is unitary. -/
theorem unitary_symm {X Y : Q} (u : X ≅ Y) (hu : d.adjoint u.hom = u.inv) : d.adjoint u.symm.hom = u.symm.inv := by
  simp only [Iso.symm_hom, Iso.symm_inv]
  rw [← hu, d.adjoint_adjoint]

/-- A unitary isomorphism followed by an identification of its target is unitary. -/
theorem unitary_trans_eqToIso {X Y Z : Q} (u : X ≅ Y) (hu : d.adjoint u.hom = u.inv) (h : Y = Z) :
    d.adjoint (u ≪≫ eqToIso h).hom = (u ≪≫ eqToIso h).inv := by
  subst h
  simpa using hu

/-- The base move of the fermion is unitary. -/
theorem fermionBaseMove_unitary (ℓ : FermionPairs P ε × Bool) :
    d.adjoint (P.fermionBaseMove ε hfree ℓ).hom = (P.fermionBaseMove ε hfree ℓ).inv :=
  unitary_trans_eqToIso (P.labelShiftIso ε (P.fermionSplit ε hfree ℓ)).symm
    (unitary_symm _ (P.labelShiftIso_unitary ε _)) _

/-- The move of the second label of a pair, forced by `ε`. -/
def fermionDualMove (c : FermionPairs P ε) :
    (P.fermionLabels ε hfree).obj (flipLabel (c, false)) ⊗ f ≅ (P.fermionLabels ε hfree).obj (c, false) :=
  whiskerRightIso (P.fermionBaseMove ε hfree (c, false)).symm f ≪≫ α_ _ f f ≪≫ whiskerLeftIso _ ε ≪≫ ρ_ _

/-- The dual move of the fermion is the adjoint base move whiskered with the square. -/
theorem fermionDualMove_hom (c : FermionPairs P ε) :
    (P.fermionDualMove ε hfree c).hom = ((P.fermionBaseMove ε hfree (c, false)).inv ▷ f) ≫
      (α_ ((P.fermionLabels ε hfree).obj (c, false)) f f).hom ≫ ((P.fermionLabels ε hfree).obj (c, false) ◁ ε.hom) ≫
        (ρ_ ((P.fermionLabels ε hfree).obj (c, false))).hom :=
  rfl

include hε in
/-- The dual move of the fermion is unitary. -/
theorem fermionDualMove_unitary (c : FermionPairs P ε) :
    d.adjoint (P.fermionDualMove ε hfree c).hom = (P.fermionDualMove ε hfree c).inv := by
  have hb : d.adjoint (P.fermionBaseMove ε hfree (c, false)).inv = (P.fermionBaseMove ε hfree (c, false)).hom := by
    rw [← P.fermionBaseMove_unitary ε hfree (c, false), d.adjoint_adjoint]
  simp only [fermionDualMove, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, d.adjoint_comp, d.adjoint_whiskerRight,
    d.adjoint_whiskerLeft, d.adjoint_associator, d.adjoint_rightUnitor, hb, hε, Category.assoc]

/-- **The moves of the labels by the fermion**: the unitary of `b ⊗ f` with its label on the first label of each
pair, and the move of the second label forced by `ε`. -/
def fermionShift : ∀ ℓ : FermionPairs P ε × Bool,
    (P.fermionLabels ε hfree).obj ℓ ⊗ f ≅ (P.fermionLabels ε hfree).obj (flipLabel ℓ)
  | (c, false) => P.fermionBaseMove ε hfree (c, false)
  | (c, true) => P.fermionDualMove ε hfree c

include hε in
/-- The shift of a fermion pair is unitary. -/
theorem fermionShift_unitary (ℓ : FermionPairs P ε × Bool) :
    d.adjoint (P.fermionShift ε hfree ℓ).hom = (P.fermionShift ε hfree ℓ).inv := by
  obtain ⟨c, s⟩ := ℓ
  cases s
  · exact P.fermionBaseMove_unitary ε hfree (c, false)
  · exact P.fermionDualMove_unitary ε hε hfree c

/-- The two shifts at the even label compose to the square of the fermion. -/
theorem fermionShift_square_false (c : FermionPairs P ε) :
    ((P.fermionBaseMove ε hfree (c, false)).hom ▷ f) ≫ (P.fermionDualMove ε hfree c).hom =
      (α_ _ f f).hom ≫ (_ ◁ ε.hom) ≫ (ρ_ _).hom := by
  rw [fermionDualMove_hom, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

include hκ in
/-- The two shifts at the odd label compose to the square of the fermion. -/
theorem fermionShift_square_true (c : FermionPairs P ε) :
    ((P.fermionDualMove ε hfree c).hom ▷ f) ≫ (P.fermionBaseMove ε hfree (c, false)).hom =
      (α_ ((P.fermionLabels ε hfree).obj (flipLabel (c, false))) f f).hom ≫ (_ ◁ ε.hom) ≫ (ρ_ _).hom := by
  set X := (P.fermionLabels ε hfree).obj (c, false)
  set v := P.fermionBaseMove ε hfree (c, false)
  have coh : ((α_ X f f).hom ▷ f) ≫ ((X ◁ ε.hom) ▷ f) ≫ ((ρ_ X).hom ▷ f) =
      (α_ (X ⊗ f) f f).hom ≫ ((X ⊗ f) ◁ ε.hom) ≫ (ρ_ (X ⊗ f)).hom := by
    calc _ = 𝟙 _ ⊗≫ (X ◁ ((ε.hom ▷ f) ≫ (λ_ f).hom)) := by monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ ((α_ f f f).hom ≫ (f ◁ ε.hom) ≫ (ρ_ f).hom)) := by rw [hκ]
      _ = _ := by monoidal
  rw [fermionDualMove_hom, ← cancel_epi ((v.hom ▷ f) ▷ f)]
  simp only [comp_whiskerRight, Category.assoc]
  rw [← comp_whiskerRight_assoc (v.hom ▷ f) (v.inv ▷ f), ← comp_whiskerRight v.hom v.inv, Iso.hom_inv_id,
    id_whiskerRight, id_whiskerRight, Category.id_comp, reassoc_of% coh, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, rightUnitor_naturality]

include hε hκ in
/-- **The moves of the labels by a fermion that moves every label** (Lemma 17.16). -/
def fermionMove : FermionMove (P.fermionLabels ε hfree) f ε where
  w := P.fermionShift ε hfree
  unitary := P.fermionShift_unitary ε hε hfree
  square_false c := P.fermionShift_square_false ε hfree c
  square_true c := P.fermionShift_square_true ε hκ hfree c

end PointedLabels

end Split

end SymPlGH.Evaluation.Symmetric
