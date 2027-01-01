module

public import SymPlGH.Evaluation.Symmetric.FermionNeutralFrame

/-!
# The passage of the odd neutral coefficients with their sign

See Lemmas 17.16 and 17.27: the transparent fermion `f` has its half-braiding `c_(f,-)`, natural for every morphism of
`C_2`, with `c_(f,f) = -1` and a unitary `epsilon : f ⊗ f → 1`, a centre morphism; `F'(c_(f,X)) iota_X(x) = (-1)^|x|
iota'_X(x)`, the sign coming from the passage of the neutral coefficient.

Let a fermion `f` with a unitary square `ε` carry a half-braiding `β` by unitary isomorphisms with `β_(f,f) = -1`,
through which `ε` is a morphism of the centre (`FermionBraiding`). With the moves `w` of the labels by the fermion
from the right, `ℓ_(b,s) := (-1)^s (β ≫ w_(b,s))` is a left action of the fermion on the labels
(`FermionBraiding.leftFermion`): the sign on the second label of each pair makes the left and right actions commute,
since `β_(X ⊗ f) = -(β_X ⊗ I_f)` (`FermionBraiding.tensor_self`), and `ε` contracts the left action twice because it is
a centre morphism.

An odd point `q : f → N` passes a map `c : N ⊗ Y → Y ⊗ N` when `c` moves it past `Y` as the half-braiding moves the
fermion (`GeneratedReading.OddPointPasses`). Then on the fibre over the pairs `c` carries the tensor of the component
of `q` at `b` with a vector `z` to the tensor of `z` with the component of `q` at the right label, with the sign of
the degree of `z` (`GeneratedReading.map_J_oddComp`):
`F(c) J(q_b ⊗ z) = J((-1)^|z| z ⊗ q_e)`. Without the signs the categorical identity holds for any two pairs of moves
that contract through `ε` (`braid_pass`); the sign `(-1)^|z|` is the product of the signs of the left action at the
two labels.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary (flipLabel relTensorVec RegularFermionFibre)
open SymPlGH.Algebra.Super (gradingOp)
open scoped Matrix

universe u v

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q]

/-- **A half-braiding of a fermion compatible with its square** (Lemma 17.16): a half-braiding of `f` by unitary
isomorphisms, equal to `-1` at `f`, for which the square `ε : f ⊗ f ≅ 𝟙` is a morphism of the centre. -/
structure FermionBraiding (d : MonoidalDagger Q) (f : Q) (ε : f ⊗ f ≅ 𝟙_ Q) extends HalfBraiding f where
  /-- The half-braiding is unitary. -/
  unitary : ∀ X, d.adjoint (β X).hom = (β X).inv
  /-- The half-braiding of the fermion with itself is `-1`. -/
  self : (β f).hom = -𝟙 (f ⊗ f)
  /-- The square of the fermion is a morphism of the centre. -/
  centre : ∀ X, (f ◁ (β X).hom) ≫ (α_ f X f).inv ≫ ((β X).hom ▷ f) ≫ (α_ X f f).hom ≫ (X ◁ ε.hom) ≫ (ρ_ X).hom =
    (α_ f f X).inv ≫ (ε.hom ▷ X) ≫ (λ_ X).hom

section Braid

variable {f : Q} (β : HalfBraiding f)

/-- The inverse of a half-braiding is natural. -/
theorem halfBraiding_inv_naturality {X Y : Q} (g : X ⟶ Y) : (β.β X).inv ≫ (f ◁ g) = (g ▷ f) ≫ (β.β Y).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← β.naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The inverse of a half-braiding with a tensor product, against the half-braiding with the first factor. -/
theorem halfBraiding_inv_monoidal (X Y : Q) :
    (β.β (X ⊗ Y)).inv ≫ (α_ f X Y).inv ≫ ((β.β X).hom ▷ Y) =
      (α_ X Y f).hom ≫ (X ◁ (β.β Y).inv) ≫ (α_ X f Y).inv := by
  rw [Iso.inv_comp_eq, β.monoidal]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.hom_inv_id, Category.comp_id]

variable {ε : f ⊗ f ≅ 𝟙_ Q}

/-- **An odd point passes a tensor of moves and a half-braided map** (Lemma 17.16): when `c : W ⊗ Y → Y ⊗ W`
moves `q : f → W` past `Y` as the half-braiding moves `f`, the component of `q` at a label, through the half-braiding
and the move of its partner, followed by `c`, joined with the move of `h`, is `h` joined with the component of `q` at
the right label. The moves of both pairs contract through `ε`. -/
theorem braid_pass {A A' C C' W Y : Q} (wA : A ⊗ f ≅ A') (wA' : A' ⊗ f ≅ A) (wC : C ⊗ f ≅ C')
    (wC' : C' ⊗ f ≅ C) (hA : (wA.hom ▷ f) ≫ wA'.hom = (α_ A f f).hom ≫ (A ◁ ε.hom) ≫ (ρ_ A).hom)
    (hC : (wC.hom ▷ f) ≫ wC'.hom = (α_ C f f).hom ≫ (C ◁ ε.hom) ≫ (ρ_ C).hom) (q : f ⟶ W) (c : W ⊗ Y ⟶ Y ⊗ W)
    (hq : (q ▷ Y) ≫ c = (β.β Y).hom ≫ (Y ◁ q)) (h : A ⟶ Y ⊗ C) :
    (wA'.inv ≫ (β.β A').inv ≫ (q ▷ A')) ≫ (W ◁ (wA.inv ≫ (h ▷ f) ≫ (α_ Y C f).hom ≫ (Y ◁ wC.hom))) ≫
        (α_ W Y C').inv ≫ (c ▷ C') =
      h ≫ (Y ◁ (wC'.inv ≫ (β.β C').inv ≫ (q ▷ C'))) ≫ (α_ Y W C').inv := by
  set m := wA.inv ≫ (h ▷ f) ≫ (α_ Y C f).hom ≫ (Y ◁ wC.hom) with hm
  have tw : wA'.inv ≫ (m ▷ f) ≫ (α_ Y C' f).hom = h ≫ (Y ◁ wC'.inv) := by
    have e := FermionMove.moveHom_twice wA wA' wC wC' hA hC h
    rw [← hm] at e
    conv_rhs => rw [← e]
    simp only [Category.assoc]
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have e1 : (q ▷ A') ≫ (W ◁ m) ≫ (α_ W Y C').inv ≫ (c ▷ C') =
      (f ◁ m) ≫ (α_ f Y C').inv ≫ (((β.β Y).hom ≫ (Y ◁ q)) ▷ C') := by
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight, hq]
  have e2 : (β.β A').inv ≫ (f ◁ m) ≫ (α_ f Y C').inv ≫ (((β.β Y).hom ≫ (Y ◁ q)) ▷ C') =
      (m ▷ f) ≫ (α_ Y C' f).hom ≫ (Y ◁ ((β.β C').inv ≫ (q ▷ C'))) ≫ (α_ Y W C').inv := by
    rw [reassoc_of% (halfBraiding_inv_naturality β m), comp_whiskerRight (β.β Y).hom (Y ◁ q) C',
      reassoc_of% (halfBraiding_inv_monoidal β Y C'),
      ← associator_inv_naturality_middle, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  simp only [Category.assoc]
  rw [e1, e2, reassoc_of% tw, ← MonoidalCategory.whiskerLeft_comp_assoc]

end Braid

namespace FermionBraiding

variable {d : MonoidalDagger Q} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (B : FermionBraiding d f ε)

/-- **The half-braiding with a tensor product with the fermion** is `-1` times the half-braiding with the first
factor (the hexagon and `β_(f,f) = -1`). -/
theorem tensor_self (X : Q) : (B.β (X ⊗ f)).hom = (-1 : ℂ) • ((α_ f X f).inv ≫ ((B.β X).hom ▷ f)) := by
  rw [B.monoidal, B.self, ← neg_one_smul ℂ (𝟙 (f ⊗ f)), MonoidalLinear.whiskerLeft_smul,
    MonoidalCategory.whiskerLeft_id]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

/-- The naturality of the half-braiding at a move, with the sign of `β_(f,f)`. -/
theorem natural_move {X Z : Q} (w : X ⊗ f ⟶ Z) :
    (f ◁ w) ≫ (B.β Z).hom = (-1 : ℂ) • ((α_ f X f).inv ≫ ((B.β X).hom ▷ f) ≫ (w ▷ f)) := by
  rw [B.naturality, B.tensor_self, Linear.smul_comp, Category.assoc]

/-- The sign of the left action at the exponent `s`. -/
def sign (s : Bool) : ℂ := if s then -1 else 1

/-- A sign squares to `1`. -/
theorem sign_mul_self (s : Bool) : sign s * sign s = 1 := by
  cases s <;> norm_num [sign]

/-- Signs are real. -/
theorem star_sign (s : Bool) : (starRingEnd ℂ) (sign s) = sign s := by
  cases s <;> simp [sign]

variable {J₀ : Type} {P : PointedLabels d (J₀ × Bool)} (Mv : FermionMove P f ε)

/-- **The left action of the fermion on a label** through the half-braiding and the move of the label, with the sign
`(-1)^s` at the exponent `s`. -/
def leftIso (ℓ : J₀ × Bool) : f ⊗ P.obj ℓ ≅ P.obj (flipLabel ℓ) where
  hom := sign ℓ.2 • ((B.β (P.obj ℓ)).hom ≫ (Mv.w ℓ).hom)
  inv := sign ℓ.2 • ((Mv.w ℓ).inv ≫ (B.β (P.obj ℓ)).inv)
  hom_inv_id := by
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, sign_mul_self, one_smul, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  inv_hom_id := by
    simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, sign_mul_self, one_smul, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The left isomorphism at an even label is the half-braiding at the label followed by the move. -/
theorem leftIso_false_hom (b : J₀) :
    (B.leftIso Mv (b, false)).hom = (B.β (P.obj (b, false))).hom ≫ (Mv.w (b, false)).hom := by
  simp [leftIso, sign]

/-- The left isomorphism at an odd label is minus the half-braiding at the label followed by the
    move. -/
theorem leftIso_true_hom (b : J₀) :
    (B.leftIso Mv (b, true)).hom = (-1 : ℂ) • ((B.β (P.obj (b, true))).hom ≫ (Mv.w (b, true)).hom) := by
  simp [leftIso, sign]

/-- The inverse left isomorphism at an even label is the inverse move followed by the inverse
    half-braiding. -/
theorem leftIso_false_inv (b : J₀) :
    (B.leftIso Mv (b, false)).inv = (Mv.w (b, false)).inv ≫ (B.β (P.obj (b, false))).inv := by
  simp [leftIso, sign]

/-- The inverse left isomorphism at an odd label is minus the inverse move followed by the inverse
    half-braiding. -/
theorem leftIso_true_inv (b : J₀) :
    (B.leftIso Mv (b, true)).inv = (-1 : ℂ) • ((Mv.w (b, true)).inv ≫ (B.β (P.obj (b, true))).inv) := by
  simp [leftIso, sign]

/-- The left isomorphisms of the fermion are unitary. -/
theorem leftIso_unitary (ℓ : J₀ × Bool) : d.adjoint (B.leftIso Mv ℓ).hom = (B.leftIso Mv ℓ).inv := by
  change d.adjoint (sign ℓ.2 • ((B.β (P.obj ℓ)).hom ≫ (Mv.w ℓ).hom)) = sign ℓ.2 • ((Mv.w ℓ).inv ≫ (B.β (P.obj ℓ)).inv)
  rw [LinearMap.map_smulₛₗ, star_sign, d.adjoint_comp, Mv.unitary, B.unitary]

/-- The left isomorphisms at the even and odd label of a base label commute with the move. -/
theorem leftIso_comm (b : J₀) : (f ◁ (Mv.w (b, true)).hom) ≫ (B.leftIso Mv (b, false)).hom =
    (α_ f (P.obj (b, true)) f).inv ≫ ((B.leftIso Mv (b, true)).hom ▷ f) ≫ (Mv.w (b, false)).hom := by
  rw [leftIso_false_hom, leftIso_true_hom, ← Category.assoc]
  erw [B.natural_move (Mv.w (b, true)).hom]
  rw [MonoidalLinear.smul_whiskerRight, comp_whiskerRight]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]

/-- Applying the left isomorphism twice gives the square of the fermion on the label. -/
theorem leftIso_square (b : J₀) : (f ◁ (B.leftIso Mv (b, false)).hom) ≫ (B.leftIso Mv (b, true)).hom =
    (α_ f f (P.obj (b, false))).inv ≫ (ε.hom ▷ P.obj (b, false)) ≫ (λ_ (P.obj (b, false))).hom := by
  rw [leftIso_false_hom, leftIso_true_hom, MonoidalCategory.whiskerLeft_comp, Linear.comp_smul, Category.assoc,
    ← Category.assoc (f ◁ (Mv.w (b, false)).hom)]
  erw [B.natural_move (Mv.w (b, false)).hom]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, Category.assoc]
  rw [Mv.square_false b, ← B.centre (P.obj (b, false))]
  norm_num

/-- **The left action of the fermion on the labels from the half-braiding** (Lemma 17.16): `ℓ_(b,s) = (-1)^s
(β ≫ w_(b,s))`. -/
def leftFermion : LeftFermion Mv where
  l := B.leftIso Mv
  unitary := B.leftIso_unitary Mv
  comm := B.leftIso_comm Mv
  square := B.leftIso_square Mv

/-- The labels map of the left fermion is given by the left isomorphisms. -/
theorem leftFermion_l (ℓ : J₀ × Bool) : (B.leftFermion Mv).l ℓ = B.leftIso Mv ℓ := rfl

/-- The component of an odd point at the first label of a pair is `-1` times its component through the
half-braiding. -/
theorem oddHom_eq {W : Q} (q : f ⟶ W) (b : J₀) :
    (B.leftFermion Mv).oddHom q b =
      (-1 : ℂ) • ((Mv.w (b, true)).inv ≫ (B.β (P.obj (b, true))).inv ≫ (q ▷ P.obj (b, true))) := by
  rw [LeftFermion.oddHom, leftFermion_l, leftIso_true_inv, Linear.smul_comp, Category.assoc]

end FermionBraiding

namespace GeneratedReading

variable {d : MonoidalDagger Q} {L : Type} {F : Alphabet L} (R : GeneratedReading d F)

/-- **An odd point passes a map with the half-braiding**: the map from `X ⊗ Y` to `Y ⊗ X` moves the point
`q : f → X` past the reading of `Y` as the half-braiding moves the fermion. -/
def OddPointPasses {f : Q} (β : HalfBraiding f) {X Y : Word L} (q : f ⟶ R.w X)
    (c : R.w (.tensor X Y) ⟶ R.w (.tensor Y X)) : Prop :=
  (q ▷ R.w Y) ≫ (R.e X Y).inv ≫ c ≫ (R.e Y X).hom = (β.β (R.w Y)).hom ≫ (R.w Y ◁ q)

variable [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {P : PointedLabels d (J₀ × Bool)} {f : Q} {ε : f ⊗ f ≅ 𝟙_ Q} (Mv : FermionMove P f ε) (B : FermionBraiding d f ε)
  {N Y : Word L} (c : F.homSpan (.tensor N Y) (.tensor Y N)) {q : f ⟶ R.w N}

include B in
/-- **The categorical passage at the first label of a pair to the first label of a pair**: the component of `q` at
`(b, 0)` joined with the move of `h`, followed by the passage, is `h` joined with the component of `q` at `(e, 0)`. -/
theorem oddHom_pass_false (hq : R.OddPointPasses B.toHalfBraiding q (R.G c)) (b e : J₀)
    (h : P.obj (b, false) ⟶ R.w Y ⊗ P.obj (e, false)) :
    (P.joinHom ((B.leftFermion Mv).oddHom q b) (Mv.moveHom h) ≫ ((R.e N Y).inv ▷ P.obj (e, true))) ≫
        (R.G c ▷ P.obj (e, true)) =
      P.joinHom h ((B.leftFermion Mv).oddHom q e) ≫ ((R.e Y N).inv ▷ P.obj (e, true)) := by
  have hq' : (q ▷ R.w Y) ≫ ((R.e N Y).inv ≫ R.G c ≫ (R.e Y N).hom) = (B.β (R.w Y)).hom ≫ (R.w Y ◁ q) := hq
  have core := braid_pass B.toHalfBraiding (Mv.w (b, false)) (Mv.w (b, true)) (Mv.w (e, false)) (Mv.w (e, true))
    (Mv.square_false b) (Mv.square_false e) q _ hq' h
  have ew : ((R.e N Y).inv ▷ P.obj (e, true)) ≫ (R.G c ▷ P.obj (e, true)) =
      (((R.e N Y).inv ≫ R.G c ≫ (R.e Y N).hom) ▷ P.obj (e, true)) ≫ ((R.e Y N).inv ▷ P.obj (e, true)) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [B.oddHom_eq, B.oddHom_eq]
  simp only [PointedLabels.joinHom, FermionMove.moveHom, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Category.assoc, ew]
  congr 1
  simp only [Category.assoc] at core
  exact (reassoc_of% core) _

include B in
/-- **The categorical passage at the first label of a pair to the second label of a pair**, with the sign `-1`:
the component of `q` at `(b, 0)` joined with the move of `h`, followed by the passage, is `-h` joined with the move
of the component of `q` at `(e, 0)`. -/
theorem oddHom_pass_true (hq : R.OddPointPasses B.toHalfBraiding q (R.G c)) (b e : J₀)
    (h : P.obj (b, false) ⟶ R.w Y ⊗ P.obj (e, true)) :
    (P.joinHom ((B.leftFermion Mv).oddHom q b) (Mv.moveHom h) ≫ ((R.e N Y).inv ▷ P.obj (e, false))) ≫
        (R.G c ▷ P.obj (e, false)) =
      P.joinHom ((-1 : ℂ) • h) (Mv.moveHom ((B.leftFermion Mv).oddHom q e)) ≫ ((R.e Y N).inv ▷ P.obj (e, false)) := by
  have hq' : (q ▷ R.w Y) ≫ ((R.e N Y).inv ≫ R.G c ≫ (R.e Y N).hom) = (B.β (R.w Y)).hom ≫ (R.w Y ◁ q) := hq
  have core := braid_pass B.toHalfBraiding (Mv.w (b, false)) (Mv.w (b, true)) (Mv.w (e, true)) (Mv.w (e, false))
    (Mv.square_false b) (Mv.square_true e) q _ hq' h
  have ew : ((R.e N Y).inv ▷ P.obj (e, false)) ≫ (R.G c ▷ P.obj (e, false)) =
      (((R.e N Y).inv ≫ R.G c ≫ (R.e Y N).hom) ▷ P.obj (e, false)) ≫ ((R.e Y N).inv ▷ P.obj (e, false)) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [(B.leftFermion Mv).moveHom_oddHom, B.leftFermion_l, B.leftIso_false_inv, B.oddHom_eq]
  simp only [PointedLabels.joinHom, FermionMove.moveHom, Linear.smul_comp, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Category.assoc, ew]
  congr 1
  simp only [Category.assoc] at core
  exact (reassoc_of% core) _

/-- Moving by an odd exponent applies the move block to each component. -/
theorem moveBy_true_apply (W : Word L) (b e : J₀) (z : (R.fermionFibre Mv).fermionIdx W b e → ℂ) (u : Bool) :
    (fun j => ((R.fermionFibre Mv).moveBy W e (b, true) *ᵥ z) ⟨u, j⟩) =
      fun j => ((R.fermionFibre Mv).moveBlock W e b *ᵥ z) ⟨u, j⟩ := rfl

/-- Moving by an even exponent leaves each component unchanged. -/
theorem moveBy_false_apply (W : Word L) (b e : J₀) (z : (R.fermionFibre Mv).fermionIdx W b e → ℂ) (u : Bool) :
    (fun j => ((R.fermionFibre Mv).moveBy W e (b, false) *ᵥ z) ⟨u, j⟩) = fun j => z ⟨u, j⟩ := by
  simp only [RegularFermionFibre.moveBy, Matrix.one_mulVec]

include B in
/-- **The passage of an odd neutral coefficient through a half-braided map, with its sign**
(Section 17): when the odd point `q` passes `c` with the half-braiding, `c` carries the tensor of the
component of `q` at the label `b` with a vector `z` of the fibre over the pairs at `(b, e)` to the tensor of
`(-1)^|z| z` with the component of `q` at `e`: `F(c) J(q_b ⊗ z) = J(P z ⊗ q_e)`, `P` the parity. -/
theorem map_J_oddComp (hq : R.OddPointPasses B.toHalfBraiding q (R.G c)) (b e : J₀)
    (z : (R.fermionFibre Mv).fermionIdx Y b e → ℂ) :
    (R.fermionFibre Mv).pairFibre.map c b e *ᵥ ((R.fermionFibre Mv).pairFibre.J N Y b e *ᵥ
        relTensorVec b (R.oddComp Mv (B.leftFermion Mv) q b) z) =
      (R.fermionFibre Mv).pairFibre.J Y N b e *ᵥ relTensorVec e
        (gradingOp ((R.fermionFibre Mv).pairPar Y b e) *ᵥ z) (R.oddComp Mv (B.leftFermion Mv) q e) := by
  set h₀ : P.obj (b, false) ⟶ R.w Y ⊗ P.obj (e, false) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P Y (b, false) (e, false)) fun i => z ⟨false, i⟩)
  set h₁ : P.obj (b, false) ⟶ R.w Y ⊗ P.obj (e, true) :=
    ((P.rowState (b, false)).vector _).symm (decode (R.basis P Y (b, false) (e, true)) fun i => z ⟨true, i⟩)
  have hz : z = (R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (R.pcv Mv h₁) := by
    rw [show R.pcv Mv h₀ = fun i => z ⟨false, i⟩ from R.pcv_decode Mv _,
      show R.pcv Mv h₁ = fun i => z ⟨true, i⟩ from R.pcv_decode Mv _]
    exact ((R.fermionFibre Mv).pairMk_parts z).symm
  rw [hz, pairPar_pairMk]
  funext ⟨u, o⟩
  have hL := congrFun ((R.fermionFibre Mv).fermionMap_mulVec c b e ((R.fermionFibre Mv).fermionJ N Y b e *ᵥ
    relTensorVec b (R.oddComp Mv (B.leftFermion Mv) q b) ((R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (R.pcv Mv h₁)))
    u) o
  have hR := congrFun ((R.fermionFibre Mv).fermionJ_mulVec' Y N b e e
    ((R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (-R.pcv Mv h₁)) (R.oddComp Mv (B.leftFermion Mv) q e) u) o
  change ((R.fermionFibre Mv).fermionMap c b e *ᵥ _) ⟨u, o⟩ = ((R.fermionFibre Mv).fermionJ Y N b e *ᵥ _) ⟨u, o⟩
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [(R.fermionFibre Mv).fermionJ_mulVec' N Y b b e]
  cases u
  · simp only [Fintype.sum_bool, moveBy_true_apply, moveBy_false_apply, oddComp,
      RegularFermionFibre.pairMk_false, RegularFermionFibre.pairMk_true, RegularFermionFibre.fun_zero,
      RegularFermionFibre.relTensorVec_zero_left, RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero,
      add_zero, zero_add]
    have hm := funext fun j => (R.fermionFibre Mv).moveBlock_mulVec_false Y e b
      ((R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (R.pcv Mv h₁)) j
    rw [hm, RegularFermionFibre.moveBlock_false']
    simp only [RegularFermionFibre.pairMk_true]
    have key : R.fibreMap P c (b, false) (e, false) *ᵥ (R.fibreJ P N Y (b, false) (e, false) *ᵥ
        relTensorVec (b, true) (R.cv ((B.leftFermion Mv).oddHom q b)) (R.fermionMoveMat Mv Y (b, false) (e, true) *ᵥ
          R.cv h₁)) =
        R.fibreJ P Y N (b, false) (e, false) *ᵥ relTensorVec (e, true) (-R.cv h₁)
          (R.fermionMoveMat Mv N (e, false) (e, true) *ᵥ R.cv ((B.leftFermion Mv).oddHom q e)) := by
      rw [← neg_one_smul ℂ (R.cv h₁), ← cv_smul, moveMat_cv, moveMat_cv, fibreJ_cv, fibreJ_cv, fibreMap_cv,
        R.oddHom_pass_true Mv B c hq b e h₁]
    exact congrFun key o
  · simp only [Fintype.sum_bool, moveBy_true_apply, moveBy_false_apply, oddComp,
      RegularFermionFibre.pairMk_false, RegularFermionFibre.pairMk_true, RegularFermionFibre.fun_zero,
      RegularFermionFibre.relTensorVec_zero_left, RegularFermionFibre.relTensorVec_zero_right, Matrix.mulVec_zero,
      add_zero, zero_add]
    have hm := funext fun j => (R.fermionFibre Mv).moveBlock_mulVec_true Y e b
      ((R.fermionFibre Mv).pairMk (R.pcv Mv h₀) (R.pcv Mv h₁)) j
    rw [hm, RegularFermionFibre.moveBlock_true']
    simp only [RegularFermionFibre.pairMk_false, RegularFermionFibre.fun_zero, Matrix.mulVec_zero,
      RegularFermionFibre.relTensorVec_zero_right, add_zero, zero_add]
    have key : R.fibreMap P c (b, false) (e, true) *ᵥ (R.fibreJ P N Y (b, false) (e, true) *ᵥ
        relTensorVec (b, true) (R.cv ((B.leftFermion Mv).oddHom q b)) (R.fermionMoveMat Mv Y (b, false) (e, false) *ᵥ
          R.cv h₀)) =
        R.fibreJ P Y N (b, false) (e, true) *ᵥ relTensorVec (e, false) (R.cv h₀)
          (R.cv ((B.leftFermion Mv).oddHom q e)) := by
      rw [moveMat_cv, fibreJ_cv, fibreJ_cv, fibreMap_cv, R.oddHom_pass_false Mv B c hq b e h₀]
    exact congrFun key o

end GeneratedReading

end SymPlGH.Evaluation.Symmetric
