module

public import SymPlGH.Decision.Spaces.Pair.NaturalCategory
public import SymPlGH.Decision.Spaces.Pair.EnvelopeSums
public import SymPlGH.Core.Matrix.MatrixEnvelopeRoutes

/-!
# Detectors of the matrix envelope

See Section 44.

A detector `X` of a `ℂ`-linear monoidal dagger category `C` is a detector of the matrix envelope
`Mat_ C` (`DetectorPassage.envelope`): its object is the one-summand object of `X`, and its passage
through a formal sum `⊕ T_i` is the passage of `X` through each summand `T_i`, at the exchanged pair
of summand addresses. Statements about the envelope reduce to the blocks:

* an arrow of the envelope satisfies the naturality equation for `X` when each of its blocks does
  (`DetectorPassage.envelope_natural_of_entries`); so do routes, one-summand arrows and the passages
  of a second detector whose passages satisfy the naturality equation (`envelope_natural_route`,
  `envelope_natural_map`, `envelope_pass_natural`);
* the double passage of two detectors cut by arrows of `C` is computed in `C`
  (`envelope_pass_symm`);
* the inclusions of the formal sums satisfy the naturality equation for every detector (`envelopeDetectors_sums`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Tensor.Symmetry
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

private theorem associator_inv_route (X Y Z : Mat_ C) :
    (α_ X Y Z).inv = route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
      (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
        (fun i => (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) := by
  change route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
    (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
      (fun i => 𝟙 _ ≫ (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) = _
  apply congrArg _
  funext i
  exact Category.id_comp _

private theorem route_congr' {X Y : Mat_ C} (e r : X.ι ≃ Y.ι)
    (g : ∀ i, X.X i ⟶ Y.X (e i)) (h : ∀ i, X.X i ⟶ Y.X (r i))
    (addresses : e = r) (entries : ∀ i, HEq (g i) (h i)) : route e g = route r h := by
  subst r
  exact congrArg (route e) (funext fun i => eq_of_heq (entries i))

/-- The adjoint of a one-summand arrow is the one-summand arrow of its adjoint. -/
theorem embedding_map_adjoint {A B : C} (a : A ⟶ B) :
    (Envelope.monoidalDagger d).adjoint ((E).map a) = (E).map (d.adjoint a) := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  rfl

/-- A one-summand arrow is a route. -/
theorem embedding_map_route {A B : C} (a : A ⟶ B) :
    (E).map a = route (X := (E).obj A) (Y := (E).obj B) (Equiv.refl _) (fun _ => a) := by
  apply Mat_.hom_ext
  rintro ⟨⟩ ⟨⟩
  exact (route_apply (X := (E).obj A) (Y := (E).obj B) (Equiv.refl _) (fun _ => a) PUnit.unit).symm

namespace DetectorPassage

variable (X : DetectorPassage d)

/-- The passage of a detector through an object, as an isomorphism. -/
def passIso (T : C) : X.obj ⊗ T ≅ T ⊗ X.obj where
  hom := X.pass T
  inv := d.adjoint (X.pass T)
  hom_inv_id := X.unitary' T
  inv_hom_id := X.unitary T

/-- The passage of a detector through an object of the envelope: its passage through each summand,
at the exchanged summand addresses. -/
def envPassIso (U : Mat_ C) : (E).obj X.obj ⊗ U ≅ U ⊗ (E).obj X.obj :=
  routeIso (Equiv.prodComm Unit U.ι) (fun i => X.passIso (U.X i.2))

/-- The envelope passage through a tensor is the passages through each factor between associators. -/
theorem envPassIso_tensor (U V : Mat_ C) :
    (X.envPassIso (U ⊗ V)).hom =
      (α_ ((E).obj X.obj) U V).inv ≫ ((X.envPassIso U).hom ▷ V) ≫
      (α_ U ((E).obj X.obj) V).hom ≫ (U ◁ (X.envPassIso V).hom) ≫
        (α_ U V ((E).obj X.obj)).inv := by
  rw [associator_inv_route, associator_inv_route]
  change route (X := (E).obj X.obj ⊗ (U ⊗ V)) (Y := (U ⊗ V) ⊗ (E).obj X.obj)
      (Equiv.prodComm Unit (U.ι × V.ι)) (fun i => X.pass (U.X i.2.1 ⊗ V.X i.2.2)) =
    _ ≫ MatrixEnvelope.tensorHom (route (X := (E).obj X.obj ⊗ U) (Y := U ⊗ (E).obj X.obj)
      (Equiv.prodComm Unit U.ι) fun i => X.pass (U.X i.2)) (𝟙 V) ≫
    route (X := (U ⊗ (E).obj X.obj) ⊗ V) (Y := U ⊗ ((E).obj X.obj ⊗ V))
      (Equiv.prodAssoc U.ι Unit V.ι) (fun i => (α_ (U.X i.1.1) X.obj (V.X i.2)).hom) ≫
    MatrixEnvelope.tensorHom (𝟙 U) (route (X := (E).obj X.obj ⊗ V) (Y := V ⊗ (E).obj X.obj)
      (Equiv.prodComm Unit V.ι) fun i => X.pass (V.X i.2)) ≫ _
  rw [← route_refl U, ← route_refl V, tensorHom_route, tensorHom_route]
  simp only [route_trans]
  apply congrArg (route (X := (E).obj X.obj ⊗ (U ⊗ V)) (Y := (U ⊗ V) ⊗ (E).obj X.obj)
    (Equiv.prodComm Unit (U.ι × V.ι)))
  funext i
  obtain ⟨u, v, x⟩ := i
  have t := X.tensor (U.X v) (V.X x)
  rw [← MonoidalCategory.tensorHom_id, ← id_tensorHom] at t
  exact t

/-- The envelope passage through the unit followed by the left unitor is the right unitor. -/
theorem envPassIso_unit_comp :
    (X.envPassIso (𝟙_ (Mat_ C))).hom ≫ (λ_ ((E).obj X.obj)).hom = (ρ_ ((E).obj X.obj)).hom := by
  change route (X := (E).obj X.obj ⊗ 𝟙_ (Mat_ C)) (Y := 𝟙_ (Mat_ C) ⊗ (E).obj X.obj)
      (Equiv.prodComm _ Unit) (fun i => X.pass (𝟙_ C)) ≫
    route (X := 𝟙_ (Mat_ C) ⊗ (E).obj X.obj) (Y := (E).obj X.obj) (Equiv.uniqueProd _ Unit)
      (fun _ => (λ_ X.obj).hom) =
    route (X := (E).obj X.obj ⊗ 𝟙_ (Mat_ C)) (Y := (E).obj X.obj) (Equiv.prodUnique _ Unit)
      (fun _ => (ρ_ X.obj).hom)
  rw [route_trans]
  refine route_congr' _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    change X.pass (𝟙_ C) ≫ (λ_ X.obj).hom = (ρ_ X.obj).hom
    rw [X.unit, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The adjoint of the envelope passage is its inverse. -/
theorem adjoint_envPassIso (U : Mat_ C) :
    (Envelope.monoidalDagger d).adjoint (X.envPassIso U).hom = (X.envPassIso U).inv :=
  Envelope.adjoint_routeIso d _ _ (fun _ => rfl)

/-- **A detector of the matrix envelope**: the one-summand object of a detector, passing every
summand of every formal sum (Section 44). -/
def envelope : DetectorPassage (Envelope.monoidalDagger d) where
  obj := (E).obj X.obj
  pass U := (X.envPassIso U).hom
  tensor U V := X.envPassIso_tensor U V
  unit := by
    rw [← X.envPassIso_unit_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unitary U := by rw [X.adjoint_envPassIso, Iso.inv_hom_id]
  unitary' U := by rw [X.adjoint_envPassIso, Iso.hom_inv_id]

/-- **An arrow of the envelope satisfies the naturality equation when each of its blocks does.** -/
theorem envelope_natural_of_entries {U V : Mat_ C} (F : U ⟶ V) (h : ∀ i j, X.Natural (F i j)) :
    X.envelope.Natural F := by
  unfold DetectorPassage.Natural
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  change (MatrixEnvelope.tensorHom (𝟙 ((E).obj X.obj)) F ≫
      route (X := (E).obj X.obj ⊗ V) (Y := V ⊗ (E).obj X.obj)
      (Equiv.prodComm Unit V.ι) fun k => X.pass (V.X k.2))
      ((), i) ((Equiv.prodComm Unit V.ι) ((), j)) =
    (route (X := (E).obj X.obj ⊗ U) (Y := U ⊗ (E).obj X.obj)
      (Equiv.prodComm Unit U.ι) (fun k => X.pass (U.X k.2)) ≫
      MatrixEnvelope.tensorHom F (𝟙 ((E).obj X.obj))) ((), i) (j, ())
  erw [comp_route, route_comp]
  change ((((𝟙 ((E).obj X.obj)) : Mat_.Hom _ _) () ()) ⊗ₘ F i j) ≫ X.pass (V.X j) =
    X.pass (U.X i) ≫ (F i j ⊗ₘ (((𝟙 ((E).obj X.obj)) : Mat_.Hom _ _) () ()))
  erw [Mat_.id_apply_self, id_tensorHom, MonoidalCategory.tensorHom_id]
  exact h i j

/-- A route satisfies the naturality equation when each of its entries does. -/
theorem envelope_natural_route {U V : Mat_ C} (e : U.ι ≃ V.ι) (g : ∀ i, U.X i ⟶ V.X (e i))
    (h : ∀ i, X.Natural (g i)) : X.envelope.Natural (route e g) := by
  apply X.envelope_natural_of_entries
  intro i j
  by_cases same : e i = j
  · subst j
    rw [route_apply]
    exact h i
  · rw [route_apply_other e g i j same]
    exact DetectorPassage.natural_zero

/-- A one-summand arrow satisfies the naturality equation in the envelope when it does in `C`. -/
theorem envelope_natural_map {A B : C} (g : A ⟶ B) (h : X.Natural g) :
    X.envelope.Natural ((E).map g) :=
  X.envelope_natural_of_entries _ (fun i j => by cases i; cases j; exact h)

/-- The passages of a detector satisfy the naturality equation for a second detector in the envelope when they do
in `C`. -/
theorem envelope_pass_natural (Y : DetectorPassage d) (h : ∀ T : C, X.Natural (Y.pass T))
    (U : Mat_ C) : X.envelope.Natural (Y.envelope.pass U) :=
  X.envelope_natural_route _ _ (fun i => h (U.X i.2))

/-- An endomorphism of the object of a detector commuting with its passages in `C` commutes with
its passages in the envelope. -/
theorem envelope_pass_comm {a : X.obj ⟶ X.obj} (h : ∀ T : C, a ▷ T ≫ X.pass T = X.pass T ≫ T ◁ a)
    (U : Mat_ C) : (E).map a ▷ U ≫ X.envelope.pass U = X.envelope.pass U ≫ U ◁ (E).map a := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  change (MatrixEnvelope.tensorHom ((E).map a) (𝟙 U) ≫ route (X := (E).obj X.obj ⊗ U)
      (Y := U ⊗ (E).obj X.obj) (Equiv.prodComm Unit U.ι) fun k => X.pass (U.X k.2))
      ((), i) ((Equiv.prodComm Unit U.ι) ((), j)) =
    (route (X := (E).obj X.obj ⊗ U) (Y := U ⊗ (E).obj X.obj)
       (Equiv.prodComm Unit U.ι) (fun k => X.pass (U.X k.2)) ≫
      MatrixEnvelope.tensorHom (𝟙 U) ((E).map a)) ((), i) (j, ())
  erw [comp_route, route_comp]
  change (a ⊗ₘ ((𝟙 U : Mat_.Hom U U) i j)) ≫ X.pass (U.X j) =
    X.pass (U.X i) ≫ (((𝟙 U : Mat_.Hom U U) i j) ⊗ₘ a)
  by_cases hij : i = j
  · subst j
    erw [Mat_.id_apply_self, MonoidalCategory.tensorHom_id, id_tensorHom]
    exact h (U.X i)
  · erw [Mat_.id_apply_of_ne U i j hij, MonoidalPreadditive.tensor_zero,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]

/-- **The double passage of two detectors of the envelope, cut by arrows of `C`**, from `C`. -/
theorem envelope_pass_symm (Y : DetectorPassage d) {a : X.obj ⟶ X.obj} {b : Y.obj ⟶ Y.obj}
    (h : (a ⊗ₘ b) ≫ X.pass Y.obj ≫ Y.pass X.obj = a ⊗ₘ b) :
    ((E).map a ⊗ₘ (E).map b) ≫ X.envelope.pass Y.envelope.obj ≫ Y.envelope.pass X.envelope.obj =
      (E).map a ⊗ₘ (E).map b := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  change (MatrixEnvelope.tensorHom ((E).map a) ((E).map b) ≫
      (route (X := (E).obj X.obj ⊗ (E).obj Y.obj) (Y := (E).obj Y.obj ⊗ (E).obj X.obj)
        (Equiv.prodComm Unit Unit) (fun _ => X.pass Y.obj) ≫
      route (X := (E).obj Y.obj ⊗ (E).obj X.obj) (Y := (E).obj X.obj ⊗ (E).obj Y.obj)
        (Equiv.prodComm Unit Unit) (fun _ => Y.pass X.obj))) ((), ()) ((), ()) = a ⊗ₘ b
  rw [route_trans]
  change (MatrixEnvelope.tensorHom ((E).map a) ((E).map b) ≫
      route (X := (E).obj X.obj ⊗ (E).obj Y.obj) (Y := (E).obj X.obj ⊗ (E).obj Y.obj)
        ((Equiv.prodComm Unit Unit).trans (Equiv.prodComm Unit Unit))
        (fun _ => X.pass Y.obj ≫ Y.pass X.obj)) ((), ())
        (((Equiv.prodComm Unit Unit).trans (Equiv.prodComm Unit Unit)) ((), ())) = a ⊗ₘ b
  erw [comp_route]
  change (a ⊗ₘ b) ≫ X.pass Y.obj ≫ Y.pass X.obj = a ⊗ₘ b
  exact h

/-- The inclusions of the formal sums satisfy the naturality equation for every detector. -/
theorem envelope_sumIncl_natural {n : ℕ} (A : Fin n → Mat_ C) (j : Fin n) :
    X.envelope.Natural (Envelope.envSumIncl A j) := by
  apply X.envelope_natural_of_entries
  intro i k
  unfold Envelope.envSumIncl
  split_ifs with h
  · subst h; simpa using DetectorPassage.natural_id (X := X) _
  · exact DetectorPassage.natural_zero

end DetectorPassage

/-- **Orthogonal sums of the envelope whose inclusions satisfy the detector naturality condition**
for every detector of a
family (Section 44). -/
theorem envelopeDetectors_sums {Ξ : Type} (Xs : Ξ → DetectorPassage d) (n : ℕ) (A : Fin n → Mat_ C) :
    ∃ (X : Mat_ C) (O : OrthDecomp (Envelope.monoidalDagger d) X n A),
      ∀ j x, (Xs x).envelope.Natural (O.ι j) :=
  ⟨Envelope.envSumObj A, Envelope.envSumDecomp (d := d) A,
    fun j x => (Xs x).envelope_sumIncl_natural A j⟩

end SymPlGH.Decision.Spaces.Pair
