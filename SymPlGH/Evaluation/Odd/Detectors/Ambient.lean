module

public import SymPlGH.Evaluation.Odd.Detectors.WordCategory
public import SymPlGH.Evaluation.Odd.Detectors.EnvelopeDagger
public import SymPlGH.Core.Matrix.MatrixEnvelopeHalfBraiding
public import SymPlGH.Decision.Spaces.Pair.NaturalCategory

/-!
# The ambient of the odd detectors and their passages (Section 44 and Lemma 15.16)

Section 44 (each detector `X` has its passage `r^X_T : X T -> T X` through every product `T` of `W` and `W^v`,
the empty product included; orthogonal sums of the ambient) and Lemma 15.16 (`r_T`, the passage through an
independent product, cabled letter by letter).

The ambient of the detectors at a support pair is `ChainData.Ambient D = Mat_ D.Words`: finite
orthogonal sums of chain words in `W`, `Wᵛ`, `P`, `Q` (the monoidal matrix envelope, with
the dagger `Envelope.monoidalDagger`). A detector carried by a word `w` with passages through the
four letters (`LetterPassages`) passes every summand of every object by the cabled passage of its
word (`wordPassIso`), at the exchanged pair of summand addresses (`detectorPassage`): this is a
`DetectorPassage` of the ambient (multiplicative in the object passed, trivial on the unit,
unitary).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- **The ambient of the detectors**: finite orthogonal sums of chain words. -/
abbrev Ambient := Mat_ D.Words

/-- The dagger of the ambient. -/
def ambientDagger : MonoidalDagger D.Ambient :=
  Envelope.monoidalDagger (Words.monoidalDagger D)

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.MatrixEnvelope SymPlGH.Decision.Spaces.Pair LiftDagger
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

/-- The cabled passage of the word `w` through the word `v`, as an isomorphism of words. -/
def wordPassIso {w : D.Words} (p : LetterPassages D (D.wordRead w)) (v : D.Words) :
    w ⊗ v ≅ v ⊗ w where
  hom := InducedCategory.homMk (p.word v).map
  inv := InducedCategory.homMk (d.adjoint (p.word v).map)
  hom_inv_id := by ext; exact (p.word v).unitary_left
  inv_hom_id := by ext; exact (p.word v).unitary_right

/-- The passage of a word detector through `A ⊗ B` is built from its passages through `A` and `B`. -/
theorem wordPassIso_tensor {w : D.Words} (p : LetterPassages D (D.wordRead w)) (A B : D.Words) :
    (wordPassIso p (A ⊗ B)).hom = (α_ w A B).inv ≫ ((wordPassIso p A).hom ▷ B) ≫
      (α_ A w B).hom ≫ (A ◁ (wordPassIso p B).hom) ≫ (α_ A B w).inv := by
  ext; rfl

/-- The passage isomorphisms of a word detector are unitary. -/
theorem wordPassIso_adjoint {w : D.Words} (p : LetterPassages D (D.wordRead w)) (v : D.Words) :
    (Words.monoidalDagger D).adjoint (wordPassIso p v).hom = (wordPassIso p v).inv := rfl

private theorem associator_inv_route' (X Y Z : D.Ambient) :
    (α_ X Y Z).inv = route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
      (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
        (fun i => (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) := by
  change route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
    (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
      (fun i => 𝟙 _ ≫ (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) = _
  apply congrArg _
  funext i
  exact Category.id_comp _

/-- The passage of a detector through an object of the ambient: the cabled passage at every
summand, at the exchanged addresses. -/
def ambientPassIso {w : D.Words} (p : LetterPassages D (D.wordRead w)) (U : D.Ambient) :
    (Mat_.embedding D.Words).obj w ⊗ U ≅ U ⊗ (Mat_.embedding D.Words).obj w :=
  routeIso (Equiv.prodComm Unit U.ι) (fun i => wordPassIso p (U.X i.2))

/-- The ambient passage of a word detector through `U ⊗ V`. -/
theorem ambientPassIso_tensor {w : D.Words} (p : LetterPassages D (D.wordRead w))
    (U V : D.Ambient) :
    (ambientPassIso p (U ⊗ V)).hom =
      (α_ ((Mat_.embedding D.Words).obj w) U V).inv ≫ ((ambientPassIso p U).hom ▷ V) ≫
      (α_ U ((Mat_.embedding D.Words).obj w) V).hom ≫ (U ◁ (ambientPassIso p V).hom) ≫
        (α_ U V ((Mat_.embedding D.Words).obj w)).inv := by
  rw [associator_inv_route', associator_inv_route']
  change route (X := (Mat_.embedding D.Words).obj w ⊗ (U ⊗ V))
      (Y := (U ⊗ V) ⊗ (Mat_.embedding D.Words).obj w)
      (Equiv.prodComm Unit (U.ι × V.ι)) (fun i => (wordPassIso p (U.X i.2.1 ⊗ V.X i.2.2)).hom) =
    _ ≫ MatrixEnvelope.tensorHom (route (X := (Mat_.embedding D.Words).obj w ⊗ U)
      (Y := U ⊗ (Mat_.embedding D.Words).obj w)
      (Equiv.prodComm Unit U.ι) fun i => (wordPassIso p (U.X i.2)).hom) (𝟙 V) ≫
    route (X := (U ⊗ (Mat_.embedding D.Words).obj w) ⊗ V)
      (Y := U ⊗ ((Mat_.embedding D.Words).obj w ⊗ V))
      (Equiv.prodAssoc U.ι Unit V.ι) (fun i => (α_ (U.X i.1.1) w (V.X i.2)).hom) ≫
    MatrixEnvelope.tensorHom (𝟙 U) (route (X := (Mat_.embedding D.Words).obj w ⊗ V)
      (Y := V ⊗ (Mat_.embedding D.Words).obj w)
      (Equiv.prodComm Unit V.ι) fun i => (wordPassIso p (V.X i.2)).hom) ≫ _
  rw [← route_refl U, ← route_refl V, tensorHom_route, tensorHom_route]
  simp only [route_trans]
  apply congrArg (route (X := (Mat_.embedding D.Words).obj w ⊗ (U ⊗ V))
    (Y := (U ⊗ V) ⊗ (Mat_.embedding D.Words).obj w) (Equiv.prodComm Unit (U.ι × V.ι)))
  funext i
  obtain ⟨u, v, x⟩ := i
  have t := wordPassIso_tensor p (U.X v) (V.X x)
  rw [← MonoidalCategory.tensorHom_id, ← id_tensorHom] at t
  exact t

/-- Routes along equal address maps with heterogeneously equal entries are equal. -/
theorem route_congr {X Y : D.Ambient} (e r : X.ι ≃ Y.ι)
    (f : ∀ i, X.X i ⟶ Y.X (e i)) (g : ∀ i, X.X i ⟶ Y.X (r i))
    (addresses : e = r) (entries : ∀ i, HEq (f i) (g i)) : route e f = route r g := by
  subst r
  exact congrArg (route e) (funext fun i => eq_of_heq (entries i))

/-- The ambient passage through the unit followed by the left unitor is the right unitor. -/
theorem ambientPassIso_unit_comp {w : D.Words} (p : LetterPassages D (D.wordRead w)) :
    (ambientPassIso p (𝟙_ D.Ambient)).hom ≫ (λ_ ((Mat_.embedding D.Words).obj w)).hom =
      (ρ_ ((Mat_.embedding D.Words).obj w)).hom := by
  change route (X := (Mat_.embedding D.Words).obj w ⊗ 𝟙_ D.Ambient)
      (Y := 𝟙_ D.Ambient ⊗ (Mat_.embedding D.Words).obj w) (Equiv.prodComm _ Unit)
      (fun i => (wordPassIso p FreeMonoidalCategory.unit).hom) ≫
    route (X := 𝟙_ D.Ambient ⊗ (Mat_.embedding D.Words).obj w)
      (Y := (Mat_.embedding D.Words).obj w) (Equiv.uniqueProd _ Unit) (fun _ => (λ_ w).hom) =
    route (X := (Mat_.embedding D.Words).obj w ⊗ 𝟙_ D.Ambient)
      (Y := (Mat_.embedding D.Words).obj w) (Equiv.prodUnique _ Unit) (fun _ => (ρ_ w).hom)
  rw [route_trans]
  refine route_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    ext
    change ((ρ_ (D.wordRead w)).hom ≫ (λ_ (D.wordRead w)).inv) ≫ (λ_ (D.wordRead w)).hom =
      (ρ_ (D.wordRead w)).hom
    simp

/-- **The detector carried by a word** with its passages through the letters. -/
def detectorPassage {w : D.Words} (p : LetterPassages D (D.wordRead w)) :
    DetectorPassage D.ambientDagger where
  obj := (Mat_.embedding D.Words).obj w
  pass U := (ambientPassIso p U).hom
  tensor U V := ambientPassIso_tensor p U V
  unit := by
    rw [← ambientPassIso_unit_comp p, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unitary U := by
    have h : (D.ambientDagger).adjoint (ambientPassIso p U).hom = (ambientPassIso p U).inv :=
      Envelope.adjoint_routeIso (Words.monoidalDagger D) _ _ (fun i => wordPassIso_adjoint p _)
    rw [h, Iso.inv_hom_id]
  unitary' U := by
    have h : (D.ambientDagger).adjoint (ambientPassIso p U).hom = (ambientPassIso p U).inv :=
      Envelope.adjoint_routeIso (Words.monoidalDagger D) _ _ (fun i => wordPassIso_adjoint p _)
    rw [h, Iso.hom_inv_id]

end SymPlGH.Evaluation.Odd.Detectors
