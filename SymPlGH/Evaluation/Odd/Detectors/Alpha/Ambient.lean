module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Words
public import SymPlGH.Evaluation.Odd.Detectors.Bridge
public import SymPlGH.Decision.Spaces.Pair.EnvelopeSums

/-!
# The detectors carried by words over an alphabet (Section 44)

Section 44 (each detector `X` has its passage `r^X_T : X T -> T X` through every product `T` of `W` and `W^v`,
the empty product included; orthogonal sums of the ambient, whose sums and ranges are formal; the passage of a
detector through a letter is intertwined by every detector, and by cabling this holds on products).

A detector carried by a word `w` with passages through the letters passes every summand of every object
of `AAmbient f` by the cabled passage of its word, at the exchanged pair of summand addresses
(`aDetector`): a `DetectorPassage` of the ambient. Statements about the ambient reduce to the words, and
statements about words to the letters:

* `aDetector_natural_of_entries`: a map of the ambient satisfies the naturality equation when each of its blocks does;
* `aWordPass_natural_of_letters`: the passage of one detector through every word is natural for a second
  detector when its passages through the letters are;
* `aAmbient_symm`: the double passage of two detectors, from their words;
* `aAmbient_sums`: orthogonal sums whose inclusions satisfy the naturality equation for every detector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.MatrixEnvelope
  SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Tensor.Symmetry
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {L : Type} {f : L → C} {d : MonoidalDagger C}

local notation "E" => Mat_.embedding (AWords f)

/-- The cabled passage of the word `w` through the word `v`, as an isomorphism of words. -/
def aWordPassIso {w : AWords f} (p : ALetters d f (aread f w)) (v : AWords f) : w ⊗ v ≅ v ⊗ w where
  hom := InducedCategory.homMk (p.word v).map
  inv := InducedCategory.homMk (d.adjoint (p.word v).map)
  hom_inv_id := by ext; exact (p.word v).unitary_left
  inv_hom_id := by ext; exact (p.word v).unitary_right

/-- The passage of a word detector through `A ⊗ B`, from the passages through `A` and `B`. -/
theorem aWordPassIso_tensor {w : AWords f} (p : ALetters d f (aread f w)) (A B : AWords f) :
    (aWordPassIso p (A ⊗ B)).hom = (α_ w A B).inv ≫ ((aWordPassIso p A).hom ▷ B) ≫
      (α_ A w B).hom ≫ (A ◁ (aWordPassIso p B).hom) ≫ (α_ A B w).inv := by
  ext; rfl

/-- The passage isomorphisms of a word detector are unitary. -/
theorem aWordPassIso_adjoint {w : AWords f} (p : ALetters d f (aread f w)) (v : AWords f) :
    (AWords.dagger d f).adjoint (aWordPassIso p v).hom = (aWordPassIso p v).inv := rfl

private theorem associator_inv_route' (X Y Z : AAmbient f) :
    (α_ X Y Z).inv = route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
      (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
        (fun i => (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) := by
  change route (X := X ⊗ (Y ⊗ Z)) (Y := (X ⊗ Y) ⊗ Z)
    (Equiv.prodAssoc X.ι Y.ι Z.ι).symm
      (fun i => 𝟙 _ ≫ (α_ (X.X i.1) (Y.X i.2.1) (Z.X i.2.2)).inv) = _
  apply congrArg _
  funext i
  exact Category.id_comp _

/-- The passage of a detector through an object of the ambient. -/
def aAmbientPassIso {w : AWords f} (p : ALetters d f (aread f w)) (U : AAmbient f) :
    (E).obj w ⊗ U ≅ U ⊗ (E).obj w :=
  routeIso (Equiv.prodComm Unit U.ι) (fun i => aWordPassIso p (U.X i.2))

/-- The ambient passage of a word detector through `U ⊗ V` is the composite of the passages through
    `U` and through `V`, with associators. -/
theorem aAmbientPassIso_tensor {w : AWords f} (p : ALetters d f (aread f w)) (U V : AAmbient f) :
    (aAmbientPassIso p (U ⊗ V)).hom =
      (α_ ((E).obj w) U V).inv ≫ ((aAmbientPassIso p U).hom ▷ V) ≫
      (α_ U ((E).obj w) V).hom ≫ (U ◁ (aAmbientPassIso p V).hom) ≫
        (α_ U V ((E).obj w)).inv := by
  rw [associator_inv_route', associator_inv_route']
  change route (X := (E).obj w ⊗ (U ⊗ V)) (Y := (U ⊗ V) ⊗ (E).obj w)
      (Equiv.prodComm Unit (U.ι × V.ι)) (fun i => (aWordPassIso p (U.X i.2.1 ⊗ V.X i.2.2)).hom) =
    _ ≫ MatrixEnvelope.tensorHom (route (X := (E).obj w ⊗ U) (Y := U ⊗ (E).obj w)
      (Equiv.prodComm Unit U.ι) fun i => (aWordPassIso p (U.X i.2)).hom) (𝟙 V) ≫
    route (X := (U ⊗ (E).obj w) ⊗ V) (Y := U ⊗ ((E).obj w ⊗ V))
      (Equiv.prodAssoc U.ι Unit V.ι) (fun i => (α_ (U.X i.1.1) w (V.X i.2)).hom) ≫
    MatrixEnvelope.tensorHom (𝟙 U) (route (X := (E).obj w ⊗ V) (Y := V ⊗ (E).obj w)
      (Equiv.prodComm Unit V.ι) fun i => (aWordPassIso p (V.X i.2)).hom) ≫ _
  rw [← route_refl U, ← route_refl V, tensorHom_route, tensorHom_route]
  simp only [route_trans]
  apply congrArg (route (X := (E).obj w ⊗ (U ⊗ V)) (Y := (U ⊗ V) ⊗ (E).obj w)
    (Equiv.prodComm Unit (U.ι × V.ι)))
  funext i
  obtain ⟨u, v, x⟩ := i
  have t := aWordPassIso_tensor p (U.X v) (V.X x)
  rw [← MonoidalCategory.tensorHom_id, ← id_tensorHom] at t
  exact t

/-- Routes along equal address maps with heterogeneously equal entries are equal. -/
theorem aRoute_congr {X Y : AAmbient f} (e r : X.ι ≃ Y.ι)
    (g : ∀ i, X.X i ⟶ Y.X (e i)) (h : ∀ i, X.X i ⟶ Y.X (r i))
    (addresses : e = r) (entries : ∀ i, HEq (g i) (h i)) : route e g = route r h := by
  subst r
  exact congrArg (route e) (funext fun i => eq_of_heq (entries i))

/-- The ambient passage through the unit followed by the left unitor is the right unitor. -/
theorem aAmbientPassIso_unit_comp {w : AWords f} (p : ALetters d f (aread f w)) :
    (aAmbientPassIso p (𝟙_ (AAmbient f))).hom ≫ (λ_ ((E).obj w)).hom = (ρ_ ((E).obj w)).hom := by
  change route (X := (E).obj w ⊗ 𝟙_ (AAmbient f)) (Y := 𝟙_ (AAmbient f) ⊗ (E).obj w)
      (Equiv.prodComm _ Unit) (fun i => (aWordPassIso p FreeMonoidalCategory.unit).hom) ≫
    route (X := 𝟙_ (AAmbient f) ⊗ (E).obj w) (Y := (E).obj w) (Equiv.uniqueProd _ Unit)
      (fun _ => (λ_ w).hom) =
    route (X := (E).obj w ⊗ 𝟙_ (AAmbient f)) (Y := (E).obj w) (Equiv.prodUnique _ Unit)
      (fun _ => (ρ_ w).hom)
  rw [route_trans]
  refine aRoute_congr _ _ _ _ ?_ ?_
  · apply Equiv.ext
    rintro ⟨⟨⟩, ⟨⟩⟩
    rfl
  · rintro ⟨⟨⟩, ⟨⟩⟩
    apply heq_of_eq
    ext
    change ((ρ_ (aread f w)).hom ≫ (λ_ (aread f w)).inv) ≫ (λ_ (aread f w)).hom = (ρ_ (aread f w)).hom
    simp

/-- **The detector carried by a word** with its passages through the letters. -/
def aDetector {w : AWords f} (p : ALetters d f (aread f w)) : DetectorPassage (aAmbientDagger d f) where
  obj := (E).obj w
  pass U := (aAmbientPassIso p U).hom
  tensor U V := aAmbientPassIso_tensor p U V
  unit := by
    rw [← aAmbientPassIso_unit_comp p, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unitary U := by
    have h : (aAmbientDagger d f).adjoint (aAmbientPassIso p U).hom = (aAmbientPassIso p U).inv :=
      Envelope.adjoint_routeIso (AWords.dagger d f) _ _ (fun i => aWordPassIso_adjoint p _)
    rw [h, Iso.inv_hom_id]
  unitary' U := by
    have h : (aAmbientDagger d f).adjoint (aAmbientPassIso p U).hom = (aAmbientPassIso p U).inv :=
      Envelope.adjoint_routeIso (AWords.dagger d f) _ _ (fun i => aWordPassIso_adjoint p _)
    rw [h, Iso.hom_inv_id]

/-- The passage of a word through every word, as a detector of the category of words. -/
def aWordDetector {w : AWords f} (p : ALetters d f (aread f w)) : DetectorPassage (AWords.dagger d f) where
  obj := w
  pass v := (aWordPassIso p v).hom
  tensor A B := aWordPassIso_tensor p A B
  unit := by ext; rfl
  unitary v := by ext; exact (p.word v).unitary_right
  unitary' v := by ext; exact (p.word v).unitary_left

/-- The detector of a word is natural for an ambient map whose entries it is natural for. -/
theorem aDetector_natural_of_entries {w : AWords f} (q : ALetters d f (aread f w))
    {U V : AAmbient f} (F : U ⟶ V) (h : ∀ i j, (aWordDetector q).Natural (F i j)) :
    (aDetector q).Natural F := by
  unfold DetectorPassage.Natural
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, i⟩ ⟨j, ⟨⟩⟩
  change (MatrixEnvelope.tensorHom (𝟙 ((E).obj w)) F ≫
      route (X := (E).obj w ⊗ V) (Y := V ⊗ (E).obj w)
      (Equiv.prodComm Unit V.ι) fun k => (aWordPassIso q (V.X k.2)).hom)
      ((), i) ((Equiv.prodComm Unit V.ι) ((), j)) =
    (route (X := (E).obj w ⊗ U) (Y := U ⊗ (E).obj w)
      (Equiv.prodComm Unit U.ι) (fun k => (aWordPassIso q (U.X k.2)).hom) ≫
      MatrixEnvelope.tensorHom F (𝟙 ((E).obj w))) ((), i) (j, ())
  erw [comp_route, route_comp]
  change ((((𝟙 ((E).obj w)) : Mat_.Hom _ _) () ()) ⊗ₘ F i j) ≫ (aWordPassIso q (V.X j)).hom =
    (aWordPassIso q (U.X i)).hom ≫ (F i j ⊗ₘ (((𝟙 ((E).obj w)) : Mat_.Hom _ _) () ()))
  erw [Mat_.id_apply_self, id_tensorHom, MonoidalCategory.tensorHom_id]
  exact h i j

/-- The detector of a word is natural for every route of maps it is natural for. -/
theorem aNatural_route {w : AWords f} (q : ALetters d f (aread f w)) {U V : AAmbient f}
    (e : U.ι ≃ V.ι) (g : ∀ i, U.X i ⟶ V.X (e i)) (h : ∀ i, (aWordDetector q).Natural (g i)) :
    (aDetector q).Natural (route e g) := by
  apply aDetector_natural_of_entries
  intro i j
  by_cases same : e i = j
  · subst j
    rw [route_apply]
    exact h i
  · rw [route_apply_other e g i j same]
    exact DetectorPassage.natural_zero

/-- A map of words satisfies the naturality equation in the ambient when it does on the words. -/
theorem aAmbient_natural {w' : AWords f} (q : ALetters d f (aread f w')) {A B : AWords f}
    (g : A ⟶ B) (h : (aWordDetector q).Natural g) : (aDetector q).Natural ((E).map g) :=
  aDetector_natural_of_entries q _ (fun i j => by cases i; cases j; exact h)

/-- **(Section 44) on words**: the passage of one detector through every word is natural for a second
detector when its passages through the letters are. -/
theorem aWordPass_natural_of_letters {w w' : AWords f} (p : ALetters d f (aread f w))
    (q : ALetters d f (aread f w'))
    (letters : ∀ l, (aWordDetector q).Natural (aWordPassIso p (.of l)).hom) :
    ∀ v, (aWordDetector q).Natural (aWordPassIso p v).hom
  | .of l => letters l
  | .unit => by
      have e : (aWordPassIso p FreeMonoidalCategory.unit).hom = (ρ_ w).hom ≫ (λ_ w).inv := by
        ext; rfl
      rw [e]
      refine DetectorPassage.natural_comp (DetectorPassage.natural_rightUnitor _) ?_
      have := DetectorPassage.natural_adjoint (X := aWordDetector q)
        (DetectorPassage.natural_leftUnitor (X := aWordDetector q) w)
      rwa [(AWords.dagger d f).adjoint_leftUnitor] at this
  | .tensor A B => by
      erw [aWordPassIso_tensor p A B]
      refine DetectorPassage.natural_comp ?_ (DetectorPassage.natural_comp
        (DetectorPassage.natural_whiskerRight (aWordPass_natural_of_letters p q letters A) _)
        (DetectorPassage.natural_comp (DetectorPassage.natural_associator _ _ _)
          (DetectorPassage.natural_comp
            (DetectorPassage.natural_whiskerLeft _ (aWordPass_natural_of_letters p q letters B))
            ?_)))
      · have := DetectorPassage.natural_adjoint (X := aWordDetector q)
          (DetectorPassage.natural_associator (X := aWordDetector q) w A B)
        rwa [(AWords.dagger d f).adjoint_associator] at this
      · have := DetectorPassage.natural_adjoint (X := aWordDetector q)
          (DetectorPassage.natural_associator (X := aWordDetector q) A B w)
        rwa [(AWords.dagger d f).adjoint_associator] at this

/-- The passage of one detector through every object of the ambient is natural for a second detector
when its passages through the letters are. -/
theorem aPass_natural_of_letters {w w' : AWords f} (p : ALetters d f (aread f w))
    (q : ALetters d f (aread f w'))
    (letters : ∀ l, (aWordDetector q).Natural (aWordPassIso p (.of l)).hom) (T : AAmbient f) :
    (aDetector q).Natural ((aDetector p).pass T) :=
  aNatural_route q _ _ (fun i => aWordPass_natural_of_letters p q letters (T.X i.2))

/-- The double passage of two detectors in the ambient, from their words. -/
theorem aAmbient_symm {w w' : AWords f} (p : ALetters d f (aread f w))
    (q : ALetters d f (aread f w'))
    (h : (aWordPassIso p w').hom ≫ (aWordPassIso q w).hom = 𝟙 _) :
    (aDetector p).pass (aDetector q).obj ≫ (aDetector q).pass (aDetector p).obj = 𝟙 _ := by
  apply Mat_.hom_ext
  rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
  change (route (X := (E).obj w ⊗ (E).obj w') (Y := (E).obj w' ⊗ (E).obj w)
        (Equiv.prodComm Unit Unit) (fun k => (aWordPassIso p w').hom) ≫
      route (X := (E).obj w' ⊗ (E).obj w) (Y := (E).obj w ⊗ (E).obj w')
        (Equiv.prodComm Unit Unit) (fun k => (aWordPassIso q w).hom)) ((), ()) ((), ()) =
    (𝟙 ((E).obj w ⊗ (E).obj w') : Mat_.Hom _ _) ((), ()) ((), ())
  rw [route_trans]
  erw [Mat_.id_apply_self]
  exact (route_apply (X := (E).obj w ⊗ (E).obj w') (Y := (E).obj w ⊗ (E).obj w')
    ((Equiv.prodComm Unit Unit).trans (Equiv.prodComm Unit Unit))
    (fun k => (aWordPassIso p w').hom ≫ (aWordPassIso q w).hom) ((), ())).trans h

/-! ### Orthogonal sums -/

/-- The inclusions of the sums satisfy the naturality equation for every detector carried by a word. -/
theorem aSumIncl_natural {n : ℕ} (A : Fin n → AAmbient f) (j : Fin n) {w : AWords f}
    (q : ALetters d f (aread f w)) : (aDetector q).Natural (Envelope.envSumIncl A j) := by
  apply aDetector_natural_of_entries
  intro i k
  unfold Envelope.envSumIncl
  split_ifs with h
  · subst h; simpa using DetectorPassage.natural_id (X := aWordDetector q) _
  · exact DetectorPassage.natural_zero

/-- **Sums and ranges are formal** (Section 44): the `sums` obligation for detectors
carried by words. -/
theorem aAmbient_sums {Ξ : Type} (w : Ξ → AWords f) (p : ∀ x, ALetters d f (aread f (w x)))
    (n : ℕ) (A : Fin n → AAmbient f) :
    ∃ (X : AAmbient f) (O : OrthDecomp (aAmbientDagger d f) X n A),
      ∀ j x, (aDetector (p x)).Natural (O.ι j) :=
  ⟨Envelope.envSumObj A, Envelope.envSumDecomp (d := AWords.dagger d f) A,
    fun j x => aSumIncl_natural A j (p x)⟩

end SymPlGH.Evaluation.Odd.Detectors.Alpha
