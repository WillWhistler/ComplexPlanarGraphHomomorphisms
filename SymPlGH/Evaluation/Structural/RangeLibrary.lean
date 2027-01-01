module

public import SymPlGH.Evaluation.Structural.OpenedFiniteType

/-!
# The library of actual maps of ranges

See Section 17. A matrix is *actual* when it is a multiple of the read of one diagram over the
alphabet (`Alphabet.Actual`). Actual matrices are closed under composition, tensor, adjoint and
the structural matrices. A map of ranges is in the library when its matrix is the idempotent of its
target times an actual matrix; this class is closed under the operations of the ranges, and when the
reads of diagrams have finitely many rays at every boundary (finite raw type) it has finitely many
rays at every boundary. So finite raw type, with the reader, the product of the code, COPY, the cup
and the crossings actual, gives the library of 5.2 (`codeLibraryOfActual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open CategoryTheory MonoidalCategory Idempotents OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {L : Type} (F : Alphabet L)

/-- **An actual matrix**: a multiple of the read of a diagram. -/
def Alphabet.Actual {X Y : Word L} (M : Word.Mat F.dim X Y) : Prop :=
  ∃ (c : ℂ) (d : Diagram F.Gen X Y), M = c • F.read' d

namespace Alphabet

variable {F}

/-- Readings of diagrams are actual. -/
theorem actual_read {X Y : Word L} (d : Diagram F.Gen X Y) : F.Actual (F.read' d) :=
  ⟨1, d, (one_smul _ _).symm⟩

/-- Readings of generators are actual. -/
theorem actual_gen {X Y : Word L} (g : F.Gen X Y) : F.Actual (F.read g) := actual_read (.gen g)

/-- Identities are actual. -/
theorem actual_one (X : Word L) : F.Actual (1 : Word.Mat F.dim X X) := actual_read (.id X)

/-- Actual maps are closed under composition. -/
theorem Actual.comp {X Y Z : Word L} {M : Word.Mat F.dim X Y} {N : Word.Mat F.dim Y Z}
    (hM : F.Actual M) (hN : F.Actual N) : F.Actual (N * M) := by
  obtain ⟨c, d, rfl⟩ := hM
  obtain ⟨c', d', rfl⟩ := hN
  exact ⟨c' * c, .comp d d', by
    simp only [read', Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c c']⟩

/-- Actual maps are closed under tensor products. -/
theorem Actual.tensor {X Y X' Y' : Word L} {M : Word.Mat F.dim X Y} {N : Word.Mat F.dim X' Y'}
    (hM : F.Actual M) (hN : F.Actual N) :
    F.Actual (X := .tensor X X') (Y := .tensor Y Y') (M ⊗ₖ N) := by
  obtain ⟨c, d, rfl⟩ := hM
  obtain ⟨c', d', rfl⟩ := hN
  exact ⟨c * c', .tensor d d', by
    simp only [read', Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, mul_comm c c']⟩

/-- Actual maps are closed under adjoints. -/
theorem Actual.adjoint {X Y : Word L} {M : Word.Mat F.dim X Y} (hM : F.Actual M) :
    F.Actual (X := Y) (Y := X) Mᴴ := by
  obtain ⟨c, d, rfl⟩ := hM
  exact ⟨star c, .adjoint d, by simp only [read', Matrix.conjTranspose_smul]⟩

/-- Actual maps are closed under scalar multiples. -/
theorem Actual.smul {X Y : Word L} {M : Word.Mat F.dim X Y} (a : ℂ) (hM : F.Actual M) :
    F.Actual (a • M) := by
  obtain ⟨c, d, rfl⟩ := hM
  exact ⟨a * c, d, by rw [smul_smul]⟩

/-- Associators are actual. -/
theorem actual_assoc (X Y Z : Word L) :
    F.Actual (X := .tensor (.tensor X Y) Z) (Y := .tensor X (.tensor Y Z))
      (ofEquiv (Equiv.prodAssoc (Word.Index F.dim X) (Word.Index F.dim Y) (Word.Index F.dim Z))) :=
  actual_read (.assoc X Y Z)

/-- Left unitors are actual. -/
theorem actual_unitL (X : Word L) :
    F.Actual (X := .tensor .empty X) (Y := X) (ofEquiv (Equiv.uniqueProd (Word.Index F.dim X) Unit)) :=
  actual_read (.unitL X)

/-- Right unitors are actual. -/
theorem actual_unitR (X : Word L) :
    F.Actual (X := .tensor X .empty) (Y := X) (ofEquiv (Equiv.prodUnique (Word.Index F.dim X) Unit)) :=
  actual_read (.unitR X)

end Alphabet

section Library

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

/-- The library maps of ranges: the target idempotent times an actual matrix. -/
def TypedFamily.LibraryMap {X Y : Φ.Ranges} (f : X ⟶ Y) : Prop :=
  ∃ M : Word.Mat F₁.dim X.obj.X.word Y.obj.X.word, F₁.Actual M ∧ Φ.rread f = Obj.read Y.obj.p * M

/-- The reading of a map of ranges absorbs the target projection. -/
theorem TypedFamily.rread_eq_target {X Y : Φ.Ranges} (f : X ⟶ Y) :
    Φ.rread f = Obj.read Y.obj.p * Φ.rread f := by
  unfold TypedFamily.rread
  conv_lhs => rw [← Karoubi.comp_p f.hom]
  exact Obj.read_comp _ _

/-- The reading of a map of ranges absorbs the source projection. -/
theorem TypedFamily.rread_eq_source {X Y : Φ.Ranges} (f : X ⟶ Y) :
    Φ.rread f = Φ.rread f * Obj.read X.obj.p := by
  unfold TypedFamily.rread
  conv_lhs => rw [← Karoubi.p_comp f.hom]
  exact Obj.read_comp _ _

/-- A map of ranges whose reading is actual is a library map. -/
theorem libraryMap_of_actual {X Y : Φ.Ranges} (f : X ⟶ Y) (h : F₁.Actual (Φ.rread f)) :
    Φ.LibraryMap f :=
  ⟨Φ.rread f, h, Φ.rread_eq_target f⟩

/-- A map whose matrix is `p_X g = g p_Y` for an actual `g` is a library map. -/
theorem libraryMap_of_corner {X Y : Φ.Ranges} (f : X ⟶ Y) (g : X.obj.X ⟶ Y.obj.X)
    (hf : f.hom.f = X.obj.p ≫ g) (hb : X.obj.p ≫ g = g ≫ Y.obj.p) (hg : F₁.Actual (Obj.read g)) :
    Φ.LibraryMap f := by
  refine ⟨Obj.read g, hg, ?_⟩
  unfold TypedFamily.rread
  rw [hf, hb, Obj.read_comp]

/-- Library maps compose. -/
theorem LibraryMap.comp {X Y Z : Φ.Ranges} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Φ.LibraryMap f)
    (hg : Φ.LibraryMap g) : Φ.LibraryMap (f ≫ g) := by
  obtain ⟨M, hM, ef⟩ := hf
  obtain ⟨N, hN, eg⟩ := hg
  refine ⟨N * M, hM.comp hN, ?_⟩
  rw [TypedFamily.rread_comp, ef, ← Matrix.mul_assoc, ← Φ.rread_eq_source g, eg, Matrix.mul_assoc]

/-- Library maps are closed under left whiskering. -/
theorem LibraryMap.whiskerLeft (W : Φ.Ranges) {X Y : Φ.Ranges} {f : X ⟶ Y} (hf : Φ.LibraryMap f) :
    Φ.LibraryMap (W ◁ f) := by
  obtain ⟨M, hM, ef⟩ := hf
  refine ⟨(1 : Word.Mat F₁.dim W.obj.X.word W.obj.X.word) ⊗ₖ M,
    (Alphabet.actual_one _).tensor hM, ?_⟩
  rw [TypedFamily.rread_whiskerLeft, ef]
  rw [show Obj.read (W ⊗ Y).obj.p = Obj.read W.obj.p ⊗ₖ Obj.read Y.obj.p from rfl]
  have e := Matrix.mul_kronecker_mul (Obj.read W.obj.p)
    (1 : Word.Mat F₁.dim W.obj.X.word W.obj.X.word) (Obj.read Y.obj.p) M
  rw [Matrix.mul_one] at e
  exact e

/-- Library maps are closed under right whiskering. -/
theorem LibraryMap.whiskerRight {X Y : Φ.Ranges} {f : X ⟶ Y} (hf : Φ.LibraryMap f) (W : Φ.Ranges) :
    Φ.LibraryMap (f ▷ W) := by
  obtain ⟨M, hM, ef⟩ := hf
  refine ⟨M ⊗ₖ (1 : Word.Mat F₁.dim W.obj.X.word W.obj.X.word),
    hM.tensor (Alphabet.actual_one _), ?_⟩
  rw [TypedFamily.rread_whiskerRight, ef]
  rw [show Obj.read (Y ⊗ W).obj.p = Obj.read Y.obj.p ⊗ₖ Obj.read W.obj.p from rfl]
  have e := Matrix.mul_kronecker_mul (Obj.read Y.obj.p) M (Obj.read W.obj.p)
    (1 : Word.Mat F₁.dim W.obj.X.word W.obj.X.word)
  rw [Matrix.mul_one] at e
  exact e

/-- Library maps are closed under scalar multiples. -/
theorem LibraryMap.smul {X Y : Φ.Ranges} (c : ℂ) {f : X ⟶ Y} (hf : Φ.LibraryMap f) :
    Φ.LibraryMap (c • f) := by
  obtain ⟨M, hM, ef⟩ := hf
  exact ⟨c • M, hM.smul c, by rw [TypedFamily.rread_smul, ef, Matrix.mul_smul]⟩

/-- The adjoint of a map with actual reading is a library map. -/
theorem LibraryMap.adjoint_of_actual {X Y : Φ.Ranges} (f : X ⟶ Y) (h : F₁.Actual (Φ.rread f)) :
    Φ.LibraryMap (Φ.rangeDagger.adjoint f) :=
  libraryMap_of_actual _ (by rw [TypedFamily.rread_adjoint]; exact h.adjoint)

/-- The associator is a library map. -/
theorem libraryMap_associator_hom (X Y Z : Φ.Ranges) : Φ.LibraryMap (α_ X Y Z).hom :=
  libraryMap_of_corner _ (α_ X.obj.X Y.obj.X Z.obj.X).hom rfl
    (associator_naturality X.obj.p Y.obj.p Z.obj.p)
    (by rw [Obj.read_associator_hom]; exact Alphabet.actual_assoc _ _ _)

/-- The inverse associator is a library map. -/
theorem libraryMap_associator_inv (X Y Z : Φ.Ranges) : Φ.LibraryMap (α_ X Y Z).inv :=
  libraryMap_of_corner _ (α_ X.obj.X Y.obj.X Z.obj.X).inv rfl
    (associator_inv_naturality X.obj.p Y.obj.p Z.obj.p)
    (by rw [Obj.read_associator_inv, ← ofEquiv_adj]; exact (Alphabet.actual_assoc _ _ _).adjoint)

/-- The left unitor is a library map. -/
theorem libraryMap_leftUnitor_hom (X : Φ.Ranges) : Φ.LibraryMap (λ_ X).hom :=
  libraryMap_of_corner _ (λ_ X.obj.X).hom rfl
    (by
      change (𝟙 _ ⊗ₘ X.obj.p) ≫ _ = _
      rw [id_tensorHom]
      exact leftUnitor_naturality X.obj.p)
    (by rw [Obj.read_leftUnitor_hom]; exact Alphabet.actual_unitL _)

/-- The inverse left unitor is a library map. -/
theorem libraryMap_leftUnitor_inv (X : Φ.Ranges) : Φ.LibraryMap (λ_ X).inv :=
  libraryMap_of_corner _ (λ_ X.obj.X).inv rfl
    (by
      change _ = _ ≫ (𝟙 _ ⊗ₘ X.obj.p)
      rw [id_tensorHom, leftUnitor_inv_naturality]
      rfl)
    (by rw [Obj.read_leftUnitor_inv, ← ofEquiv_adj]; exact (Alphabet.actual_unitL _).adjoint)

/-- The inverse right unitor is a library map. -/
theorem libraryMap_rightUnitor_inv (X : Φ.Ranges) : Φ.LibraryMap (ρ_ X).inv :=
  libraryMap_of_corner _ (ρ_ X.obj.X).inv rfl
    (by
      change _ = _ ≫ (X.obj.p ⊗ₘ 𝟙 _)
      rw [tensorHom_id, rightUnitor_inv_naturality]
      rfl)
    (by rw [Obj.read_rightUnitor_inv, ← ofEquiv_adj]; exact (Alphabet.actual_unitR _).adjoint)

/-- When all crossings are actual, the braiding is a library map. -/
theorem libraryMap_braiding (hc : ∀ X Y : Word Unit, F₁.Actual (Φ.passage.c X Y)) (X Y : Φ.Ranges) :
    Φ.LibraryMap (β_ X Y).hom := by
  let _ : BraidedCategory (Obj F₁) := Φ.braidedObj
  exact libraryMap_of_corner _ (β_ X.obj.X Y.obj.X).hom rfl
    (BraidedCategory.braiding_naturality X.obj.p Y.obj.p) (hc _ _)

/-- The matrix read of maps of ranges as a linear map. -/
def TypedFamily.rreadLinear (X Y : Φ.Ranges) :
    (X ⟶ Y) →ₗ[ℂ] Word.Mat F₁.dim X.obj.X.word Y.obj.X.word where
  toFun := Φ.rread
  map_add' := fun _ _ => rfl
  map_smul' := fun c f => TypedFamily.rread_smul c f

/-- **Finite raw type gives finitely many rays of library maps** at every boundary. -/
theorem libraryMap_finite
    (frt : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range (F₁.read' (X := X) (Y := Y))).Finite)
    (X Y : Φ.Ranges) : (projectiveRay ℂ '' {f : X ⟶ Y | Φ.LibraryMap f}).Finite := by
  apply finite_projectiveRay_of_injective_linear_image ℂ (Φ.rreadLinear X Y)
    (fun f g h => TypedFamily.rread_injective h)
  let Lp : Word.Mat F₁.dim X.obj.X.word Y.obj.X.word →ₗ[ℂ] Word.Mat F₁.dim X.obj.X.word Y.obj.X.word :=
    { toFun := fun M => Obj.read Y.obj.p * M
      map_add' := fun M N => Matrix.mul_add _ M N
      map_smul' := fun c M => Matrix.mul_smul _ c M }
  have hfin := finite_projectiveRay_image ℂ Lp _ (frt X.obj.X.word Y.obj.X.word)
  apply (hfin.insert ⊥).subset
  rintro _ ⟨_, ⟨f, ⟨M, ⟨c, d, rfl⟩, ef⟩, rfl⟩, rfl⟩
  change projectiveRay ℂ (Φ.rread f) ∈ _
  rw [ef, Matrix.mul_smul]
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul, projectiveRay_zero]
  · right
    rw [projectiveRay_smul_nonzero ℂ c hc]
    exact ⟨Lp (F₁.read' d), ⟨F₁.read' d, ⟨d, rfl⟩, rfl⟩, rfl⟩

end Library

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

/-- **The library of 5.2 from finite raw type** and actual generators: the reader, the product of
the code, COPY, the native cup and the crossings are reads of diagrams up to scalars. -/
def codeLibraryOfActual {Kin : Evaluation.Structural.CodeOpeningInput Φ.passage}
    {copy_mem : Evaluation.Frames.copyMatrix (Fin (F₁.dim ())) ∈
      F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ()))}
    (frt : ∀ X Y : Word Unit, (projectiveRay ℂ '' Set.range (F₁.read' (X := X) (Y := Y))).Finite)
    (hreader : F₁.Actual Kin.reader) (hmul : F₁.Actual Kin.mul)
    (hcopy : F₁.Actual (X := .letter ()) (Y := .tensor (.letter ()) (.letter ()))
      (Evaluation.Frames.copyMatrix (Fin (F₁.dim ()))))
    (hcup : F₁.Actual (X := .empty) (Y := .tensor (.letter ()) (.letter (Φ.duals.dual ())))
      (coevM (Φ.duals.pair ())))
    (hcross : ∀ X Y : Word Unit, F₁.Actual (Φ.passage.c X Y)) :
    Evaluation.Symmetric.CodeLibrary Φ Kin copy_mem where
  mem := Φ.LibraryMap
  comp := LibraryMap.comp
  whiskerLeft := fun W _ _ _ h => LibraryMap.whiskerLeft W h
  whiskerRight := fun h W => LibraryMap.whiskerRight h W
  smul := fun c _ h => LibraryMap.smul c h
  associator_hom := libraryMap_associator_hom
  associator_inv := libraryMap_associator_inv
  leftUnitor_hom := libraryMap_leftUnitor_hom
  leftUnitor_inv := libraryMap_leftUnitor_inv
  rightUnitor_inv := libraryMap_rightUnitor_inv
  braiding := libraryMap_braiding hcross
  reader := libraryMap_of_actual _ hreader
  comul := LibraryMap.adjoint_of_actual _ hmul
  copy := libraryMap_of_actual _ hcopy
  copy_adjoint := LibraryMap.adjoint_of_actual _ hcopy
  cup := libraryMap_of_actual _ hcup
  cup_adjoint := LibraryMap.adjoint_of_actual _ hcup
  finite := libraryMap_finite frt

end SymPlGH.Decision.Spaces
