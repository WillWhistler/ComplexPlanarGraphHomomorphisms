module

public import SymPlGH.Decision.Spaces.Sharp.WordCat
public import SymPlGH.Decision.Spaces.Fibres.Concrete

/-!
# The ordinary reading of the symmetric words of a target

See Lemma 43.1, on the existence of generators, which uses the exchanged cups and ordinary coordinates of
Theorem 13.32, and Lemma 43.6. For central symmetric letters
`D, D̄` of a target `C` with exchanged cups `s : 1 → D D̄`, `r : 1 → D̄ D`, an ordinary
fibre `φ` of the symmetric words with all maps (`SymWords D`) reads every map
`real D U → real D U'` of `C` as a matrix (`wordRead`), injectively, through the
comparison of the words of `SymWords D` with their readings (`symWordIso`).

A diagram over the standard generators of a family `G'` of maps of `C` has a value in
`C` (`evalW`): the given maps, the cups `s, r`, their adjoints as caps and the
half-braidings of letters as flips. Its matrix is the value of the diagram at the
ordinary reading of `G'` by `φ` (`wordRead_evalW`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Sharp

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {D : Bool → C} {d : MonoidalDagger C}

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Conjugating by identity isomorphisms does nothing. -/
theorem conj_refl_tensor₃ {A B : C} (f : A ⊗ B ⟶ 𝟙_ C) :
    (Iso.refl A ⊗ᵢ Iso.refl B).hom ≫ f ≫ (Iso.refl (𝟙_ C)).inv = f := by
  simp

variable (D) in
/-- The letters `D` and `D̄` as symmetric words. -/
def symLetter (b : Bool) : SymWords D := (Word.letter b : Word Bool)

variable (D) in
/-- A word in the letters `D, D̄` as an object of `SymWords D`. -/
def symObj (U : Word Bool) : SymWords D := real (symLetter D) U

variable (D) in
/-- The comparison of a word of `SymWords D` with its reading. -/
def symWordIso : (U : Word Bool) → (real D (symObj D U : Word Bool) ≅ real D U)
  | .empty => Iso.refl _
  | .letter _ => Iso.refl _
  | .tensor X Y => symWordIso X ⊗ᵢ symWordIso Y

/-- The adjoint of the symmetric word identification is its inverse. -/
theorem adjoint_symWordIso : ∀ U : Word Bool, d.adjoint (symWordIso D U).hom = (symWordIso D U).inv
  | .empty => d.adjoint_id _
  | .letter _ => d.adjoint_id _
  | .tensor X Y => by
    change d.adjoint ((symWordIso D X).hom ⊗ₘ (symWordIso D Y).hom) =
      (symWordIso D X).inv ⊗ₘ (symWordIso D Y).inv
    rw [ComplexDagger.DaggerKaroubi.adjoint_tensor, adjoint_symWordIso X, adjoint_symWordIso Y]

variable (D) in
/-- A map between readings as a map of the symmetric words. -/
def symConj (U U' : Word Bool) :
    (real D U ⟶ real D U') →ₗ[ℂ] (real D (symObj D U : Word Bool) ⟶ real D (symObj D U' : Word Bool)) where
  toFun f := (symWordIso D U).hom ≫ f ≫ (symWordIso D U').inv
  map_add' f g := by simp
  map_smul' c f := by simp

/-- Conjugating a map by the symmetric word identifications. -/
theorem symConj_apply {U U' : Word Bool} (f : real D U ⟶ real D U') :
    symConj D U U' f = (symWordIso D U).hom ≫ f ≫ (symWordIso D U').inv := rfl

/-- Conjugation by the symmetric word identifications is injective. -/
theorem symConj_injective (U U' : Word Bool) : Function.Injective (symConj D U U') := by
  intro f g hfg
  have := congrArg (fun k : real D (symObj D U : Word Bool) ⟶ real D (symObj D U' : Word Bool) =>
    (symWordIso D U).inv ≫ k ≫ (symWordIso D U').hom) hfg
  simpa [symConj] using this

/-- Symmetric conjugation commutes with adjoints. -/
theorem symConj_adjoint {U U' : Word Bool} (f : real D U ⟶ real D U') :
    symConj D U' U (d.adjoint f) = d.adjoint (symConj D U U' f) := by
  rw [symConj_apply, symConj_apply, d.adjoint_comp, d.adjoint_comp, adjoint_symWordIso,
    show d.adjoint (symWordIso D U').inv = (symWordIso D U').hom by
      rw [← adjoint_symWordIso, d.adjoint_adjoint]]
  simp

variable (Z : CentralLetters D d) (r : 𝟙_ C ⟶ D false ⊗ D true) (s : 𝟙_ C ⟶ D true ⊗ D false)
  (p : ℕ)

/-- An ordinary fibre of the symmetric words of the target. -/
abbrev SymFibre :=
  @OrdinaryWordFibre (SymWords D) _ _ (symWordsSymmetric Z) _ _ (symWordsDagger D d)
    (symLetter D) r s p

variable {Z r s p}

/-- The number of coordinates of a letter under the fibre. -/
def symDim (φ : SymFibre Z r s p) : ℕ :=
  letI := symWordsSymmetric Z
  φ.n

/-- **The matrix of a map between word readings** under the fibre. -/
def wordRead (φ : SymFibre Z r s p) (U U' : Word Bool) :
    (real D U ⟶ real D U') →ₗ[ℂ] Word.Mat (fun _ => symDim φ) U U' :=
  letI := symWordsSymmetric Z
  φ.map.comp (symConj D U U')

/-- The word reading of maps between realized Boolean words is injective. -/
theorem wordRead_injective (φ : SymFibre Z r s p) (U U' : Word Bool) :
    Function.Injective (wordRead φ U U') := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact φ.injective.comp (symConj_injective U U')

variable (D r s) in
/-- The cups `D b ⊗ D (!b)`. -/
def cupW : (b : Bool) → (𝟙_ C ⟶ D b ⊗ D (!b))
  | true => s
  | false => r

variable (D d r s) in
/-- The caps `D (!b) ⊗ D b → 1`, adjoint to the cups. -/
def capW : (b : Bool) → (D (!b) ⊗ D b ⟶ 𝟙_ C)
  | true => d.adjoint r
  | false => d.adjoint s

variable (Z r s) in
/-- **The value in `C` of a diagram** over the standard generators of a family of maps. -/
def evalW {G' : Word Bool → Word Bool → Type} (ev : ∀ {X Y}, G' X Y → (real D X ⟶ real D Y)) :
    {X Y : Word Bool} → Diagram (Std G') X Y → (real D X ⟶ real D Y)
  | _, _, .gen (.given g) => ev g
  | _, _, .gen (.coev b) => cupW D r s b
  | _, _, .gen (.ev b) => capW D d r s b
  | _, _, .gen (.flip a b) => Z.hb a (D b)
  | _, _, .id X => 𝟙 _
  | _, _, .assoc X Y W => (α_ (real D X) (real D Y) (real D W)).hom
  | _, _, .unitL X => (λ_ (real D X)).hom
  | _, _, .unitR X => (ρ_ (real D X)).hom
  | _, _, .comp f g => evalW ev f ≫ evalW ev g
  | _, _, .tensor f g => evalW ev f ⊗ₘ evalW ev g
  | _, _, .adjoint f => d.adjoint (evalW ev f)

/-- **The matrix of a diagram value** is the value of the diagram at the ordinary
reading by the fibre. -/
theorem wordRead_evalW (φ : SymFibre Z r s p) {G' : Word Bool → Word Bool → Type}
    (ev : ∀ {X Y}, G' X Y → (real D X ⟶ real D Y)) {X Y : Word Bool} (Dg : Diagram (Std G') X Y) :
    wordRead φ X Y (evalW Z r s ev Dg) =
      (ordinary (symDim φ) G' (fun g => wordRead φ _ _ (ev g))).read' Dg := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  induction Dg with
  | gen x =>
    cases x with
    | given g => rfl
    | coev b =>
      cases b
      · exact (congrArg φ.map (conj_refl_tensor r)).trans φ.map_r
      · exact (congrArg φ.map (conj_refl_tensor s)).trans φ.map_s
    | ev b =>
      cases b
      · exact (congrArg φ.map (conj_refl_tensor₃ (d.adjoint s))).trans ((φ.map_adjoint (U := .empty) (U' := .tensor (.letter true) (.letter false)) s).trans
          ((congrArg Matrix.conjTranspose φ.map_s).trans coevM_conjTranspose))
      · exact (congrArg φ.map (conj_refl_tensor₃ (d.adjoint r))).trans ((φ.map_adjoint (U := .empty) (U' := .tensor (.letter false) (.letter true)) r).trans
          ((congrArg Matrix.conjTranspose φ.map_r).trans coevM_conjTranspose))
    | flip a b =>
      exact (congrArg φ.map (conj_refl_tensor₂ (Z.hb a (D b)))).trans (φ.map_braiding a b)
  | id X =>
    exact (congrArg φ.map (show (symWordIso D X).hom ≫ 𝟙 _ ≫ (symWordIso D X).inv = 𝟙 _ by
      simp)).trans (φ.map_id X)
  | assoc X Y W =>
    exact (congrArg φ.map (conj_associator (symWordIso D X) (symWordIso D Y)
      (symWordIso D W))).trans (φ.map_assoc X Y W)
  | unitL X =>
    exact (congrArg φ.map (conj_leftUnitor (symWordIso D X))).trans (φ.map_leftUnitor X)
  | unitR X =>
    exact (congrArg φ.map (conj_rightUnitor (symWordIso D X))).trans (φ.map_rightUnitor X)
  | @comp X Y W f g ihf ihg =>
    refine (congrArg (φ.map (U := X) (U' := W)) (conj_comp (symWordIso D X) (symWordIso D Y) (symWordIso D W)
      (evalW Z r s ev f) (evalW Z r s ev g))).trans ?_
    exact (φ.map_comp _ _).trans (congrArg₂ (· * ·) ihg ihf)
  | @tensor X Y W V f g ihf ihg =>
    refine (congrArg (φ.map (U := .tensor X W) (U' := .tensor Y V)) (conj_tensorIso (symWordIso D X) (symWordIso D Y) (symWordIso D W)
      (symWordIso D V) (evalW Z r s ev f) (evalW Z r s ev g))).trans ?_
    exact (φ.map_tensor _ _).trans (congrArg₂ (· ⊗ₖ ·) ihf ihg)
  | @adjoint X Y f ih =>
    refine (congrArg (φ.map (U := Y) (U' := X)) (symConj_adjoint (evalW Z r s ev f))).trans ?_
    exact (φ.map_adjoint _).trans (congrArg Matrix.conjTranspose ih)

end SymPlGH.Decision.Spaces.Sharp
