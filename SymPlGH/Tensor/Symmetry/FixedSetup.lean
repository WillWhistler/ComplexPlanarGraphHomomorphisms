module

public import SymPlGH.Tensor.Symmetry.RealColumnTensor
public import SymPlGH.Decision.Spaces.Fibres.Concrete
public import SymPlGH.Decision.Spaces.Equivariance

/-!
# The generated maps of an ordinary reading inside all matrices

Theorem 13.32: apply Section 13 with coefficient category `𝒯`, vectors read by `F`,
and `i = G` landing in ordinary finite Hilbert spaces with all linear maps and the flip.

The words in `D, D̄` with all matrices on `n` coordinates per letter form the old category
(`allMatrices`), symmetric by the coordinate flips with the conjugate transpose as unitary dagger,
the trace as faithful positive functional and a scalar-simple unit. The generated maps of an
ordinary reading `t` form a range alphabet (`ordinaryRange`: the flips and the cups of `Std`). The
inclusion of the generated maps into all matrices (`ordinaryInclusion`) is strict, braided and
commutes with the adjoint, hence a realization of the ranges of the generated maps (`ordinaryReal`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Tensor.Symmetry

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable (n : ℕ)

/-- **All matrices on the words in `D, D̄`**, with `n` coordinates per letter. -/
def allMatrices : Alphabet Bool where
  dim := fun _ => n
  Gen := fun X Y => Word.Mat (fun _ => n) X Y
  read := fun m => m

/-- Every matrix lies in the span of all matrices. -/
theorem allMatrices_mem {X Y : Word Bool} (m : Word.Mat (fun _ => n) X Y) :
    m ∈ (allMatrices n).homSpan X Y :=
  (allMatrices n).read_mem (.gen m)

/-- The alphabet of all matrices has letter flips. -/
theorem allMatrices_flips : (allMatrices n).HasLetterFlips := fun _ _ => allMatrices_mem n _

instance : SymmetricCategory (Obj (allMatrices n)) := Obj.symmetric (allMatrices_flips n)

/-- The symmetry of all matrices is unitary. -/
theorem allMatrices_unitary (X Y : Obj (allMatrices n)) :
    (Obj.monoidalDagger (allMatrices n)).adjoint (β_ X Y).hom = (β_ X Y).inv := rfl

variable {n} {G : Word Bool → Word Bool → Type}
  (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n) X Y)

/-- The cups and caps of the generated maps as letter duals. -/
def ordinaryLetterDuals : LetterDuals (ordinary n G t) where
  dual b := !b
  pair _ := Equiv.refl _
  coev_mem b := (ordinary n G t).read_mem (.gen (Std.coev b))
  ev_mem b := (ordinary n G t).read_mem (.gen (Std.ev b))

/-- **The range alphabet of the generated maps of an ordinary reading.** -/
def ordinaryRange : RangeAlphabet Bool := ⟨ordinary n G t, ordinary_flips, ordinaryLetterDuals t⟩

/-- **A coordinate reading of the generated maps**: a linear reading of the generated maps of
`t` as matrices on the same coordinates, functorial, monoidal, commuting with the adjoint, keeping
the coherence maps, the flips and the cups. The inclusion is one; the reading of the same diagrams
by a second reading with the same closed values is another. -/
structure CoordReading where
  /-- The reading of a generated map. -/
  φ : ∀ {X Y : Obj (ordinaryRange t).F}, (X ⟶ Y) →ₗ[ℂ] Word.Mat (fun _ => n) X.word Y.word
  map_id : ∀ X, φ (𝟙 X) = 1
  map_comp : ∀ {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z), φ (f ≫ g) = φ g * φ f
  map_whiskerRight : ∀ {X Y} (f : X ⟶ Y) (Z : Obj (ordinaryRange t).F),
    φ (f ▷ Z) = φ f ⊗ₖ (1 : Matrix (Word.Index (fun _ => n) Z.word) (Word.Index (fun _ => n) Z.word) ℂ)
  map_whiskerLeft : ∀ (Z : Obj (ordinaryRange t).F) {X Y} (f : X ⟶ Y),
    φ (Z ◁ f) = (1 : Matrix (Word.Index (fun _ => n) Z.word) (Word.Index (fun _ => n) Z.word) ℂ) ⊗ₖ φ f
  map_adjoint : ∀ {X Y} (f : X ⟶ Y), φ (Obj.adjoint f) = (φ f)ᴴ
  map_assoc : ∀ X Y Z, φ (α_ X Y Z).hom = Obj.read (α_ X Y Z).hom
  map_leftUnitor : ∀ X, φ (λ_ X).hom = Obj.read (λ_ X).hom
  map_rightUnitor : ∀ X, φ (ρ_ X).hom = Obj.read (ρ_ X).hom
  map_braiding : ∀ X Y, φ (β_ X Y).hom = Obj.read (β_ X Y).hom
  map_coev : ∀ b : Bool, φ (X := ⟨.empty⟩) (Y := ⟨.tensor (.letter b) (.letter (!b))⟩)
    (Obj.ofMem _ ((ordinary n G t).read_mem (.gen (Std.coev b)))) =
      (ordinary n G t).read' (.gen (Std.coev b))

variable {t}

/-- The functor of a coordinate reading into all matrices. -/
def readingFunctor (ρ : CoordReading t) : Obj (ordinaryRange t).F ⥤ Obj (allMatrices n) where
  obj X := ⟨X.word⟩
  map f := ⟨ρ.φ f, allMatrices_mem n _⟩
  map_id X := Obj.read_injective (ρ.map_id X)
  map_comp f g := Obj.read_injective (ρ.map_comp f g)

/-- It is strict monoidal. -/
def readingCore (ρ : CoordReading t) : (readingFunctor ρ).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X' := by
    erw [Category.comp_id, Category.id_comp]
    exact Obj.read_injective (ρ.map_whiskerRight f X').symm
  μIso_hom_natural_right X' f := by
    erw [Category.comp_id, Category.id_comp]
    exact Obj.read_injective (ρ.map_whiskerLeft X' f).symm
  associativity X Y Z := by
    erw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.id_comp, Category.comp_id,
      Category.comp_id]
    exact Obj.read_injective (ρ.map_assoc X Y Z)
  left_unitality X := by
    erw [id_whiskerRight, Category.id_comp, Category.id_comp]
    exact Obj.read_injective (ρ.map_leftUnitor X).symm
  right_unitality X := by
    erw [whiskerLeft_id, Category.id_comp, Category.id_comp]
    exact Obj.read_injective (ρ.map_rightUnitor X).symm

instance (ρ : CoordReading t) : (readingFunctor ρ).Monoidal := (readingCore ρ).toMonoidal

instance (ρ : CoordReading t) : (readingFunctor ρ).Braided where
  braided X Y := by
    erw [Category.id_comp, Category.comp_id]
    exact Obj.read_injective (ρ.map_braiding X Y)

instance (ρ : CoordReading t) : (readingFunctor ρ).Additive where
  map_add := Obj.read_injective (ρ.φ.map_add _ _)

instance (ρ : CoordReading t) : (readingFunctor ρ).Linear ℂ where
  map_smul _ _ := Obj.read_injective (ρ.φ.map_smul _ _)

/-- **A coordinate reading as a realization of the ranges of the generated maps.** -/
def readingReal (ρ : CoordReading t) :
    StrictDaggerReal (ordinaryRange t) (Obj.monoidalDagger (allMatrices n)) where
  Φ := readingFunctor ρ
  adjoint f := Obj.read_injective (ρ.map_adjoint f)
  δ_unitary _ _ := (Obj.monoidalDagger (allMatrices n)).adjoint_id _
  ε_unitary := (Obj.monoidalDagger (allMatrices n)).adjoint_id _

variable (t) in
/-- **The inclusion of the generated maps into all matrices.** -/
def inclusionReading : CoordReading t where
  φ := { toFun := fun f => f.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl
  map_whiskerRight _ _ := rfl
  map_whiskerLeft _ _ _ _ := rfl
  map_adjoint _ := rfl
  map_assoc _ _ _ := rfl
  map_leftUnitor _ := rfl
  map_rightUnitor _ := rfl
  map_braiding _ _ := rfl
  map_coev _ := rfl

end SymPlGH.Tensor.Symmetry
