module

public import SymPlGH.Decision.Spaces.Sharp.Bend
public import SymPlGH.Decision.Spaces.Sharp.Generators
public import SymPlGH.Decision.Spaces.Words.AppendAll

/-!
# Sharp data for the finite tests of (Lemma 43.2)

Lemma 43.6, why these finite tests can be sharp: Lemma 43.1 supplies a finite generating list for this full
subcategory; for passages through `R_i` the original half-braidings of the two letters are used, and `e` is
chosen by the remainder hypothesis. Every required membership then holds, since every tested map belongs to
`𝒞`, and the sliding condition holds by centrality.

In a target `C` with central symmetric letters `D, D̄` (unitary half-braidings), exchanged cups and an
ordinary fibre of its symmetric words, duals of the remainders and of the symmetric words, and isometric
decompositions `e_{il}` of `R_i R_l` (the remainder hypothesis of Lemma 43.6), the data of Lemma 43.2 are: all
maps between symmetric words as symmetric maps, the finitely many `b` of `exists_remainderMaps`, the
half-braidings as passages (`centralPassages`), the given `e`, and the generators of `exists_symGenerators`
with cups, caps and flips. They pass every check of Lemma 43.2
(`AppendChecks`) and the spaces `H` are all maps (`exists_sharpData`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Sharp

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {κ : Type} {R : κ → C} {D : Bool → C} {d : MonoidalDagger C}

variable (R) in
/-- The passages of Lemma 43.2 given by the half-braidings of the central letters. -/
def centralPassages (Z : CentralLetters D d) : LetterPassages κ Bool R D where
  swap a b := Z.hb a (D b)
  remPass a l := Z.hb a (R l)

/-- The passage of a symmetric letter through a symmetric word is its half-braiding. -/
theorem passSym_letter (Z : CentralLetters D d) (a : Bool) :
    ∀ B : Word Bool, passSym (centralPassages R Z) (.letter a) B = Z.hb a (real D B)
  | .empty => (Z.unit a).symm
  | .letter b => rfl
  | .tensor B₁ B₂ => by
    simp only [passSym]
    rw [passSym_letter Z a B₁, passSym_letter Z a B₂]
    exact (Z.tensor a _ _).symm

/-- Central passages pass all slide tests. -/
theorem central_slides (Z : CentralLetters D d) (bs : RemainderMaps κ Bool R D) :
    SlideTests (centralPassages R Z) bs := by
  intro a m m' x
  unfold SlideFor
  rw [passSym_letter]
  have e : (α_ _ _ _).inv ≫ (centralPassages R Z).passLetter (.letter a) (.inr m) ▷ real D (bs.word x) ≫
      (α_ _ _ _).hom ≫ R m ◁ Z.hb a (real D (bs.word x)) ≫ (α_ _ _ _).inv ≫
        bs.map x ▷ real D (.letter a) =
      Z.hb a (R m ⊗ real D (bs.word x)) ≫ bs.map x ▷ D a := by
    rw [Z.tensor]
    simp only [Category.assoc]
    rfl
  rw [e]
  exact Z.natural a (bs.map x)

/-- **Sharp data** (Lemma 43.6) from generators: given finitely many word maps whose diagrams, with the cups, caps
and flips, span all word maps, the data of Lemma 43.2 built from the target pass all checks, and their spaces `H`
are all maps. -/
theorem exists_sharpData_of_gens (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (Z : CentralLetters D d)
    {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false}
    (hgens : ∃ (ι : Type) (_ : Finite ι) (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y),
      ∀ (U W : Word Bool) (f : real D U ⟶ real D W),
        f ∈ Submodule.span ℂ (Set.range (evalW Z r s (finGenMap gs) :
          Diagram (Std (finGen gs)) U W → (real D U ⟶ real D W))))
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Bool → Word Bool)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (E : Decompositions κ Bool R D)
    (hE : E.Isometric d) :
    ∃ (bs : RemainderMaps κ Bool R D) (ι : Type) (_ : Finite ι)
      (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y),
      (∀ i j, Finite (bs.idx i j)) ∧
      AppendChecks (fullSpaces D d) bs (centralPassages R Z) E
        (fun U V => Set.range fun x : Std (finGen gs) U V => evalW Z r s (finGenMap gs) (.gen x)) ∧
      ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤ := by
  obtain ⟨bs, hfin, hH⟩ := exists_remainderMaps (R := R) rows fin dR pairR dw pairW
  obtain ⟨ι, hι, gs, hgen⟩ := hgens
  refine ⟨bs, ι, hι, gs, hfin, ?_, hH⟩
  have top : ∀ {i U j V} (f : normal R D i U ⟶ normal R D j V), f ∈ H (fullSpaces D d) bs i U j V :=
    fun f => by rw [hH]; exact Submodule.mem_top
  refine
    { unitary := ⟨fun a b => ⟨Z.unitary' a _, Z.unitary a _⟩, fun a l => ⟨Z.unitary' a _, Z.unitary a _⟩⟩
      isometric := hE
      swap_mem := fun _ _ => Submodule.mem_top
      generated := ?_
      pairs := fun _ _ => top _
      adjoints := fun _ => top _
      remainder := fun _ _ _ _ _ _ => top _
      range := fun _ _ _ _ _ _ => top _
      pfx := fun _ _ _ _ _ _ _ _ => top _
      slides := central_slides Z bs
      passages := fun _ _ _ _ _ => top _ }
  intro T hgens hid hcomp htensor hadj hassoc hleft hright U V f _
  have hD : ∀ {X Y : Word Bool} (Dg : Diagram (Std (finGen gs)) X Y),
      evalW Z r s (finGenMap gs) Dg ∈ T X Y := by
    intro X Y Dg
    induction Dg with
    | gen x => exact hgens _ _ ⟨x, rfl⟩
    | id X => exact hid X
    | assoc X Y W => exact hassoc X Y W
    | unitL X => exact hleft X
    | unitR X => exact hright X
    | comp f g ihf ihg => exact hcomp ihf ihg
    | tensor f g ihf ihg => exact htensor ihf ihg
    | adjoint f ih => exact hadj ih
  exact (Submodule.span_le.mpr (Set.range_subset_iff.mpr hD)) (hgen U V f)

/-- **Sharp data** (Lemma 43.6): the data of Lemma 43.2 built from the target pass all
checks, and their spaces `H` are all maps. -/
theorem exists_sharpData (hF : FixedTensorsStatement) (rows : ∀ X : C, d.toComplexDagger.RowState X)
    (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (Z : CentralLetters D d)
    {r : 𝟙_ C ⟶ D false ⊗ D true} {s : 𝟙_ C ⟶ D true ⊗ D false} {p : ℕ} (φ : SymFibre Z r s p)
    (dR : Option κ → C) (pairR : ∀ i, ExactPairing (dR i) (rem R i)) (dw : Word Bool → Word Bool)
    (pairW : ∀ V, ExactPairing (real D (dw V)) (real D V)) (E : Decompositions κ Bool R D)
    (hE : E.Isometric d) :
    ∃ (bs : RemainderMaps κ Bool R D) (ι : Type) (_ : Finite ι)
      (gs : ι → Σ X Y : Word Bool, real D X ⟶ real D Y),
      (∀ i j, Finite (bs.idx i j)) ∧
      AppendChecks (fullSpaces D d) bs (centralPassages R Z) E
        (fun U V => Set.range fun x : Std (finGen gs) U V => evalW Z r s (finGenMap gs) (.gen x)) ∧
      ∀ i U j V, H (fullSpaces D d) bs i U j V = ⊤ :=
  exists_sharpData_of_gens rows fin Z (exists_symGenerators hF φ) dR pairR dw pairW E hE

/-- The states on the reading of a word of `SymWords D` and on the word correspond. -/
def statesEquiv (U : Word Bool) :
    (𝟙_ C ⟶ real D (symObj D U : Word Bool)) ≃ₗ[ℂ] (𝟙_ C ⟶ real D U) where
  toFun f := f ≫ (symWordIso D U).hom
  invFun f := f ≫ (symWordIso D U).inv
  map_add' f g := Preadditive.add_comp _ _ _ f g _
  map_smul' c f := Linear.smul_comp _ _ _ c f _
  left_inv f := by simp
  right_inv f := by simp

/-- **The ordinary fibre of the symmetric words of the target** from Lemma 13.33
(`OrdinaryFibreStatement`): the target's positivity, finite dimension, simple unit,
conjugate cups exchanged by the half-braiding and the size bound give it. -/
theorem symFibre_of_statement (hFib : OrdinaryFibreStatement.{0, v})
    (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
    (hunit : ScalarSimple (𝟙_ C)) (Z : CentralLetters D d) {r : 𝟙_ C ⟶ D false ⊗ D true}
    {s : 𝟙_ C ⟶ D true ⊗ D false} (hcups : ConjugateCups C d D r s)
    (hexch : s ≫ Z.hb true (D false) = r) {p : ℕ}
    (hsize : ∀ U : Word Bool, Module.finrank ℂ (𝟙_ C ⟶ real D U) ≤ p ^ wlen U) :
    Nonempty (SymFibre Z r s p) := by
  let _ : SymmetricCategory (SymWords D) := symWordsSymmetric Z
  exact hFib (SymWords D) (symWordsDagger D d) (symWords_braiding_unitary Z)
    (symWords_finiteDimensional fin) (symWordsRowState rows) (symWords_unit_scalarSimple hunit)
    (symLetter D) r s hcups hexch p fun U => (statesEquiv U).finrank_eq.le.trans (hsize U)

end SymPlGH.Decision.Spaces.Sharp
