module

public import SymPlGH.Decision.Spaces.Pair.SymAlphabet
public import SymPlGH.Decision.Spaces.Pair.Sums
public import SymPlGH.Decision.Spaces.Words.Encode
public import SymPlGH.Tensor.Symmetry.Exchanged

/-!
# The ranges of nested symmetric ranges

See Section 44 (the graded test over the resulting sum of corners; in the absence of such letters the
checks separate by group) with Lemma 43.1 (the minimal unit projections act equally from both sides of every
object by naturality with the unit) and Lemma 43.6.

When every symmetric range of a unit endomorphism `e` is a symmetric range of `e'`, the symmetric ranges of `e` form a
full monoidal subcategory of those of `e'`, and so do their self-adjoint ranges. A range of the symmetric ranges of `e`
is read as a range of the symmetric ranges of `e'` (`symRetag`): the same idempotent on the same object. Arrows are
the same arrows of the underlying ranges (`symRetagM`, `symUnretagM`), so composition, tensor products, the structure
isomorphisms and adjoints are kept on the nose. Hence half-braidings (`HalfBraiding.symUnretag`), orthogonal
decompositions (`OrthDecomp.symUnretag`) and isometric decompositions of products of remainders into normal words
(`Decompositions.symUnretag`) of retagged ranges give the same data on the ranges themselves; the remainders and the
words of retagged letters are the retagged remainders and words (`symRetag_rem`, `symRetag_real`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Fibres

universe u v

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **Arrows of ranges of symmetric ranges are their underlying arrows.** -/
theorem symRange_hom_ext {e : 𝟙_ C ⟶ 𝟙_ C} {Y Y' : TargetRanges (symDagger d e)} {f g : Y ⟶ Y'}
    (h : f.hom.f.hom = g.hom.f.hom) : f = g :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (ObjectProperty.hom_ext _ h))

section Retag

variable {e e' : 𝟙_ C ⟶ 𝟙_ C} (h : ∀ X : TargetRanges d, SymRange d e X → SymRange d e' X)

/-- **A range of the symmetric ranges of `e` as a range of the symmetric ranges of `e'`**: the same idempotent on the
same object. -/
abbrev symRetag (Y : TargetRanges (symDagger d e)) : TargetRanges (symDagger d e') :=
  ⟨⟨⟨Y.obj.X.obj, h _ Y.obj.X.property⟩, ObjectProperty.homMk Y.obj.p.hom,
      ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) Y.obj.idem)⟩,
    ObjectProperty.hom_ext _ (congrArg (fun f => f.hom)
      (show (symDagger d e).adjoint Y.obj.p = Y.obj.p from Y.property))⟩

/-- An arrow of ranges of the symmetric ranges of `e` between retagged ranges: the same arrow. -/
def symRetagM {Y Y' : TargetRanges (symDagger d e)} (f : Y ⟶ Y') : symRetag h Y ⟶ symRetag h Y' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk f.hom.f.hom, ObjectProperty.hom_ext _
    (congrArg (fun k => k.hom) f.hom.comm)⟩

/-- **An arrow between retagged ranges as an arrow of the ranges**: the same arrow. -/
def symUnretagM {Y Y' : TargetRanges (symDagger d e)} (g : symRetag h Y ⟶ symRetag h Y') : Y ⟶ Y' :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk g.hom.f.hom, ObjectProperty.hom_ext _
    (congrArg (fun k => k.hom) g.hom.comm)⟩

/-- Retagging the untagged map gives the map. -/
@[simp]
theorem symRetagM_symUnretagM {Y Y' : TargetRanges (symDagger d e)} (g : symRetag h Y ⟶ symRetag h Y') :
    symRetagM h (symUnretagM h g) = g := rfl

/-- Untagging the retagged map gives the map. -/
@[simp]
theorem symUnretagM_symRetagM {Y Y' : TargetRanges (symDagger d e)} (f : Y ⟶ Y') :
    symUnretagM h (symRetagM h f) = f := rfl

/-- Retagging maps of symmetric ranges is faithful. -/
theorem symRetagM_injective {Y Y' : TargetRanges (symDagger d e)} {f g : Y ⟶ Y'}
    (hfg : symRetagM h f = symRetagM h g) : f = g :=
  symRange_hom_ext (congrArg (fun k => k.hom.f.hom) hfg)

/-- Retagging preserves composition. -/
theorem symRetagM_comp {Y Y' Y'' : TargetRanges (symDagger d e)} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    symRetagM h (f ≫ g) = symRetagM h f ≫ symRetagM h g := rfl

/-- Retagging preserves identities. -/
theorem symRetagM_id (Y : TargetRanges (symDagger d e)) : symRetagM h (𝟙 Y) = 𝟙 (symRetag h Y) := rfl

/-- Retagging preserves left whiskering. -/
theorem symRetagM_whiskerLeft (Y : TargetRanges (symDagger d e)) {Y₁ Y₂ : TargetRanges (symDagger d e)}
    (f : Y₁ ⟶ Y₂) : symRetagM h (Y ◁ f) = symRetag h Y ◁ symRetagM h f := rfl

/-- Retagging preserves right whiskering. -/
theorem symRetagM_whiskerRight {Y₁ Y₂ : TargetRanges (symDagger d e)} (f : Y₁ ⟶ Y₂)
    (Y : TargetRanges (symDagger d e)) : symRetagM h (f ▷ Y) = symRetagM h f ▷ symRetag h Y := rfl

/-- Retagging preserves adjoints. -/
theorem symRetagM_adjoint {Y Y' : TargetRanges (symDagger d e)} (f : Y ⟶ Y') :
    symRetagM h ((DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint f) =
      (DaggerKaroubi.monoidalDagger (symDagger d e')).adjoint (symRetagM h f) := rfl

/-- The retagging of arrows as an additive map. -/
def symRetagHom (Y Y' : TargetRanges (symDagger d e)) : (Y ⟶ Y') →+ (symRetag h Y ⟶ symRetag h Y') where
  toFun := symRetagM h
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Retagging commutes with finite sums. -/
theorem symRetagM_sum {Y Y' : TargetRanges (symDagger d e)} {κ : Type*} (s : Finset κ) (f : κ → (Y ⟶ Y')) :
    symRetagM h (∑ j ∈ s, f j) = ∑ j ∈ s, symRetagM h (f j) :=
  map_sum (symRetagHom h Y Y') f s

/-- Retagging commutes with list sums. -/
theorem symRetagM_list_sum {Y Y' : TargetRanges (symDagger d e)} (l : List (Y ⟶ Y')) :
    symRetagM h l.sum = (l.map (symRetagM h)).sum :=
  map_list_sum (symRetagHom h Y Y') l

/-- Retagging sends associators to associators. -/
theorem symRetagM_associator_hom (Y₁ Y₂ Y₃ : TargetRanges (symDagger d e)) :
    symRetagM h (α_ Y₁ Y₂ Y₃).hom = (α_ (symRetag h Y₁) (symRetag h Y₂) (symRetag h Y₃)).hom := rfl

/-- Retagging sends inverse associators to inverse associators. -/
theorem symRetagM_associator_inv (Y₁ Y₂ Y₃ : TargetRanges (symDagger d e)) :
    symRetagM h (α_ Y₁ Y₂ Y₃).inv = (α_ (symRetag h Y₁) (symRetag h Y₂) (symRetag h Y₃)).inv := rfl

/-- Retagging sends left unitors to left unitors. -/
theorem symRetagM_leftUnitor_hom (Y : TargetRanges (symDagger d e)) :
    symRetagM h (λ_ Y).hom = (λ_ (symRetag h Y)).hom := rfl

/-- Retagging sends inverse left unitors to inverse left unitors. -/
theorem symRetagM_leftUnitor_inv (Y : TargetRanges (symDagger d e)) :
    symRetagM h (λ_ Y).inv = (λ_ (symRetag h Y)).inv := rfl

/-- Retagging sends right unitors to right unitors. -/
theorem symRetagM_rightUnitor_hom (Y : TargetRanges (symDagger d e)) :
    symRetagM h (ρ_ Y).hom = (ρ_ (symRetag h Y)).hom := rfl

/-- Retagging sends inverse right unitors to inverse right unitors. -/
theorem symRetagM_rightUnitor_inv (Y : TargetRanges (symDagger d e)) :
    symRetagM h (ρ_ Y).inv = (ρ_ (symRetag h Y)).inv := rfl

/-! ### Half-braidings and orthogonal decompositions -/

/-- **A half-braiding of a retagged range gives a half-braiding of the range**: the half-braiding through the retagged
ranges, read back. -/
def HalfBraiding.symUnretag {A : TargetRanges (symDagger d e)}
    (H : HalfBraiding (DaggerKaroubi.monoidalDagger (symDagger d e')) (symRetag h A)) :
    HalfBraiding (DaggerKaroubi.monoidalDagger (symDagger d e)) A where
  hb Y := symUnretagM h (Y := A ⊗ Y) (Y' := Y ⊗ A) (H.hb (symRetag h Y))
  natural f := symRetagM_injective h (H.natural (symRetagM h f))
  tensor Y Y' := symRetagM_injective h (H.tensor (symRetag h Y) (symRetag h Y'))
  unit := symRetagM_injective h H.unit
  unitary Y := symRetagM_injective h (H.unitary (symRetag h Y))
  unitary' Y := symRetagM_injective h (H.unitary' (symRetag h Y))

/-- **An orthogonal decomposition of a retagged range into retagged summands gives one of the range.** -/
def OrthDecomp.symUnretag {X : TargetRanges (symDagger d e)} {n : ℕ} {A : Fin n → TargetRanges (symDagger d e)}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e')) (symRetag h X) n (fun j => symRetag h (A j))) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger d e)) X n A where
  ι j := symUnretagM h (O.ι j)
  iso j := symRetagM_injective h (O.iso j)
  orth j k hjk := symRetagM_injective h (O.orth j k hjk)
  total := symRetagM_injective h ((symRetagM_sum h _ _).trans O.total)

/-! ### Remainders, words and decompositions -/

variable {κ Λ : Type}

/-- Retagging a remainder object gives the remainder object of the retagged letters. -/
theorem symRetag_rem (R : κ → TargetRanges (symDagger d e)) :
    ∀ i : Option κ, symRetag h (rem R i) = rem (fun j => symRetag h (R j)) i
  | none => rfl
  | some _ => rfl

/-- Retagging a realized word gives the realized word of the retagged letters. -/
theorem symRetag_real (D : Λ → TargetRanges (symDagger d e)) :
    ∀ V : Word Λ, symRetag h (real D V) = real (fun a => symRetag h (D a)) V
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by
    change symRetag h (real D U) ⊗ symRetag h (real D V) = real _ U ⊗ real _ V
    rw [symRetag_real D U, symRetag_real D V]

variable {R : κ → TargetRanges (symDagger d e)} {D : Λ → TargetRanges (symDagger d e)}

/-- The domain of a block of a retagged decomposition. -/
theorem symRetag_dom (i : Option κ) (l : κ) :
    rem (fun j => symRetag h (R j)) i ⊗ gl (fun j => symRetag h (R j)) (fun a => symRetag h (D a)) (.inr l) =
      symRetag h (rem R i ⊗ gl R D (.inr l)) := by
  change _ = symRetag h (rem R i) ⊗ symRetag h (R l)
  rw [symRetag_rem]

/-- The target of a block of a retagged decomposition. -/
theorem symRetag_cod (k : Option κ) (V : Word Λ) :
    normal (fun j => symRetag h (R j)) (fun a => symRetag h (D a)) k V = symRetag h (normal R D k V) := by
  change _ = symRetag h (rem R k) ⊗ symRetag h (real D V)
  rw [symRetag_rem, symRetag_real]

/-- **A block of a retagged decomposition read back.** -/
def symUnretagBlock (i : Option κ) (l : κ)
    (x : Block (fun j => symRetag h (R j)) (fun a => symRetag h (D a))
      (rem (fun j => symRetag h (R j)) i ⊗ gl (fun j => symRetag h (R j)) (fun a => symRetag h (D a)) (.inr l))) :
    Block R D (rem R i ⊗ gl R D (.inr l)) :=
  ⟨x.1, x.2.1, symUnretagM h (eqToHom (symRetag_dom h i l).symm ≫ x.2.2 ≫ eqToHom (symRetag_cod h x.1 x.2.1))⟩

/-- **A decomposition of the products of retagged remainders, read back.** -/
def Decompositions.symUnretag
    (E : Decompositions κ Λ (fun j => symRetag h (R j)) (fun a => symRetag h (D a))) : Decompositions κ Λ R D where
  blocks i l := (E.blocks i l).map (symUnretagBlock h i l)

/-- Untagging isometric decompositions of retagged data gives isometric decompositions. -/
theorem Decompositions.symUnretag_isometric
    {E : Decompositions κ Λ (fun j => symRetag h (R j)) (fun a => symRetag h (D a))}
    (hE : E.Isometric (DaggerKaroubi.monoidalDagger (symDagger d e'))) :
    (Decompositions.symUnretag h E).Isometric (DaggerKaroubi.monoidalDagger (symDagger d e)) := by
  intro i l
  have hl := hE i l
  unfold IsIsometryList at hl ⊢
  apply symRetagM_injective h
  rw [symRetagM_list_sum, symRetagM_id]
  change ((((E.blocks i l).map (symUnretagBlock h i l)).map fun p =>
    p.2.2 ≫ (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint p.2.2).map (symRetagM h)).sum = _
  simp only [List.map_map, Function.comp_def]
  have e : ∀ x ∈ E.blocks i l, symRetagM h ((symUnretagBlock h i l x).2.2 ≫
      (DaggerKaroubi.monoidalDagger (symDagger d e)).adjoint (symUnretagBlock h i l x).2.2) =
      eqToHom (symRetag_dom h i l).symm ≫
        (x.2.2 ≫ (DaggerKaroubi.monoidalDagger (symDagger d e')).adjoint x.2.2) ≫ eqToHom (symRetag_dom h i l) := by
    intro x _
    change (eqToHom (symRetag_dom h i l).symm ≫ x.2.2 ≫ eqToHom (symRetag_cod h x.1 x.2.1)) ≫
      (DaggerKaroubi.monoidalDagger (symDagger d e')).adjoint
        (eqToHom (symRetag_dom h i l).symm ≫ x.2.2 ≫ eqToHom (symRetag_cod h x.1 x.2.1)) = _
    rw [(DaggerKaroubi.monoidalDagger (symDagger d e')).adjoint_comp,
      (DaggerKaroubi.monoidalDagger (symDagger d e')).adjoint_comp, adjoint_eqToHom, adjoint_eqToHom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [List.map_congr_left e, list_sum_conj, hl, Category.id_comp, eqToHom_trans, eqToHom_refl]

/-- Untagging keeps the number of blocks. -/
theorem Decompositions.symUnretag_length
    (E : Decompositions κ Λ (fun j => symRetag h (R j)) (fun a => symRetag h (D a))) (i : Option κ) (l : κ) :
    ((Decompositions.symUnretag h E).blocks i l).length = (E.blocks i l).length := List.length_map _

/-- Every block of the untagged decomposition comes from a block of the retagged one. -/
theorem Decompositions.mem_symUnretag
    {E : Decompositions κ Λ (fun j => symRetag h (R j)) (fun a => symRetag h (D a))} {i : Option κ} {l : κ}
    {x : Block R D (rem R i ⊗ gl R D (.inr l))} (hx : x ∈ (Decompositions.symUnretag h E).blocks i l) :
    ∃ y ∈ E.blocks i l, x.1 = y.1 ∧ x.2.1 = y.2.1 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y, hy, rfl, rfl⟩

end Retag

end SymPlGH.Decision.Spaces.Pair
