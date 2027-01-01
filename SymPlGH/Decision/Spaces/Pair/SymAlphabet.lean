module

public import SymPlGH.Decision.Spaces.Pair.SymCentral

/-!
# The flattened alphabet of the pair setup of a corner

See Section 44 and Lemma 43.6. The alphabet of the pair
setup of the corner of `o` — the letters `D`, `D̄` with their cups, the restricted remainders with their duals and the
isometric decompositions of the products of two remainders — flattened into the ranges of the symmetric ranges of
`o`, where the unit of the corner is the range of `o` in the unit. The cups of the letters flatten through the
projection of the unit (`flat_conjugateCups`, `flat_exchanged`). The remainder of the index `none` is the unit itself,
paired with itself (`flatPairRemO`); a word of letters is read through the inclusions of the flattened unit for its
empty words (`realι`), so the flattened decompositions are isometric (`flatDecomp_isometric`) with the words and the
numbers of blocks of the corner. The functionals and the finite dimension of the symmetric ranges come from those of
the category (`symRowState`, `sym_finiteDimensional`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

local notation "dE" => DaggerKaroubi.monoidalDagger (symDagger d o)
local notation "dC" => DaggerKaroubi.monoidalDagger (Corner.dagger (d := d) (o := o))

/-! ### Functionals and finite dimension -/

/-- **The functionals of the symmetric ranges**: those of the underlying ranges. -/
def symRowState (rows : ∀ X : C, d.toComplexDagger.RowState X) (X : SymRanges d o) :
    (symDagger d o).toComplexDagger.RowState X where
  functional := (rangeRowState X.obj (rows X.obj.obj.X)).functional ∘ₗ
    { toFun := fun f : X ⟶ X => f.hom
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  hermitian a := (rangeRowState X.obj (rows X.obj.obj.X)).hermitian a.hom
  positive Y f := (rangeRowState X.obj (rows X.obj.obj.X)).positive Y.obj f.hom
  faithful Y f hf := (SymRange d o).ι.map_injective
    ((rangeRowState X.obj (rows X.obj.obj.X)).faithful Y.obj f.hom hf)

/-- When the hom spaces of the ambient category are finite-dimensional, so are those of the
    symmetric ranges. -/
theorem sym_finiteDimensional (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) (X Y : SymRanges d o) :
    FiniteDimensional ℂ (X ⟶ Y) :=
  haveI := range_finiteDimensional d.toComplexDagger fin X.obj Y.obj
  FiniteDimensional.of_injective
    ({ toFun := fun f : X ⟶ Y => f.hom
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (X ⟶ Y) →ₗ[ℂ] (X.obj ⟶ Y.obj))
    (SymRange d o).ι.map_injective

/-! ### Flattened arrows between tensor products -/

variable (o) in
/-- A flattened arrow between tensor products of ranges of the corner, between the tensor products of the flattened
ranges. -/
def flatMt {X X' Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (f : X ⊗ X' ⟶ Y ⊗ Y') :
    flatR o X ⊗ flatR o X' ⟶ flatR o Y ⊗ flatR o Y' :=
  flatM o f

/-- Flattening two-letter maps preserves composition. -/
theorem flatMt_comp {X X' Y Y' Z Z' : TargetRanges (Corner.dagger (d := d) (o := o))} (f : X ⊗ X' ⟶ Y ⊗ Y')
    (g : Y ⊗ Y' ⟶ Z ⊗ Z') : flatMt o f ≫ flatMt o g = flatMt o (f ≫ g) := rfl

/-- Flattening two-letter maps commutes with adjoints. -/
theorem flatMt_adjoint {X X' Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (f : X ⊗ X' ⟶ Y ⊗ Y') :
    (dE).adjoint (flatMt o f) = flatMt o ((dC).adjoint f) := rfl

/-- Flattening two-letter maps preserves identities. -/
theorem flatMt_id (X X' : TargetRanges (Corner.dagger (d := d) (o := o))) :
    flatMt o (𝟙 (X ⊗ X')) = 𝟙 _ := rfl

/-- Flattening two-letter maps commutes with list sums. -/
theorem flatMt_sum {X X' Y Y' : TargetRanges (Corner.dagger (d := d) (o := o))} (l : List (X ⊗ X' ⟶ Y ⊗ Y')) :
    flatMt o l.sum = (l.map (flatMt o)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    rfl

variable (o) in
/-- The flattening as an additive map. -/
def flatMHom (X Y : TargetRanges (Corner.dagger (d := d) (o := o))) : (X ⟶ Y) →+ (flatR o X ⟶ flatR o Y) where
  toFun := flatM o
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Flattening maps commutes with finite sums. -/
theorem flatM_sum {X Y : TargetRanges (Corner.dagger (d := d) (o := o))} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) : flatM o (∑ j ∈ s, f j) = ∑ j ∈ s, flatM o (f j) :=
  map_sum (flatMHom o X Y) f s

variable (o) in
/-- **The flattening of an orthogonal decomposition of a range of the corner.** -/
def flatOrthDecomp {X : TargetRanges (Corner.dagger (d := d) (o := o))} {n : ℕ}
    {A : Fin n → TargetRanges (Corner.dagger (d := d) (o := o))} (O : OrthDecomp dC X n A) :
    OrthDecomp dE (flatR o X) n (fun j => flatR o (A j)) where
  ι j := flatM o (O.ι j)
  iso j := congrArg (flatM o) (O.iso j)
  orth j k h := congrArg (flatM o) (O.orth j k h)
  total := (flatM_sum Finset.univ _).symm.trans (congrArg (flatM o) O.total)

/-- A list sum conjugated by two arrows. -/
theorem list_sum_conj {M : Type*} [Category M] [Preadditive M] {X Y : M} (a : X ⟶ Y) (b : Y ⟶ X) {ι : Type*}
    (l : List ι) (g : ι → (Y ⟶ Y)) : (l.map fun x => a ≫ g x ≫ b).sum = a ≫ (l.map g).sum ≫ b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, Preadditive.add_comp, Preadditive.comp_add]

/-! ### Remainders and words of the flattened alphabet -/

variable (o) in
/-- The projection of a remainder of the flattened alphabet onto the flattened remainder. -/
def flatRemπ {κ : Type} (R : κ → TargetRanges (Corner.dagger (d := d) (o := o))) :
    ∀ i : Option κ, rem (fun j => flatR o (R j)) i ⟶ flatR o (rem R i)
  | none => flatUnitπ o
  | some _ => 𝟙 _

variable (o) in
/-- The inclusion of a flattened remainder into the remainder of the flattened alphabet. -/
def flatRemι {κ : Type} (R : κ → TargetRanges (Corner.dagger (d := d) (o := o))) :
    ∀ i : Option κ, flatR o (rem R i) ⟶ rem (fun j => flatR o (R j)) i
  | none => flatUnitι o
  | some _ => 𝟙 _

/-- The adjoint flattened remainder projection is the flattened remainder inclusion. -/
theorem flatRemπ_adjoint {κ : Type} (R : κ → TargetRanges (Corner.dagger (d := d) (o := o))) :
    ∀ i, (dE).adjoint (flatRemπ o R i) = flatRemι o R i
  | none => flatUnitπ_adjoint
  | some _ => (dE).adjoint_id _

/-- The flattened remainder inclusion is an isometry. -/
theorem flatRemι_iso {κ : Type} (R : κ → TargetRanges (Corner.dagger (d := d) (o := o))) :
    ∀ i, flatRemι o R i ≫ (dE).adjoint (flatRemι o R i) = 𝟙 _
  | none => by
    change flatUnitι o ≫ (dE).adjoint (flatUnitι o) = 𝟙 _
    rw [flatUnitι_adjoint, flatUnitι_π]
  | some _ => by
    change 𝟙 _ ≫ (dE).adjoint (𝟙 _) = 𝟙 _
    rw [(dE).adjoint_id, Category.comp_id]

/-- The projection and inclusion of a remainder do not see a flattened range on their right. -/
theorem flatRemπι_whiskerRight {κ : Type} (R : κ → TargetRanges (Corner.dagger (d := d) (o := o))) :
    ∀ (i : Option κ) (Y : TargetRanges (Corner.dagger (d := d) (o := o))),
      (flatRemπ o R i ≫ flatRemι o R i) ▷ flatR o Y = 𝟙 _
  | none, Y => by
    change (flatUnitπ o ≫ flatUnitι o) ▷ flatR o Y = 𝟙 _
    exact (cancel_epi (λ_ (flatR o Y)).inv).1 (by rw [flatR_unit_left, Category.comp_id])
  | some _, _ => by
    change (𝟙 _ ≫ 𝟙 _) ▷ _ = 𝟙 _
    rw [Category.comp_id, MonoidalCategory.id_whiskerRight]

variable (o) in
/-- The inclusion of a flattened word into the word of the flattened letters. -/
def realι {Λ : Type} (D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))) :
    ∀ V : Word Λ, flatR o (real D V) ⟶ real (fun a => flatR o (D a)) V
  | .empty => flatUnitι o
  | .letter _ => 𝟙 _
  | .tensor U V => realι D U ⊗ₘ realι D V

/-- The flattened realized word inclusion is an isometry. -/
theorem realι_iso {Λ : Type} (D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))) :
    ∀ V : Word Λ, realι o D V ≫ (dE).adjoint (realι o D V) = 𝟙 _
  | .empty => by
    change flatUnitι o ≫ (dE).adjoint (flatUnitι o) = 𝟙 _
    rw [flatUnitι_adjoint, flatUnitι_π]
  | .letter _ => by
    change 𝟙 _ ≫ (dE).adjoint (𝟙 _) = 𝟙 _
    rw [(dE).adjoint_id, Category.comp_id]
  | .tensor U V => by
    change (realι o D U ⊗ₘ realι o D V) ≫ (dE).adjoint (realι o D U ⊗ₘ realι o D V) = 𝟙 _
    rw [DaggerKaroubi.adjoint_tensor, tensorHom_comp_tensorHom, realι_iso D U, realι_iso D V, id_tensorHom_id]

/-! ### The flattened decompositions -/

variable (o) in
/-- **A flattened block**: the arrow of the block between the readings of the flattened alphabet. -/
def flatBlock {κ Λ : Type} (R : κ → TargetRanges (Corner.dagger (d := d) (o := o)))
    (D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))) (i : Option κ) (l : κ)
    (x : Block R D (rem R i ⊗ gl R D (.inr l))) :
    Block (fun j => flatR o (R j)) (fun a => flatR o (D a))
      (rem (fun j => flatR o (R j)) i ⊗ gl (fun j => flatR o (R j)) (fun a => flatR o (D a)) (.inr l)) :=
  ⟨x.1, x.2.1, flatRemπ o R i ▷ flatR o (R l) ≫ flatMt o x.2.2 ≫ (flatRemι o R x.1 ⊗ₘ realι o D x.2.1)⟩

variable (o) in
/-- **The flattened decompositions** of the products of two remainders. -/
def flatDecomp {κ Λ : Type} {R : κ → TargetRanges (Corner.dagger (d := d) (o := o))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))} (E : Decompositions κ Λ R D) :
    Decompositions κ Λ (fun j => flatR o (R j)) (fun a => flatR o (D a)) where
  blocks i l := (E.blocks i l).map (flatBlock o R D i l)

/-- The Gram map of a flattened block is the flattened Gram map of the block between the remainder
    projections. -/
theorem flatBlock_iso {κ Λ : Type} {R : κ → TargetRanges (Corner.dagger (d := d) (o := o))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))} {i : Option κ} {l : κ}
    (x : Block R D (rem R i ⊗ gl R D (.inr l))) :
    (flatBlock o R D i l x).2.2 ≫ (dE).adjoint (flatBlock o R D i l x).2.2 =
      flatRemπ o R i ▷ flatR o (R l) ≫ flatMt o (x.2.2 ≫ (dC).adjoint x.2.2) ≫
        (dE).adjoint (flatRemπ o R i) ▷ flatR o (R l) := by
  change (flatRemπ o R i ▷ flatR o (R l) ≫ flatMt o x.2.2 ≫ (flatRemι o R x.1 ⊗ₘ realι o D x.2.1)) ≫
    (dE).adjoint (flatRemπ o R i ▷ flatR o (R l) ≫ flatMt o x.2.2 ≫ (flatRemι o R x.1 ⊗ₘ realι o D x.2.1)) = _
  rw [(dE).adjoint_comp, (dE).adjoint_comp, (dE).adjoint_whiskerRight, DaggerKaroubi.adjoint_tensor,
    flatMt_adjoint]
  simp only [Category.assoc]
  rw [← Category.assoc (flatRemι o R x.1 ⊗ₘ realι o D x.2.1), tensorHom_comp_tensorHom, flatRemι_iso, realι_iso,
    id_tensorHom_id, Category.id_comp, ← Category.assoc (flatMt o x.2.2), flatMt_comp]

/-- **The flattened decompositions are isometric.** -/
theorem flatDecomp_isometric {κ Λ : Type} {R : κ → TargetRanges (Corner.dagger (d := d) (o := o))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))} {E : Decompositions κ Λ R D} (hE : E.Isometric dC) :
    (flatDecomp o E).Isometric dE := by
  intro i l
  have h := hE i l
  unfold IsIsometryList at h ⊢
  have e : ((E.blocks i l).map (flatBlock o R D i l)).map (fun p => p.2.2 ≫ (dE).adjoint p.2.2) =
      (E.blocks i l).map (fun x => flatRemπ o R i ▷ flatR o (R l) ≫ flatMt o (x.2.2 ≫ (dC).adjoint x.2.2) ≫
        (dE).adjoint (flatRemπ o R i) ▷ flatR o (R l)) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => flatBlock_iso x
  have e2 : ((E.blocks i l).map (fun x => flatMt o (x.2.2 ≫ (dC).adjoint x.2.2))).sum =
      flatMt o (((E.blocks i l).map (fun x => x.2.2 ≫ (dC).adjoint x.2.2)).sum) := by
    rw [flatMt_sum, List.map_map]
    rfl
  change (((E.blocks i l).map (flatBlock o R D i l)).map (fun p => p.2.2 ≫ (dE).adjoint p.2.2)).sum = 𝟙 _
  rw [e, list_sum_conj (flatRemπ o R i ▷ flatR o (R l)) ((dE).adjoint (flatRemπ o R i) ▷ flatR o (R l)) (E.blocks i l)
    (fun x => flatMt o (x.2.2 ≫ (dC).adjoint x.2.2)), e2, h, flatMt_id, Category.id_comp,
    ← MonoidalCategory.comp_whiskerRight, flatRemπ_adjoint]
  exact flatRemπι_whiskerRight R i (R l)

/-- The flattened decomposition has as many blocks as the original one. -/
theorem length_flatDecomp {κ Λ : Type} {R : κ → TargetRanges (Corner.dagger (d := d) (o := o))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))} (E : Decompositions κ Λ R D) (i : Option κ) (l : κ) :
    ((flatDecomp o E).blocks i l).length = (E.blocks i l).length :=
  List.length_map _

/-- Every block of the flattened decomposition comes from a block of the original one. -/
theorem mem_flatDecomp {κ Λ : Type} {R : κ → TargetRanges (Corner.dagger (d := d) (o := o))}
    {D : Λ → TargetRanges (Corner.dagger (d := d) (o := o))} {E : Decompositions κ Λ R D} {i : Option κ} {l : κ}
    {x : Block (fun j => flatR o (R j)) (fun a => flatR o (D a))
      (rem (fun j => flatR o (R j)) i ⊗ gl (fun j => flatR o (R j)) (fun a => flatR o (D a)) (.inr l))}
    (hx : x ∈ (flatDecomp o E).blocks i l) : ∃ y ∈ E.blocks i l, x.2.1 = y.2.1 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y, hy, rfl⟩

/-! ### The flattened alphabet of the pair setup -/

namespace PairSetup

variable {Λ : Type} {Zl : Λ → TargetRanges d}
  (U : PairSetup (Corner.dagger (d := d) (o := o)) (fun l => cmp o (Zl l)))
  {Γ : Type} [Fintype Γ] (lt : Γ → Λ) (sums : HasOrthSums (Corner.dagger (d := d) (o := o)))

/-- **The flattened cups of `D` are exchanged** by the flattened half-braiding of `D`. -/
theorem flat_exchanged :
    (flatPair o (U.letterPair lt sums)).s ≫ (flatLetters o (U.pairLetters lt sums)).hb true
      (flatR o (U.letter lt sums false)) = (flatPair o (U.letterPair lt sums)).r := by
  rw [flatLetters_hb]
  exact (Category.assoc _ _ _).trans (congrArg (fun g => flatUnitπ o ≫ flatM o g) (U.letter_exchanged lt sums))

/-- **The exact pairings of the words of the flattened letters** with their duals. -/
@[instance_reducible]
def flatPairD : (V : Word Bool) →
    ExactPairing (real (fun b => flatR o (U.letter lt sums b)) (dualD V))
      (real (fun b => flatR o (U.letter lt sums b)) V)
  | .empty => exactPairingUnit
  | .letter true => (flatPair o (U.letterPair lt sums)).dualPair.exactPairing
  | .letter false => (flatPair o (U.letterPair lt sums)).exactPairing
  | .tensor X Y =>
    letI := flatPairD X
    letI := flatPairD Y
    ExactPairing.tensor (X₁ := real (fun b => flatR o (U.letter lt sums b)) (dualD Y))
      (X₂ := real (fun b => flatR o (U.letter lt sums b)) (dualD X))
      (Y₁ := real (fun b => flatR o (U.letter lt sums b)) Y) (Y₂ := real (fun b => flatR o (U.letter lt sums b)) X)

variable [LinearOrder Γ] (Pc : Γ → TargetRanges d) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))

/-- **The duals of the flattened restricted remainders**, the unit at the index `none`. -/
def flatDualRemO : Option (Finset Γ × Bool) → TargetRanges (symDagger d o)
  | none => 𝟙_ _
  | some x => flatR o (U.dualRemO lt sums Pc selfDual (some x))

/-- **The exact pairings of the flattened restricted remainders with their duals.** -/
@[instance_reducible]
def flatPairRemO : ∀ i : Option (Finset Γ × Bool),
    ExactPairing (U.flatDualRemO lt sums Pc selfDual i) (rem (fun x => flatR o (U.remObjO lt sums Pc x)) i)
  | none => exactPairingUnit
  | some x => (flatPair o (U.remPairO lt sums Pc selfDual (some x))).dualPair.exactPairing

end PairSetup

end SymPlGH.Decision.Spaces.Pair
