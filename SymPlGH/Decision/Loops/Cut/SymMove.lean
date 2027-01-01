module

public import SymPlGH.Decision.Loops.Cut.WrapPres
public import SymPlGH.Decision.Spaces.Pair.CornerSum
public import SymPlGH.Decision.Spaces.Pair.SymRetag

/-!
# The symmetric ranges of the sum of the corners of `T_c` inside those of the natural category (Section 44)

Theorem 44.4 (in the actual corner at `o` the full target `T = o T_c o` is used) with Section 44 (the graded
test over the resulting sum of corners, with one chosen unit in each component of the target).

`T_c` is a full monoidal subcategory of the natural category with the same unit, so a unit endomorphism `e` of `T_c`
is one of the natural category (`e.hom`) and a symmetric range of `e` in `T_c` is a symmetric range of `e.hom` in the
natural category (`symMove`), with the same idempotent; arrows are the same arrows (`symMoveMap`), every arrow between
moved ranges is moved (`symMove_full`), so bounded expressions of all maps of bounded length move to the moved
generators (`genAll_symMove`) and orthogonal decompositions move (`OrthDecomp.symMove`).

For a family of unit projections `oN` of the natural category, the sum of their images in `T_c` is the sum of the
units (`oSum_tcUnit_hom`), and when they are pairwise orthogonal a range absorbed by one of them is a symmetric range
of that sum (`symRange_tcSum`). When they are separated there (`CornerSep`), their images in `T_c` are separated
(`CornerSep.tcUnit`), and a range of the corner of `T_c` flattened into the sum and moved is the moved range flattened
into the natural category (`symMove_flatS`; the flattening into the symmetric ranges of any unit endomorphism under
which the absorbed ranges are symmetric is `flatSAt`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

/-! ### Flattening into the symmetric ranges of any unit endomorphism -/

section Flat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- **The flattening of a range of the corner of `o_κ` into the symmetric ranges of a unit endomorphism `e`** under
which the ranges absorbed by `o_κ` are symmetric: its idempotent on its corner object (`flatS` at `e = oSum o`). -/
abbrev flatSAt {d : MonoidalDagger C} {ι : Type} {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]
    (e : 𝟙_ C ⟶ 𝟙_ C) (h : ∀ κ (X : TargetRanges d), Absorbs d (o κ) X → SymRange d e X) (κ : ι)
    (Y : TargetRanges (Corner.dagger (d := d) (o := o κ))) : TargetRanges (symDagger d e) :=
  ⟨⟨⟨Y.obj.X.obj, h κ _ Y.obj.X.property⟩, ObjectProperty.homMk Y.obj.p.hom,
      ObjectProperty.hom_ext _ (congrArg (fun f => f.hom) Y.obj.idem)⟩,
    ObjectProperty.hom_ext _ (congrArg (fun f => f.hom)
      (show (Corner.dagger (d := d) (o := o κ)).adjoint Y.obj.p = Y.obj.p from Y.property))⟩

end Flat

/-! ### The move -/

section Move

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)}

/-- Moving the left action of a unit on a range gives the left action of its underlying unit. -/
theorem tcRangeMap_lact (e : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    (Y : TargetRanges (tcDagger Xs gens)) :
    tcRangeMap (lact (unitK (tcDagger Xs gens) e) Y) = lact (unitK (naturalDagger Xs) e.hom) (tcRange Y) := rfl

/-- Moving the right action of a unit on a range gives the right action of its underlying unit. -/
theorem tcRangeMap_ract (e : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))
    (Y : TargetRanges (tcDagger Xs gens)) :
    tcRangeMap (ract (unitK (tcDagger Xs gens) e) Y) = ract (unitK (naturalDagger Xs) e.hom) (tcRange Y) := rfl

/-- **A symmetric range of `T_c` is a symmetric range of the natural category.** -/
theorem symRange_tcRange {e : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
    {Y : TargetRanges (tcDagger Xs gens)} (h : SymRange (tcDagger Xs gens) e Y) :
    SymRange (naturalDagger Xs) e.hom (tcRange Y) := by
  change lact (unitK (naturalDagger Xs) e.hom) (tcRange Y) = ract (unitK (naturalDagger Xs) e.hom) (tcRange Y)
  rw [← tcRangeMap_lact, ← tcRangeMap_ract]
  exact congrArg tcRangeMap h

variable (e : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens))

/-- A symmetric range of `T_c` as an object of the symmetric ranges of the natural category. -/
abbrev symMoveObj (X : SymRanges (tcDagger Xs gens) e) : SymRanges (naturalDagger Xs) e.hom :=
  ⟨tcRange X.obj, symRange_tcRange X.property⟩

/-- A map of symmetric ranges of `T_c` as a map of symmetric ranges of the natural category. -/
abbrev symMoveObjMap {X X' : SymRanges (tcDagger Xs gens) e} (f : X ⟶ X') : symMoveObj e X ⟶ symMoveObj e X' :=
  ObjectProperty.homMk (tcRangeMap f.hom)

/-- Moving symmetric ranges preserves composition of object maps. -/
theorem symMoveObjMap_comp {X X' X'' : SymRanges (tcDagger Xs gens) e} (f : X ⟶ X') (g : X' ⟶ X'') :
    symMoveObjMap e (f ≫ g) = symMoveObjMap e f ≫ symMoveObjMap e g := rfl

/-- Moving symmetric ranges commutes with adjoints of object maps. -/
theorem symMoveObjMap_adjoint {X X' : SymRanges (tcDagger Xs gens) e} (f : X ⟶ X') :
    symMoveObjMap e ((symDagger (tcDagger Xs gens) e).adjoint f) =
      (symDagger (naturalDagger Xs) e.hom).adjoint (symMoveObjMap e f) := rfl

/-- **A symmetric range of `T_c` as a symmetric range of the natural category**: the same idempotent. -/
def symMove (Y : TargetRanges (symDagger (tcDagger Xs gens) e)) : TargetRanges (symDagger (naturalDagger Xs) e.hom) :=
  ⟨⟨symMoveObj e Y.obj.X, symMoveObjMap e Y.obj.p, by rw [← symMoveObjMap_comp, Y.obj.idem]⟩,
    show (symDagger (naturalDagger Xs) e.hom).adjoint (symMoveObjMap e Y.obj.p) = symMoveObjMap e Y.obj.p by
      rw [← symMoveObjMap_adjoint]
      exact congrArg (symMoveObjMap e) (show (symDagger (tcDagger Xs gens) e).adjoint Y.obj.p = Y.obj.p from
        Y.property)⟩

/-- **A map of symmetric ranges of `T_c`, moved**: the same arrow. -/
def symMoveMap {Y Y' : TargetRanges (symDagger (tcDagger Xs gens) e)} (f : Y ⟶ Y') : symMove e Y ⟶ symMove e Y' :=
  ObjectProperty.homMk ⟨symMoveObjMap e f.hom.f, by
    change symMoveObjMap e Y.obj.p ≫ symMoveObjMap e f.hom.f ≫ symMoveObjMap e Y'.obj.p = _
    rw [← symMoveObjMap_comp, ← symMoveObjMap_comp, f.hom.comm]⟩

/-- Moving symmetric ranges preserves identities. -/
theorem symMoveMap_id (Y : TargetRanges (symDagger (tcDagger Xs gens) e)) : symMoveMap e (𝟙 Y) = 𝟙 _ := rfl

/-- Moving symmetric ranges preserves composition. -/
theorem symMoveMap_comp {Y Y' Y'' : TargetRanges (symDagger (tcDagger Xs gens) e)} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    symMoveMap e (f ≫ g) = symMoveMap e f ≫ symMoveMap e g := rfl

/-- Moving symmetric ranges preserves tensor products of maps. -/
theorem symMoveMap_tensor {Y₁ Y₂ Y₃ Y₄ : TargetRanges (symDagger (tcDagger Xs gens) e)} (f : Y₁ ⟶ Y₂)
    (g : Y₃ ⟶ Y₄) : symMoveMap e (f ⊗ₘ g) = symMoveMap e f ⊗ₘ symMoveMap e g := rfl

/-- Moving symmetric ranges commutes with adjoints. -/
theorem symMoveMap_adjoint {Y Y' : TargetRanges (symDagger (tcDagger Xs gens) e)} (f : Y ⟶ Y') :
    symMoveMap e ((DaggerKaroubi.monoidalDagger (symDagger (tcDagger Xs gens) e)).adjoint f) =
      (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Xs) e.hom)).adjoint (symMoveMap e f) := rfl

/-- Moving symmetric ranges sends associators to associators. -/
theorem symMoveMap_associator (Y₁ Y₂ Y₃ : TargetRanges (symDagger (tcDagger Xs gens) e)) :
    symMoveMap e (α_ Y₁ Y₂ Y₃).hom = (α_ (symMove e Y₁) (symMove e Y₂) (symMove e Y₃)).hom := rfl

/-- Moving symmetric ranges sends left unitors to left unitors. -/
theorem symMoveMap_leftUnitor (Y : TargetRanges (symDagger (tcDagger Xs gens) e)) :
    symMoveMap e (λ_ Y).hom = (λ_ (symMove e Y)).hom := rfl

/-- Moving symmetric ranges sends right unitors to right unitors. -/
theorem symMoveMap_rightUnitor (Y : TargetRanges (symDagger (tcDagger Xs gens) e)) :
    symMoveMap e (ρ_ Y).hom = (ρ_ (symMove e Y)).hom := rfl

/-- Moving symmetric ranges is additive. -/
theorem symMoveMap_add {Y Y' : TargetRanges (symDagger (tcDagger Xs gens) e)} (f g : Y ⟶ Y') :
    symMoveMap e (f + g) = symMoveMap e f + symMoveMap e g := rfl

/-- Moving symmetric ranges commutes with scalars. -/
theorem symMoveMap_smul {Y Y' : TargetRanges (symDagger (tcDagger Xs gens) e)} (c : ℂ) (f : Y ⟶ Y') :
    symMoveMap e (c • f) = c • symMoveMap e f := rfl

/-- Moving symmetric ranges preserves zero. -/
theorem symMoveMap_zero {Y Y' : TargetRanges (symDagger (tcDagger Xs gens) e)} :
    symMoveMap e (0 : Y ⟶ Y') = 0 := rfl

/-- Moving symmetric ranges commutes with finite sums. -/
theorem symMoveMap_sum {Y Y' : TargetRanges (symDagger (tcDagger Xs gens) e)} {ι : Type*} (s : Finset ι)
    (f : ι → (Y ⟶ Y')) : symMoveMap e (∑ i ∈ s, f i) = ∑ i ∈ s, symMoveMap e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, symMoveMap_add, ih]

/-- A map of ranges of the natural category between ranges of `T_c` is a map of ranges of `T_c` (`T_c` is a full
subcategory). -/
theorem tcRangeMap_full {A B : TargetRanges (tcDagger Xs gens)} (g : tcRange A ⟶ tcRange B) :
    ∃ f : A ⟶ B, tcRangeMap f = g :=
  ⟨ObjectProperty.homMk ⟨ObjectProperty.homMk g.hom.f, ObjectProperty.hom_ext _ g.hom.comm⟩, rfl⟩

/-- Moving maps of ranges is injective. -/
theorem tcRangeMap_injective {A B : TargetRanges (tcDagger Xs gens)} {f f' : A ⟶ B}
    (h : tcRangeMap f = tcRangeMap f') : f = f' :=
  ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ (ObjectProperty.hom_ext _
    (congrArg (fun k : tcRange A ⟶ tcRange B => k.hom.f) h)))

/-- **Every map between moved ranges is moved** (`T_c` is a full subcategory of the natural category). -/
theorem symMove_full {Y Y' : TargetRanges (symDagger (tcDagger Xs gens) e)} (g : symMove e Y ⟶ symMove e Y') :
    ∃ f : Y ⟶ Y', symMoveMap e f = g := by
  obtain ⟨h, hh⟩ := tcRangeMap_full (A := Y.obj.X.obj) (B := Y'.obj.X.obj) g.hom.f.hom
  refine ⟨ObjectProperty.homMk ⟨ObjectProperty.homMk h, ObjectProperty.hom_ext _ (tcRangeMap_injective ?_)⟩, ?_⟩
  · change tcRangeMap Y.obj.p.hom ≫ tcRangeMap h ≫ tcRangeMap Y'.obj.p.hom = tcRangeMap h
    rw [hh]
    exact congrArg (fun k => k.hom) g.hom.comm
  · apply symRange_hom_ext
    change tcRangeMap h = g.hom.f.hom
    exact hh

/-! ### Moved words, generators and expressions -/

variable {κ Λ : Type} (R : κ → TargetRanges (symDagger (tcDagger Xs gens) e))
  (D : Λ → TargetRanges (symDagger (tcDagger Xs gens) e))

/-- **The reading of a moved word is the moved reading.** -/
theorem real_symMove : ∀ X : Word (Λ ⊕ κ),
    real (gl (fun i => symMove e (R i)) (fun a => symMove e (D a))) X = symMove e (real (gl R D) X)
  | .empty => rfl
  | .letter (.inl _) => rfl
  | .letter (.inr _) => rfl
  | .tensor X Y => by
    rw [real_tensor, real_tensor, real_symMove X, real_symMove Y]
    rfl

/-- **The moved generators.** -/
def symMoveGens (Gs : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)) :
    ∀ X Y : Word (Λ ⊕ κ), Set (real (gl (fun i => symMove e (R i)) (fun a => symMove e (D a))) X ⟶
      real (gl (fun i => symMove e (R i)) (fun a => symMove e (D a))) Y) :=
  fun X Y => {f | ∃ g ∈ Gs X Y,
    f = eqToHom (real_symMove e R D X) ≫ symMoveMap e g ≫ eqToHom (real_symMove e R D Y).symm}

variable {R D}

/-- **A generating expression moves** to one of the same size in the moved generators. -/
theorem genN_symMove {Gs : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} {n : ℕ}
    {X Y : Word (Λ ⊕ κ)} {f : real (gl R D) X ⟶ real (gl R D) Y}
    (h : GenN (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Xs gens) e)) R D Gs n f) :
    GenT (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Xs) e.hom)) (fun i => symMove e (R i))
      (fun a => symMove e (D a)) (symMoveGens e R D Gs) n X Y (real_symMove e R D X) (real_symMove e R D Y)
      (symMoveMap e f) := by
  induction h with
  | gen hg => exact GenN.gen ⟨_, hg, rfl⟩
  | id X =>
    rw [symMoveMap_id]
    exact GenT.id X (real_symMove e R D X)
  | assoc X Y Z =>
    rw [symMoveMap_associator]
    exact GenT.assoc X Y Z (real_symMove e R D X) (real_symMove e R D Y) (real_symMove e R D Z)
      (real_symMove e R D _) (real_symMove e R D _)
  | leftUnitor X =>
    rw [symMoveMap_leftUnitor]
    exact GenT.leftUnitor X (real_symMove e R D X) (real_symMove e R D _)
  | rightUnitor X =>
    rw [symMoveMap_rightUnitor]
    exact GenT.rightUnitor X (real_symMove e R D X) (real_symMove e R D _)
  | comp _ _ ih₁ ih₂ =>
    rw [symMoveMap_comp]
    exact GenT.comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ =>
    rw [symMoveMap_tensor]
    exact GenT.tensor ih₁ ih₂ (real_symMove e R D _) (real_symMove e R D _)
  | adjoint _ ih =>
    rw [symMoveMap_adjoint]
    exact GenT.adjoint ih
  | zero =>
    rw [symMoveMap_zero]
    exact GenT.zero (real_symMove e R D _) (real_symMove e R D _)
  | add _ _ ih₁ ih₂ =>
    rw [symMoveMap_add]
    exact GenT.add ih₁ ih₂
  | smul c _ ih =>
    rw [symMoveMap_smul]
    exact GenT.smul c ih
  | mono _ hmn ih => exact ih.mono hmn

/-- **Bounded expressions of all maps of bounded length move** to the symmetric ranges of the natural category. -/
theorem genAll_symMove {Gs : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)} {E₀ d₀ : ℕ}
    (h : GenAll (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Xs gens) e)) R D Gs E₀ d₀) :
    GenAll (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Xs) e.hom)) (fun i => symMove e (R i))
      (fun a => symMove e (D a)) (symMoveGens e R D Gs) E₀ d₀ := by
  intro X Y hXY f
  obtain ⟨g, hg⟩ := symMove_full e (eqToHom (real_symMove e R D X).symm ≫ f ≫ eqToHom (real_symMove e R D Y))
  have hh := genN_symMove e (h X Y hXY g)
  rw [hg] at hh
  simpa [GenT] using hh

/-- **An orthogonal decomposition moves.** -/
def OrthDecomp.symMove {X : TargetRanges (symDagger (tcDagger Xs gens) e)} {n : ℕ}
    {A : Fin n → TargetRanges (symDagger (tcDagger Xs gens) e)}
    (O : OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (tcDagger Xs gens) e)) X n A) :
    OrthDecomp (DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Xs) e.hom)) (symMove e X) n
      (fun j => symMove e (A j)) where
  ι j := symMoveMap e (O.ι j)
  iso j := (symMoveMap_comp e _ _).symm.trans ((congrArg (symMoveMap e) (O.iso j)).trans (symMoveMap_id e _))
  orth j k hjk := (symMoveMap_comp e _ _).symm.trans ((congrArg (symMoveMap e) (O.orth j k hjk)).trans
    (symMoveMap_zero e))
  total := (symMoveMap_sum e _ _).symm.trans ((congrArg (symMoveMap e) O.total).trans (symMoveMap_id e _))

/-! ### The realizations of the moved ranges -/

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : SymPlGH.Evaluation.Odd.Chains.RefFrobenius K}

end Move

/-! ### Separated families of the natural category -/

section Family

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d}
  {gens : Set (NaturalCat Xs)} {ι : Type}

/-- **Separation in the natural category gives separation in `T_c`**: the objects of `T_c` are natural objects. -/
theorem CornerSep.tcUnit {oN : ι → (𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs))} (h : CornerSep oN) :
    CornerSep (fun c => tcUnit (gens := gens) (oN c)) := fun κ κ' hne X =>
  ObjectProperty.hom_ext _ (h κ κ' hne X.obj)

/-- **The sum of the images in `T_c` of unit endomorphisms is the sum of the endomorphisms.** -/
theorem sum_tcUnit_hom (oN : ι → (𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs))) (s : Finset ι) :
    (∑ c ∈ s, tcUnit (gens := gens) (oN c)).hom = ∑ c ∈ s, oN c := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- **The sum of the images in `T_c` of unit endomorphisms is the sum of the endomorphisms.** -/
theorem oSum_tcUnit_hom [Fintype ι] (oN : ι → (𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs))) :
    (oSum fun c => tcUnit (gens := gens) (oN c)).hom = oSum oN :=
  sum_tcUnit_hom oN Finset.univ

/-- **A range absorbed by one unit of an orthogonal family of the natural category is symmetric for the sum of their
images in `T_c`.** -/
theorem symRange_tcSum [Fintype ι] {oN : ι → (𝟙_ (NaturalCat Xs) ⟶ 𝟙_ (NaturalCat Xs))}
    [∀ c, Fact (UnitProj (naturalDagger Xs) (oN c))] (h : ∀ c c', c ≠ c' → oN c ≫ oN c' = 0) :
    ∀ c (X : TargetRanges (naturalDagger Xs)), Absorbs (naturalDagger Xs) (oN c) X →
      SymRange (naturalDagger Xs) (oSum fun c => tcUnit (gens := gens) (oN c)).hom X := fun c X hX => by
  rw [oSum_tcUnit_hom]
  exact symRange_oSum_of_absorbs h c hX

end Family

end SymPlGH.Decision.Loops.Cut
