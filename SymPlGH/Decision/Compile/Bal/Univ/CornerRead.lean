module

public import SymPlGH.Decision.Compile.Bal.Univ.KarLetters
public import SymPlGH.Decision.Compile.Bal.Univ.WordReadOps
public import SymPlGH.Decision.Spaces.Fibres.Concrete
public import SymPlGH.Decision.Bounded.Notation

/-!
# Cutting a symmetric category down to the corner of a unit projection

Lemma 43.1, ordinary fibres and their sizes: the minimal projections act equally from both sides of every
object by naturality with the unit, restriction to each summand is monoidal, and the at most `k` restrictions
together are faithful.

Let `K` be a `ℂ`-linear monoidal dagger category with central letters `Dk : Bool → K` and `o` a
self-adjoint idempotent of the unit. The words in the letters are central, so `o` acts on them
equally from both sides (`lactK_eq_ract_word`). The compressed letters of the self-adjoint ranges
(`Pair.cmp`, `Pair.rangeLetters`) give the words of the corner `Corner dK o`, whose underlying
objects are the words of `K` (`cnIso`) and whose underlying projections are the actions of `o`
(`cn_p`). A map `g` between words of `K` gives the map `cnMap g` of the corner with underlying
map `o g`; `cnMap` is compatible with composition, identities, tensor products, adjoints, the
coherence maps, the compressed cups and the compressed half-braidings.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.IdempotentCompletion SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K]
variable {dK : MonoidalDagger K} {Dk : Bool → K}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-! ### Central words -/

section Central

variable (o : 𝟙_ K ⟶ 𝟙_ K)

/-- Objects on which the unit acts the same from both sides are closed under tensor products. -/
theorem lactK_eq_ract_tensor {X Y : K} (hX : lact o X = ract o X) (hY : lact o Y = ract o Y) :
    lact o (X ⊗ Y) = ract o (X ⊗ Y) := by
  rw [lact_tensor, ract_tensor, ← hY, whiskerLeft_lact, hX]

/-- On every realized word over central letters the unit acts the same from both sides. -/
theorem lactK_eq_ract_word (Zk : CentralLetters Dk dK) :
    ∀ B : Word Bool, lact o (real Dk B) = ract o (real Dk B)
  | .empty => by rw [lact_unit, ract_unit]
  | .letter b => lact_eq_ract o (Zk.hb b) (Zk.natural b o) (Zk.unit b)
  | .tensor X Y => lactK_eq_ract_tensor o (lactK_eq_ract_word Zk X) (lactK_eq_ract_word Zk Y)

/-- The action of an idempotent unit is idempotent. -/
theorem lactK_idem (ho : o ≫ o = o) (X : K) : lact o X ≫ lact o X = lact o X := by
  rw [lact_comp, ho]

/-- The action of a self-adjoint unit is self-adjoint. -/
theorem lact_adjointK (hs : dK.adjoint o = o) (X : K) : dK.adjoint (lact o X) = lact o X := by
  have hl : dK.adjoint (λ_ X).inv = (λ_ X).hom := by
    rw [← dK.adjoint_leftUnitor, dK.adjoint_adjoint]
  simp only [lact, dK.adjoint_comp, dK.adjoint_whiskerRight, hs, dK.adjoint_leftUnitor, hl,
    Category.assoc]

end Central

variable (Zk : CentralLetters Dk dK)
variable {o : 𝟙_ K ⟶ 𝟙_ K} [ho : Fact (UnitProj dK o)]

variable (dK o Dk) in
/-- The compressed letters. -/
abbrev cnL (b : Bool) : Corner dK o := cmp o (rangeLetter dK (Dk b))

variable (dK o Dk) in
/-- The underlying object of a word of the corner is the word of `K`. -/
def cnIso : (B : Word Bool) → ((real (cnL dK Dk o) B).obj.obj.X ≅ real Dk B)
  | .empty => Iso.refl _
  | .letter _ => Iso.refl _
  | .tensor X Y => cnIso X ⊗ᵢ cnIso Y

/-- The adjoint of the corner identification is its inverse. -/
theorem cnIso_adjoint : ∀ B : Word Bool, dK.adjoint (cnIso dK Dk o B).hom = (cnIso dK Dk o B).inv
  | .empty => dK.adjoint_id _
  | .letter _ => dK.adjoint_id _
  | .tensor X Y => by
    change dK.adjoint ((cnIso dK Dk o X).hom ⊗ₘ (cnIso dK Dk o Y).hom) =
      (cnIso dK Dk o X).inv ⊗ₘ (cnIso dK Dk o Y).inv
    rw [ComplexDagger.DaggerKaroubi.adjoint_tensor, cnIso_adjoint X, cnIso_adjoint Y]

/-- The adjoint of the inverse corner identification is the identification. -/
theorem cnIso_adjoint_inv (B : Word Bool) : dK.adjoint (cnIso dK Dk o B).inv = (cnIso dK Dk o B).hom := by
  rw [← cnIso_adjoint, dK.adjoint_adjoint]

include Zk in
/-- The underlying projection of a compressed letter. -/
theorem cnL_p (b : Bool) :
    (cnL dK Dk o b).obj.obj.p = lact o (Dk b) := by
  change (lact (unitK dK o) (rangeLetter dK (Dk b)) ≫ ract (unitK dK o) (rangeLetter dK (Dk b))).hom.f = _
  change ((𝟙 (Dk b) ≫ (λ_ (Dk b)).inv) ≫ (o ⊗ₘ 𝟙 (Dk b)) ≫ ((𝟙 (𝟙_ K) ⊗ₘ 𝟙 (Dk b)) ≫ (λ_ (Dk b)).hom)) ≫
    ((𝟙 (Dk b) ≫ (ρ_ (Dk b)).inv) ≫ (𝟙 (Dk b) ⊗ₘ o) ≫ ((𝟙 (Dk b) ⊗ₘ 𝟙 (𝟙_ K)) ≫ (ρ_ (Dk b)).hom)) = _
  have hc := lact_eq_ract o (Zk.hb b) (Zk.natural b o) (Zk.unit b)
  simp only [Category.id_comp, tensorHom_id, id_tensorHom, id_whiskerRight]
  change lact o (Dk b) ≫ ract o (Dk b) = lact o (Dk b)
  rw [← hc, lactK_idem o ho.out.idem]

include Zk in
/-- On the corner words the unit acts the same from both sides. -/
theorem cn_central : ∀ B : Word Bool,
    lact o (real (cnL dK Dk o) B).obj.obj.X = ract o (real (cnL dK Dk o) B).obj.obj.X
  | .empty => by
    change lact o (𝟙_ K) = ract o (𝟙_ K)
    rw [lact_unit, ract_unit]
  | .letter b => lact_eq_ract o (Zk.hb b) (Zk.natural b o) (Zk.unit b)
  | .tensor X Y => lactK_eq_ract_tensor o (cn_central X) (cn_central Y)

include Zk in
/-- **The underlying projection of a word of the corner is the action of `o`.** -/
theorem cn_p : ∀ B : Word Bool,
    (real (cnL dK Dk o) B).obj.obj.p = lact o (real (cnL dK Dk o) B).obj.obj.X
  | .empty => (lact_unit o).symm
  | .letter b => cnL_p Zk b
  | .tensor X Y => by
    change (real (cnL dK Dk o) X).obj.obj.p ⊗ₘ (real (cnL dK Dk o) Y).obj.obj.p = _
    rw [cn_p X, cn_p Y, tensorHom_def, whiskerLeft_lact, ← cn_central Zk X, ← comp_whiskerRight,
      lactK_idem o ho.out.idem]
    exact (lact_tensor o _ _).symm

/-! ### Maps of the corner from maps of words -/

/-- The unit action is natural with respect to composition. -/
theorem lact_nat_assoc (o : 𝟙_ K ⟶ 𝟙_ K) {X Y W : K} (f : X ⟶ Y) (h : Y ⟶ W) :
    lact o X ≫ f ≫ h = f ≫ lact o Y ≫ h := by
  rw [← Category.assoc, lact_natural, Category.assoc]

include ho in
/-- Composing the unit action twice in front of a map is composing it once. -/
theorem lact_idem_assoc {X W : K} (h : X ⟶ W) : lact o X ≫ lact o X ≫ h = lact o X ≫ h := by
  rw [← Category.assoc, lactK_idem o ho.out.idem]

variable (dK o Dk) in
/-- The underlying map of the corner map of a map of words: `o g`. -/
def cnU {B B' : Word Bool} (g : real Dk B ⟶ real Dk B') :
    (real (cnL dK Dk o) B).obj.obj.X ⟶ (real (cnL dK Dk o) B').obj.obj.X :=
  (cnIso dK Dk o B).hom ≫ g ≫ (cnIso dK Dk o B').inv ≫ lact o _

/-- The corner map of `g` is the unit action followed by the identifications around `g`. -/
theorem cnU_front {B B' : Word Bool} (g : real Dk B ⟶ real Dk B') :
    cnU dK Dk o g = lact o _ ≫ (cnIso dK Dk o B).hom ≫ g ≫ (cnIso dK Dk o B').inv := by
  have hn := lact_natural o ((cnIso dK Dk o B).hom ≫ g ≫ (cnIso dK Dk o B').inv)
  simp only [Category.assoc] at hn
  rw [cnU, hn]

include Zk in
/-- The corner map is fixed by the corner projections. -/
theorem cnU_comm {B B' : Word Bool} (g : real Dk B ⟶ real Dk B') :
    (real (cnL dK Dk o) B).obj.obj.p ≫ cnU dK Dk o g ≫ (real (cnL dK Dk o) B').obj.obj.p =
      cnU dK Dk o g := by
  rw [cn_p Zk, cn_p Zk]
  unfold cnU
  have hn := lact_natural o ((cnIso dK Dk o B).hom ≫ g ≫ (cnIso dK Dk o B').inv)
  simp only [Category.assoc] at hn ⊢
  rw [reassoc_of% hn, lact_idem_assoc (dK := dK), lactK_idem o ho.out.idem]

variable (dK o) in
/-- **The corner map of a map of words** (underlying map `o g`). -/
def cnMap {B B' : Word Bool} (g : real Dk B ⟶ real Dk B') :
    real (cnL dK Dk o) B ⟶ real (cnL dK Dk o) B' :=
  ObjectProperty.homMk (ObjectProperty.homMk ⟨cnU dK Dk o g, cnU_comm (dK := dK) (o := o) Zk g⟩)

open scoped Notation.κ

/-- For an idempotent unit acting equally on `X` from both sides, the tensor of the actions is the
    action on the tensor. -/
theorem lact_tensorHom_lact (hidem : o ≫ o = o) {X Y : K} (hX : lact o X = ract o X) :
    lact o X ⊗ₘ lact o Y = lact o (X ⊗ Y) := by
  rw [tensorHom_def, whiskerLeft_lact, ← hX, ← comp_whiskerRight, lactK_idem o hidem,
    lact_tensor]

/-- The corner map preserves composition. -/
theorem cnMap_comp {B B' B'' : Word Bool} (g : real Dk B ⟶ real Dk B') (h : real Dk B' ⟶ real Dk B'') :
    κ (g ≫ h) = κ g ≫ κ h := by
  apply Corner.hom_ext'
  change cnU dK Dk o (g ≫ h) = cnU dK Dk o g ≫ cnU dK Dk o h
  unfold cnU
  simp only [Category.assoc]
  rw [lact_nat_assoc o (cnIso dK Dk o B').hom, Iso.inv_hom_id_assoc, lact_nat_assoc o h,
    lact_nat_assoc o (cnIso dK Dk o B'').inv, lactK_idem o ho.out.idem]

/-- The corner map preserves identities. -/
theorem cnMap_id (B : Word Bool) : κ (𝟙 (real Dk B)) = 𝟙 _ := by
  apply Corner.hom_ext'
  change cnU dK Dk o (𝟙 (real Dk B)) = (real (cnL dK Dk o) B).obj.obj.p
  rw [cn_p Zk]
  unfold cnU
  simp

/-- The corner map preserves tensor products of maps. -/
theorem cnMap_tensor {B₁ B₁' B₂ B₂' : Word Bool} (g : real Dk B₁ ⟶ real Dk B₁')
    (h : real Dk B₂ ⟶ real Dk B₂') :
    κ (show real Dk (.tensor B₁ B₂) ⟶ real Dk (.tensor B₁' B₂') from g ⊗ₘ h) = κ g ⊗ₘ κ h := by
  apply Corner.hom_ext'
  change cnU dK Dk o (show real Dk (.tensor B₁ B₂) ⟶ real Dk (.tensor B₁' B₂') from g ⊗ₘ h) =
    cnU dK Dk o g ⊗ₘ cnU dK Dk o h
  unfold cnU
  simp only [← tensorHom_comp_tensorHom]
  rw [lact_tensorHom_lact ho.out.idem (cn_central Zk B₁')]
  rfl

/-- The corner map preserves adjoints. -/
theorem cnMap_adjoint {B B' : Word Bool} (g : real Dk B ⟶ real Dk B') :
    κ (dK.adjoint g) = (Corner.dagger (d := dK) (o := o)).adjoint (κ g) := by
  apply Corner.hom_ext'
  change cnU dK Dk o (dK.adjoint g) = dK.adjoint (cnU dK Dk o g)
  rw [cnU_front]
  unfold cnU
  simp only [dK.adjoint_comp, cnIso_adjoint_inv, cnIso_adjoint, lact_adjointK o ho.out.sa,
    Category.assoc]

/-- The corner map sends associators to associators. -/
theorem cnMap_assoc (B₁ B₂ B₃ : Word Bool) :
    κ (show real Dk (.tensor (.tensor B₁ B₂) B₃) ⟶ real Dk (.tensor B₁ (.tensor B₂ B₃)) from
      (α_ (real Dk B₁) (real Dk B₂) (real Dk B₃)).hom) =
      (α_ (real (cnL dK Dk o) B₁) (real (cnL dK Dk o) B₂) (real (cnL dK Dk o) B₃)).hom := by
  apply Corner.hom_ext'
  change cnU dK Dk o (show real Dk (.tensor (.tensor B₁ B₂) B₃) ⟶ real Dk (.tensor B₁ (.tensor B₂ B₃)) from
      (α_ (real Dk B₁) (real Dk B₂) (real Dk B₃)).hom) =
    (real (cnL dK Dk o) (.tensor (.tensor B₁ B₂) B₃)).obj.obj.p ≫
      (α_ (real (cnL dK Dk o) B₁).obj.obj.X (real (cnL dK Dk o) B₂).obj.obj.X
        (real (cnL dK Dk o) B₃).obj.obj.X).hom
  rw [cn_p Zk]
  unfold cnU
  have h := congrArg (· ≫ lact o (real (cnL dK Dk o) (.tensor B₁ (.tensor B₂ B₃))).obj.obj.X)
    (conj_associator (cnIso dK Dk o B₁) (cnIso dK Dk o B₂) (cnIso dK Dk o B₃))
  simp only [Category.assoc] at h
  exact h.trans (lact_natural o _).symm

/-- The corner map sends left unitors to left unitors. -/
theorem cnMap_leftUnitor (B : Word Bool) :
    κ (show real Dk (.tensor .empty B) ⟶ real Dk B from (λ_ (real Dk B)).hom) =
      (λ_ (real (cnL dK Dk o) B)).hom := by
  apply Corner.hom_ext'
  change cnU dK Dk o (show real Dk (.tensor .empty B) ⟶ real Dk B from (λ_ (real Dk B)).hom) =
    (o ⊗ₘ (real (cnL dK Dk o) B).obj.obj.p) ≫ (λ_ (real (cnL dK Dk o) B).obj.obj.X).hom
  rw [cn_p Zk]
  unfold cnU
  have hl : o ▷ (real (cnL dK Dk o) B).obj.obj.X ≫ (λ_ _).hom =
      (λ_ _).hom ≫ lact o (real (cnL dK Dk o) B).obj.obj.X := by
    simp [lact]
  change ((Iso.refl (𝟙_ K)).hom ⊗ₘ (cnIso dK Dk o B).hom) ≫ (λ_ (real Dk B)).hom ≫
    (cnIso dK Dk o B).inv ≫ lact o _ = _
  rw [Iso.refl_hom, id_tensorHom, leftUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
    tensorHom_def, Category.assoc, leftUnitor_naturality, reassoc_of% hl,
    lactK_idem o ho.out.idem]

/-- The corner map sends right unitors to right unitors. -/
theorem cnMap_rightUnitor (B : Word Bool) :
    κ (show real Dk (.tensor B .empty) ⟶ real Dk B from (ρ_ (real Dk B)).hom) =
      (ρ_ (real (cnL dK Dk o) B)).hom := by
  apply Corner.hom_ext'
  change cnU dK Dk o (show real Dk (.tensor B .empty) ⟶ real Dk B from (ρ_ (real Dk B)).hom) =
    ((real (cnL dK Dk o) B).obj.obj.p ⊗ₘ o) ≫ (ρ_ (real (cnL dK Dk o) B).obj.obj.X).hom
  rw [cn_p Zk]
  unfold cnU
  have hr : (real (cnL dK Dk o) B).obj.obj.X ◁ o ≫ (ρ_ _).hom =
      (ρ_ _).hom ≫ lact o (real (cnL dK Dk o) B).obj.obj.X := by
    rw [cn_central Zk B]; simp [ract]
  change ((cnIso dK Dk o B).hom ⊗ₘ (Iso.refl (𝟙_ K)).hom) ≫ (ρ_ (real Dk B)).hom ≫
    (cnIso dK Dk o B).inv ≫ lact o _ = _
  rw [Iso.refl_hom, tensorHom_id, rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc,
    tensorHom_def', Category.assoc, rightUnitor_naturality, reassoc_of% hr,
    lactK_idem o ho.out.idem]

/-- The corner map sends inverse associators to inverse associators. -/
theorem cnMap_assoc_inv (B₁ B₂ B₃ : Word Bool) :
    κ (show real Dk (.tensor B₁ (.tensor B₂ B₃)) ⟶ real Dk (.tensor (.tensor B₁ B₂) B₃) from
      (α_ (real Dk B₁) (real Dk B₂) (real Dk B₃)).inv) =
      (α_ (real (cnL dK Dk o) B₁) (real (cnL dK Dk o) B₂) (real (cnL dK Dk o) B₃)).inv := by
  rw [show (α_ (real Dk B₁) (real Dk B₂) (real Dk B₃)).inv =
      dK.adjoint (α_ (real Dk B₁) (real Dk B₂) (real Dk B₃)).hom from (dK.adjoint_associator _ _ _).symm]
  exact (cnMap_adjoint Zk _).trans ((congrArg _ (cnMap_assoc Zk B₁ B₂ B₃)).trans
    ((Corner.dagger (d := dK) (o := o)).adjoint_associator _ _ _))

/-- The corner map sends inverse left unitors to inverse left unitors. -/
theorem cnMap_leftUnitor_inv (B : Word Bool) :
    κ (show real Dk B ⟶ real Dk (.tensor .empty B) from (λ_ (real Dk B)).inv) =
      (λ_ (real (cnL dK Dk o) B)).inv := by
  rw [show (λ_ (real Dk B)).inv = dK.adjoint (λ_ (real Dk B)).hom from (dK.adjoint_leftUnitor _).symm]
  exact (cnMap_adjoint Zk _).trans ((congrArg _ (cnMap_leftUnitor Zk B)).trans
    ((Corner.dagger (d := dK) (o := o)).adjoint_leftUnitor _))

/-- The corner map sends inverse right unitors to inverse right unitors. -/
theorem cnMap_rightUnitor_inv (B : Word Bool) :
    κ (show real Dk B ⟶ real Dk (.tensor B .empty) from (ρ_ (real Dk B)).inv) =
      (ρ_ (real (cnL dK Dk o) B)).inv := by
  rw [show (ρ_ (real Dk B)).inv = dK.adjoint (ρ_ (real Dk B)).hom from (dK.adjoint_rightUnitor _).symm]
  exact (cnMap_adjoint Zk _).trans ((congrArg _ (cnMap_rightUnitor Zk B)).trans
    ((Corner.dagger (d := dK) (o := o)).adjoint_rightUnitor _))

variable (dK) in
/-- A state on two letters as a map of the self-adjoint ranges. -/
def rngState {a b : Bool} (s : 𝟙_ K ⟶ Dk a ⊗ Dk b) :
    𝟙_ (TargetRanges dK) ⟶ rangeLetter dK (Dk a) ⊗ rangeLetter dK (Dk b) :=
  ObjectProperty.homMk ⟨s, by
    change 𝟙 _ ≫ s ≫ (𝟙 (Dk a) ⊗ₘ 𝟙 (Dk b)) = s
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]⟩

include Zk in
/-- The cut-down state of a symmetric generator is the unit action around the state. -/
theorem state_aux {a b : Bool} (s : 𝟙_ K ⟶ Dk a ⊗ Dk b) (pa : Dk a ⟶ Dk a) (hpa : pa = lact o (Dk a))
    (pb : Dk b ⟶ Dk b) (hpb : pb = lact o (Dk b)) :
    (Iso.refl (𝟙_ K)).hom ≫ s ≫ (Iso.refl (Dk a) ⊗ᵢ Iso.refl (Dk b)).inv ≫ lact o (Dk a ⊗ Dk b) =
      o ≫ s ≫ (dK.adjoint pa ⊗ₘ 𝟙 (Dk b)) ≫ (pa ⊗ₘ dK.adjoint pb) := by
  subst hpa hpb
  rw [lact_adjointK o ho.out.sa, lact_adjointK o ho.out.sa, tensorHom_comp_tensorHom,
    lactK_idem o ho.out.idem, Category.id_comp,
    lact_tensorHom_lact ho.out.idem (lactK_eq_ract_word o Zk (.letter a))]
  simp only [Iso.refl_hom, Iso.refl_inv, tensorIso_inv, id_tensorHom_id, Category.id_comp]
  have h := lact_natural o s
  rw [lact_unit] at h
  rw [reassoc_of% h, lactK_idem o ho.out.idem]

/-- The corner map sends a state on a pair of letters to the cup of its range state. -/
theorem cnMap_state {a b : Bool} (s : 𝟙_ K ⟶ Dk a ⊗ Dk b) :
    κ (show real Dk .empty ⟶ real Dk (.tensor (.letter a) (.letter b)) from s) =
      ccup o (rngState dK s) := by
  apply Corner.hom_ext'
  change cnU dK Dk o (show real Dk .empty ⟶ real Dk (.tensor (.letter a) (.letter b)) from s) =
    o ≫ s ≫ (dK.adjoint (cnL dK Dk o a).obj.obj.p ⊗ₘ 𝟙 (Dk b)) ≫
      ((cnL dK Dk o a).obj.obj.p ⊗ₘ dK.adjoint (cnL dK Dk o b).obj.obj.p)
  exact state_aux Zk s _ (cnL_p Zk a) _ (cnL_p Zk b)

include Zk in
/-- The cut-down swap is the projections around the swap. -/
theorem hb_aux (a b : Bool) (pa : Dk a ⟶ Dk a) (hpa : pa = lact o (Dk a))
    (pb : Dk b ⟶ Dk b) (hpb : pb = lact o (Dk b)) :
    (Iso.refl (Dk a) ⊗ᵢ Iso.refl (Dk b)).hom ≫ Zk.hb a (Dk b) ≫ (Iso.refl (Dk b) ⊗ᵢ Iso.refl (Dk a)).inv ≫
        lact o (Dk b ⊗ Dk a) =
      (pa ⊗ₘ pb) ≫ (Dk a ◁ pb ≫ Zk.hb a (Dk b)) ≫ (pb ⊗ₘ dK.adjoint pa) := by
  subst hpa hpb
  have e1 : (lact o (Dk a) ⊗ₘ lact o (Dk b)) ≫ (𝟙 (Dk a) ⊗ₘ lact o (Dk b)) = lact o (Dk a ⊗ Dk b) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, lactK_idem o ho.out.idem,
      lact_tensorHom_lact ho.out.idem (lactK_eq_ract_word o Zk (.letter a))]
  have e2 : lact o (Dk b) ⊗ₘ lact o (Dk a) = lact o (Dk b ⊗ Dk a) :=
    lact_tensorHom_lact ho.out.idem (lactK_eq_ract_word o Zk (.letter b))
  rw [lact_adjointK o ho.out.sa, ← id_tensorHom, e2]
  simp only [Category.assoc]
  rw [← Category.assoc (lact o (Dk a) ⊗ₘ lact o (Dk b)), e1, ← Category.assoc (lact o _),
    lact_natural, Category.assoc, lactK_idem o ho.out.idem]
  simp only [Iso.refl_hom, Iso.refl_inv, tensorIso_hom, tensorIso_inv, id_tensorHom_id, Category.id_comp]

/-- The corner map sends the swap of two letters to the composite of the corner letters with the
    swap of the ranges. -/
theorem cnMap_hb (a b : Bool) :
    κ (show real Dk (.tensor (.letter a) (.letter b)) ⟶ real Dk (.tensor (.letter b) (.letter a)) from
      Zk.hb a (Dk b)) = (cmpLetters o (rangeLetters dK Zk)).hb a (cnL dK Dk o b) := by
  apply Corner.hom_ext'
  change cnU dK Dk o (show real Dk (.tensor (.letter a) (.letter b)) ⟶
      real Dk (.tensor (.letter b) (.letter a)) from Zk.hb a (Dk b)) =
    ((cnL dK Dk o a).obj.obj.p ⊗ₘ (cnL dK Dk o b).obj.obj.p) ≫
      (Dk a ◁ (cnL dK Dk o b).obj.obj.p ≫ Zk.hb a (Dk b)) ≫
      ((cnL dK Dk o b).obj.obj.p ⊗ₘ dK.adjoint (cnL dK Dk o a).obj.obj.p)
  exact hb_aux Zk a b _ (cnL_p Zk a) _ (cnL_p Zk b)

/-- A map of words whose corner map vanishes is killed by the action of `o`. -/
theorem comp_lact_of_cnMap_eq_zero {B B' : Word Bool} (g : real Dk B ⟶ real Dk B') (h : κ g = 0) :
    g ≫ lact o (real Dk B') = 0 := by
  have h' : cnU dK Dk o g = 0 := congrArg (fun f => f.hom.hom.f) h
  unfold cnU at h'
  have e := congrArg (fun f => (cnIso dK Dk o B).inv ≫ f ≫ (cnIso dK Dk o B').hom) h'
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.zero_comp, Limits.comp_zero] at e
  rw [lact_natural, Iso.inv_hom_id_assoc] at e
  exact e

end SymPlGH.Decision.Spaces.Pair
