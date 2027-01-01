module

public import SymPlGH.Paper.OddMomentWholeGlue
public import SymPlGH.Paper.OddMomentSquaresGeneral

/-!
# Lemma 43.6: every wire is the sum of its parts at the central components

Section 43: when the unit projections `o_κ` are central and sum to `1`, every range of the family is a symmetric range
of the sum, and a range `X` is the orthogonal sum of its compressions `o_κ X o_κ`, flattened into the symmetric ranges
of the sum (`cutDecomp`). The pair data of the generating wires, their self-dualities, and conjugate pairs pass to the
symmetric ranges (`pairData_sym`, `symPair`), and the pair data may be transported along unitary maps of the central
wires (`pairData_congrZ`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres

universe u v

/-! ### Transport of pair data along unitary maps of the central wires -/

section Transport

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dd : MonoidalDagger K}

theorem isIsometry_of_isUnitary {X Y : K} {f : X ⟶ Y} (hf : IsUnitary dd f) : IsIsometry dd f := hf.1

/-- **Pair data transported along unitary maps of the central wires.** -/
theorem pairData_congrZ {Ltr : Type} [LinearOrder Ltr] {P Z Z' : Ltr → K} (h : PairData dd P Z)
    (v : ∀ z, Z z ⟶ Z' z) (hv : ∀ z, IsUnitary dd (v z)) : PairData dd P Z' where
  J p := by
    obtain ⟨j, hj⟩ := h.J p
    exact ⟨j ≫ v p ▷ P p, IsIsometry.comp hj (LetterPassages.isUnitary_whiskerRight (hv p) _).1⟩
  swap := h.swap
  half z p := by
    obtain ⟨k, hk⟩ := h.half z p
    have hv' : IsUnitary dd (dd.adjoint (v z)) := ⟨by rw [dd.adjoint_adjoint]; exact (hv z).2,
      by rw [dd.adjoint_adjoint]; exact (hv z).1⟩
    exact ⟨dd.adjoint (v z) ▷ P p ≫ k ≫ P p ◁ v z,
      LetterPassages.isUnitary_comp (LetterPassages.isUnitary_whiskerRight hv' _)
        (LetterPassages.isUnitary_comp hk (LetterPassages.isUnitary_whiskerLeft _ (hv z)))⟩

/-- **The map between two orthogonal sums with the same summands** is unitary. -/
theorem bdMap_id_unitary {n : ℕ} {X Y : K} {A : Fin n → K} (DX : OrthDecomp dd X n A) (DY : OrthDecomp dd Y n A) :
    IsUnitary dd (bdMap DX DY fun j => 𝟙 (A j)) := by
  refine ⟨?_, ?_⟩
  · rw [bdMap_adjoint, bdMap_comp]; exact bdMap_eq_id DX fun j => by rw [dd.adjoint_id, Category.comp_id]
  · rw [bdMap_adjoint, bdMap_comp]; exact bdMap_eq_id DY fun j => by rw [dd.adjoint_id, Category.comp_id]

end Transport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

local notation "dK" => DaggerKaroubi.monoidalDagger d

/-! ### Symmetric ranges -/

section Sym

variable {e : 𝟙_ C ⟶ 𝟙_ C}

/-- **A conjugate pair of symmetric ranges** is a conjugate pair of the symmetric ranges. -/
def symPair {X : TargetRanges d} (P : ConjugatePair dK X) (hX : SymRange d e X) (hXb : SymRange d e P.dual) :
    ConjugatePair (symDagger d e) (⟨X, hX⟩ : SymRanges d e) where
  dual := ⟨P.dual, hXb⟩
  s := ObjectProperty.homMk P.s
  r := ObjectProperty.homMk P.r
  zig := by apply ObjectProperty.hom_ext; exact P.zig
  zag := by apply ObjectProperty.hom_ext; exact P.zag

/-- **Pair data of symmetric ranges** are pair data of the symmetric ranges. -/
theorem pairData_sym {Ltr : Type} [LinearOrder Ltr] {P Z : Ltr → TargetRanges d} (h : PairData dK P Z)
    (hP : ∀ p, SymRange d e (P p)) (hZ : ∀ z, SymRange d e (Z z)) :
    PairData (symDagger d e) (fun p => (⟨P p, hP p⟩ : SymRanges d e)) (fun z => ⟨Z z, hZ z⟩) where
  J p := by
    obtain ⟨j, hj⟩ := h.J p
    exact ⟨ObjectProperty.homMk j, by apply ObjectProperty.hom_ext; exact hj⟩
  swap p q := by
    obtain ⟨s, hs⟩ := h.swap p q
    exact ⟨ObjectProperty.homMk s, by apply ObjectProperty.hom_ext; exact hs.1,
      by apply ObjectProperty.hom_ext; exact hs.2⟩
  half z p := by
    obtain ⟨k, hk⟩ := h.half z p
    exact ⟨ObjectProperty.homMk k, by apply ObjectProperty.hom_ext; exact hk.1,
      by apply ObjectProperty.hom_ext; exact hk.2⟩

end Sym

/-! ### The parts of a range at the central components -/

section Cut

variable {ι : Type} [Fintype ι] {o : ι → (𝟙_ C ⟶ 𝟙_ C)} [∀ κ, Fact (UnitProj d (o κ))]

local notation "dS" => DaggerKaroubi.monoidalDagger (symDagger d (oSum o))

/-- **A range of the family as a range of the symmetric ranges of the sum**: the range of its identity. -/
abbrev liftS (X : TargetRanges d) (hX : SymRange d (oSum o) X) : TargetRanges (symDagger d (oSum o)) :=
  incl (symDagger d (oSum o)) ⟨X, hX⟩

variable (hsep : CornerSep o)

/-- **The inclusion of the part of a range at `o_κ`.** -/
def cutι (κ : ι) (X : TargetRanges d) (hX : SymRange d (oSum o) X) :
    flatS o hsep κ (incl (Corner.dagger (d := d) (o := o κ)) (cmp (o κ) X)) ⟶ liftS X hX :=
  ObjectProperty.homMk ⟨ObjectProperty.homMk (cmpι (o κ) X), by
    apply ObjectProperty.hom_ext
    exact (Category.id_comp _).trans (Category.comp_id _)⟩

/-- The underlying map of a map of ranges of the symmetric ranges, as an additive map. -/
def symUnd (Y Y' : TargetRanges (symDagger d (oSum o))) : (Y ⟶ Y') →+ (Y.obj.X.obj ⟶ Y'.obj.X.obj) where
  toFun f := f.hom.f.hom
  map_zero' := rfl
  map_add' _ _ := rfl

variable {hsep}

/-- The parts at two distinct central components are orthogonal. -/
theorem cproj_orth (hsep : CornerSep o) (hcen : ∀ κ (X : TargetRanges d), SymRange d (o κ) X) {κ κ' : ι} (h : κ ≠ κ')
    (X : TargetRanges d) : cproj (o κ) X ≫ cproj (o κ') X = 0 := by
  have e1 : cproj (o κ) X = lact (unitK d (o κ)) X := by
    rw [cproj, ← show lact (unitK d (o κ)) X = ract (unitK d (o κ)) X from hcen κ X, lact_idem]
  have e2 : cproj (o κ') X = lact (unitK d (o κ')) X := by
    rw [cproj, ← show lact (unitK d (o κ')) X = ract (unitK d (o κ')) X from hcen κ' X, lact_idem]
  rw [e1, e2, lact_comp, unitK_comp, hsep.orth h, unitK_zero, lact_zero]

theorem sum_cproj (hcen : ∀ κ (X : TargetRanges d), SymRange d (o κ) X) (hsum : oSum o = 𝟙 (𝟙_ C))
    (X : TargetRanges d) : ∑ κ, cproj (o κ) X = 𝟙 X := by
  have e : ∀ κ, cproj (o κ) X = lact (unitK d (o κ)) X := fun κ => by
    rw [cproj, ← show lact (unitK d (o κ)) X = ract (unitK d (o κ)) X from hcen κ X, lact_idem]
  simp only [e]
  rw [← lact_sum, ← unitK_sum, ← oSum, hsum]
  have hu : unitK d (𝟙 (𝟙_ C)) = 𝟙 _ := rfl
  rw [hu]
  simp only [lact, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

variable (hsep)

/-- **A range is the orthogonal sum of its parts at the central components.** -/
def cutDecomp (hcen : ∀ κ (X : TargetRanges d), SymRange d (o κ) X) (hsum : oSum o = 𝟙 (𝟙_ C))
    (X : TargetRanges d) (hX : SymRange d (oSum o) X) :
    OrthDecomp dS (liftS X hX) _
      (fun j => flatS o hsep (cornerEnum ι j) (incl (Corner.dagger (d := d) (o := o (cornerEnum ι j)))
        (cmp (o (cornerEnum ι j)) X))) where
  ι j := cutι hsep (cornerEnum ι j) X hX
  iso j := by
    apply symRange_hom_ext
    exact cmpι_iso X
  orth j k h := by
    apply symRange_hom_ext
    change cmpι (o (cornerEnum ι j)) X ≫ (dK).adjoint (cmpι (o (cornerEnum ι k)) X) = 0
    rw [← cmpι_cproj, ← cproj_cmpιa, Category.assoc, ← Category.assoc (cproj _ X),
      cproj_orth hsep hcen (cornerEnum_ne h), Limits.zero_comp, Limits.comp_zero]
  total := by
    apply symRange_hom_ext
    change symUnd _ _ (∑ j, (dS).adjoint (cutι hsep (cornerEnum ι j) X hX) ≫ cutι hsep (cornerEnum ι j) X hX) = 𝟙 _
    rw [map_sum]
    change ∑ j, (dK).adjoint (cmpι (o (cornerEnum ι j)) X) ≫ cmpι (o (cornerEnum ι j)) X = 𝟙 X
    simp only [cmpι_proj]
    rw [← sum_cproj hcen hsum X]
    exact Equiv.sum_comp (cornerEnum ι) (fun κ => cproj (o κ) X)

end Cut

end SymPlGH.Paper.OddMoment
