module

public import SymPlGH.Decision.Spaces.Pair.CompressE
public import SymPlGH.Decision.Spaces.Pair.Criterion

/-!
# The pair criterion at a simple unit

Lemma 43.6, the pair criterion, and Theorem 44.4,
the alphabet: the data of the pair criterion, compressed to the corner of a self-adjoint
idempotent `o` of the unit, are again the data of the finite tests of Section 43 in the corner:
the compressed symmetric letters with their restricted half-braidings (`cmpLetters`), the
compressed cups, still exchanged (`cmp_exchanged`) and conjugate (`cmp_cups`), the compressed
remainders with the compressed duals (`cmpPair`), duals of the words in the compressed letters
nested from the compressed cups, and the restricted decompositions (`cmpDecompositions`)
(`cornerCriterion`). With `o` minimal the corner has simple unit (`Corner.unit_scalarSimple`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.IdempotentCompletion SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {Λ : Type} {Zl : Λ → C} {d : MonoidalDagger C} {o : 𝟙_ C ⟶ 𝟙_ C} [ho : Fact (UnitProj d o)]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

section Generic

variable {K : Type*} [Category K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  {e : MonoidalDagger K} {X Xb : K}

/-- The cup identity gives the zigzag identity. -/
theorem zag_of_cups {s : 𝟙_ K ⟶ X ⊗ Xb} {r : 𝟙_ K ⟶ Xb ⊗ X}
    (h : (λ_ X).inv ≫ s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e.adjoint r ≫ (ρ_ X).hom = 𝟙 X) :
    s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e.adjoint r = (λ_ X).hom ≫ (ρ_ X).inv := by
  calc _ = (λ_ X).hom ≫ ((λ_ X).inv ≫ s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e.adjoint r ≫ (ρ_ X).hom) ≫
        (ρ_ X).inv := by simp
    _ = _ := by rw [h, Category.id_comp]

/-- The zigzag identity gives the cup identity. -/
theorem cups_of_zag {s : 𝟙_ K ⟶ X ⊗ Xb} {r : 𝟙_ K ⟶ Xb ⊗ X}
    (h : s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e.adjoint r = (λ_ X).hom ≫ (ρ_ X).inv) :
    (λ_ X).inv ≫ s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e.adjoint r ≫ (ρ_ X).hom = 𝟙 X := by
  calc _ = (λ_ X).inv ≫ (s ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ e.adjoint r) ≫ (ρ_ X).hom := by
        simp only [Category.assoc]
    _ = 𝟙 X := by rw [h]; simp

end Generic

/-- The unit projection fixes the unit inclusion. -/
theorem unitι_unitK : unitι o ≫ unitK d o = unitι o := by
  rw [← unitι_proj, ← Category.assoc, unitι_iso, Category.id_comp]

variable (o) in
/-- The compression of a map between ranges. -/
def cmpMap {X Y : TargetRanges d} (w : X ⟶ Y) : cmp o X ⟶ cmp o Y :=
  ObjectProperty.homMk (cmpι o X ≫ w ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y))

/-- Compression sends unitaries to unitaries. -/
theorem cmpMap_unitary {X Y : TargetRanges d} {w : X ⟶ Y}
    (hw : IsUnitary (DaggerKaroubi.monoidalDagger d) w) :
    IsUnitary (Corner.dagger (d := d) (o := o)) (cmpMap o w) := by
  refine ⟨ObjectProperty.hom_ext _ ?_, ObjectProperty.hom_ext _ ?_⟩
  · change (cmpι o X ≫ w ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)) ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X ≫ w ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)) =
      𝟙 (cmpRange o X)
    simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp,
      (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, Category.assoc]
    rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)), cmpι_proj, ← Category.assoc w, ← cproj_natural,
      Category.assoc, reassoc_of% hw.1, ← Category.assoc, cmpι_cproj, cmpι_iso]
  · change (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X ≫ w ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)) ≫ (cmpι o X ≫ w ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o Y)) =
      𝟙 (cmpRange o Y)
    simp only [(DaggerKaroubi.monoidalDagger d).adjoint_comp,
      (DaggerKaroubi.monoidalDagger d).adjoint_adjoint, Category.assoc]
    rw [← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o X)), cmpι_proj, ← Category.assoc ((DaggerKaroubi.monoidalDagger d).adjoint w), ← cproj_natural,
      Category.assoc, reassoc_of% hw.2, ← Category.assoc, cmpι_cproj, cmpι_iso]

section Letters

variable {D : Bool → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

include Z in
/-- **The compressed cups are still exchanged.** -/
theorem cmp_exchanged {r : 𝟙_ _ ⟶ D false ⊗ D true} {s : 𝟙_ _ ⟶ D true ⊗ D false}
    (hexch : s ≫ Z.hb true (D false) = r) :
    ccup o s ≫ (cmpLetters o Z).hb true (cmp o (D false)) = ccup o r := by
  apply ObjectProperty.hom_ext
  change (unitι o ≫ s ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D true)) ▷ D false ≫
      cmpRange o (D true) ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D false))) ≫ (cmpι o (D true) ▷ cmpRange o (D false) ≫
      Z.hb true (cmpRange o (D false)) ≫ cmpRange o (D false) ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D true))) =
    unitι o ≫ r ≫ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D false)) ▷ D true ≫ cmpRange o (D false) ◁ (DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D true))
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, cmpι_proj,
    reassoc_of% (Z.natural true ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι o (D false)))), cproj_eq_lact (letter_central Z true),
    ← lact_tensor, ← reassoc_of% (lact_natural (unitK d o) s), lact_unit, reassoc_of% unitι_unitK,
    reassoc_of% hexch]

variable {r : 𝟙_ _ ⟶ D false ⊗ D true} {s : 𝟙_ _ ⟶ D true ⊗ D false}

variable (o) in
/-- The compressed conjugate pair of the letter. -/
def cmpLetterPair (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s) :
    ConjugatePair (Corner.dagger (d := d) (o := o)) (cmp o (D true)) :=
  ConjugatePair.ofZags (ccup o s) (ccup o r) (cmp_zag s r (zag_of_cups hc.1))
    (cmp_zag r s (zag_of_cups hc.2))

/-- Compression keeps conjugate cups. -/
theorem cmp_cups (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s) :
    ConjugateCups (Corner d o) (Corner.dagger (d := d) (o := o)) (fun b => cmp o (D b))
      (ccup o r) (ccup o s) :=
  ⟨cups_of_zag (cmp_zag s r (zag_of_cups hc.1)), cups_of_zag (cmp_zag r s (zag_of_cups hc.2))⟩

variable (o) in
/-- **Duals of the words in the compressed letters**, nested from the compressed cups. -/
@[instance_reducible]
def cmpWordPairing (hc : ConjugateCups (TargetRanges d) (DaggerKaroubi.monoidalDagger d) D r s) :
    (V : Word Bool) →
      ExactPairing (real (fun b => cmp o (D b)) (dualD V)) (real (fun b => cmp o (D b)) V)
  | .empty => exactPairingUnit
  | .letter true => (cmpLetterPair o hc).dualPair.exactPairing
  | .letter false => (cmpLetterPair o hc).exactPairing
  | .tensor X Y =>
    letI := cmpWordPairing hc X
    letI := cmpWordPairing hc Y
    ExactPairing.tensor (X₁ := real (fun b => cmp o (D b)) (dualD Y))
      (X₂ := real (fun b => cmp o (D b)) (dualD X)) (Y₁ := real (fun b => cmp o (D b)) Y)
      (Y₂ := real (fun b => cmp o (D b)) X)

end Letters

section Remainders

variable {κ : Type} {R : κ → TargetRanges d} (dR : Option κ → TargetRanges d)
  (pairR : ∀ i, ExactPairing (dR i) (rem R i))

variable (o) in
/-- The duals of the compressed remainders. -/
def cmpDualRem : Option κ → Corner d o
  | none => 𝟙_ _
  | some k => cmp o (dR (some k))

variable (o) in
/-- **The exact pairings of the compressed remainders**: the compressed conjugate pairs. -/
@[instance_reducible]
def cmpPairRem : ∀ i : Option κ,
    ExactPairing (cmpDualRem o dR i) (rem (fun k => cmp o (R k)) i)
  | none => exactPairingUnit
  | some k =>
    letI := pairR (some k)
    (cmpPair o (ConjugatePair.ofExactPairing (d := DaggerKaroubi.monoidalDagger d)
      (X := dR (some k)) (rem R (some k))).dualPair).dualPair.exactPairing

end Remainders

end SymPlGH.Decision.Spaces.Pair
