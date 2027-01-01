module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeVacua
public import SymPlGH.Evaluation.Odd.Structure.WholeLiftCables

/-!
# Cables of passages through opened words

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.16 (the passages of the whole lifts through the letters, the block `b` first).

For passages `p c` of an opened word `h` through every letter, with the projection `E` of `h` on the empty word, the
cable `wcable E p x` through a word `x`:

* `wcable_supp`: the cable absorbs `E` on the passing word; `wcable_append`: the cable through `x ++ y` is the cable of
  the cables through `x` and through `y`;
* `wcable_unitary`, `wcable_unitary'`: the cable of unitary passages is unitary on the range of `E`;
* `wcable_cutBy`: the cable of the passages cut by a central projection is the cut of the cable;
* `wcable_twoCable`: the cable of the passages of two blocks (the block `Y` first) is the passage of the two blocks
  by their cables;
* `wcable_comm_left`: a map of the passing word commuting with `E` and with the passages passes the cable;
  `wcable_restrict`: the cable of the passages restricted to a projection below `E` is the restricted cable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (cab twoCable cab_unit cab_assoc whiskerRight_cab cab_unitary cab_unitary'
  twoCable_unit twoCable_cab cab_cutBy cutBy comp_cutBy cutBy_comp_left cab_comp_whiskerLeft cab_whiskerLeft)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

section Cable

variable {laws} {h : WordCat laws} {E : h ⟶ h} {p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h}

/-- **The cable absorbs the projection of the passing word.** -/
theorem wcable_supp (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c) :
    ∀ x : List (Fin R.letters), (E ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x = wcable laws E p x
  | [] => by
    change (E ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv = (ρ_ h).hom ≫ E ≫ (λ_ h).inv
    rw [MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hE]
  | c :: x => by
    change (E ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p c) (wcable laws E p x) = cab (p c) (wcable laws E p x)
    rw [whiskerRight_cab, hp]

/-- **The cable through a joined word is the cable of the cables.** -/
theorem wcable_append (hE : E ≫ E = E) (hp : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c) :
    ∀ x y : List (Fin R.letters),
      wcable laws E p (x ++ y) = cab (wcable laws E p x) (wcable laws E p y)
  | [], y => by
    change wcable laws E p y = cab ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) (wcable laws E p y)
    have e1 : (λ_ (⟨y⟩ : WordCat laws)).hom = 𝟙 _ := rfl
    have e2 : (λ_ (⟨y⟩ : WordCat laws)).inv = 𝟙 _ := rfl
    rw [cab_unit, e1, e2, MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp,
      Category.comp_id, wcable_supp hE hp y]
  | c :: x, y => by
    change cab (p c) (wcable laws E p (x ++ y)) = cab (cab (p c) (wcable laws E p x)) (wcable laws E p y)
    have e1 : (α_ (⟨[c]⟩ : WordCat laws) ⟨x⟩ ⟨y⟩).inv = 𝟙 _ := rfl
    have e2 : (α_ (⟨[c]⟩ : WordCat laws) ⟨x⟩ ⟨y⟩).hom = 𝟙 _ := rfl
    rw [wcable_append hE hp x y, cab_assoc, e1, e2, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]

/-- The adjoint of the right unitor is its inverse. -/
theorem adjoint_rightUnitor_hom' (X : WordCat laws) : (wordDagger laws).adjoint (ρ_ X).hom = (ρ_ X).inv :=
  (wordDagger laws).adjoint_rightUnitor X

/-- The adjoint of the inverse left unitor is the left unitor. -/
theorem adjoint_leftUnitor_inv' (X : WordCat laws) : (wordDagger laws).adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← (wordDagger laws).adjoint_leftUnitor, (wordDagger laws).adjoint_adjoint]

/-- **The cable of unitary passages is unitary on the range of the projection.** -/
theorem wcable_unitary (hE : E ≫ E = E) (hEs : (wordDagger laws).adjoint E = E)
    (hpu : ∀ c, p c ≫ (wordDagger laws).adjoint (p c) = E ▷ (⟨[c]⟩ : WordCat laws))
    (hpu' : ∀ c, (wordDagger laws).adjoint (p c) ≫ p c = (⟨[c]⟩ : WordCat laws) ◁ E)
    (hps : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c) :
    ∀ x : List (Fin R.letters),
      wcable laws E p x ≫ (wordDagger laws).adjoint (wcable laws E p x) = E ▷ (⟨x⟩ : WordCat laws)
  | [] => by
    change ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) ≫ (wordDagger laws).adjoint ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) =
      E ▷ 𝟙_ (WordCat laws)
    rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp, adjoint_rightUnitor_hom',
      adjoint_leftUnitor_inv', hEs]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hE, MonoidalCategory.rightUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  | c :: x => cab_unitary (hpu c) (hpu' c) (hps c) (wcable_unitary hE hEs hpu hpu' hps x)

/-- The adjoint word cable is unitary on the projection. -/
theorem wcable_unitary' (hE : E ≫ E = E) (hEs : (wordDagger laws).adjoint E = E)
    (hpu' : ∀ c, (wordDagger laws).adjoint (p c) ≫ p c = (⟨[c]⟩ : WordCat laws) ◁ E)
    (hps : ∀ c, (E ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c) :
    ∀ x : List (Fin R.letters),
      (wordDagger laws).adjoint (wcable laws E p x) ≫ wcable laws E p x = (⟨x⟩ : WordCat laws) ◁ E
  | [] => by
    change (wordDagger laws).adjoint ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) ≫ ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) =
      𝟙_ (WordCat laws) ◁ E
    rw [(wordDagger laws).adjoint_comp, (wordDagger laws).adjoint_comp, adjoint_rightUnitor_hom',
      adjoint_leftUnitor_inv', hEs]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hE, MonoidalCategory.leftUnitor_inv_naturality, Iso.hom_inv_id_assoc]
  | c :: x => cab_unitary' (hpu' c) (wcable_unitary' hE hEs hpu' hps x) (wcable_supp hE hps x)

/-- **The cable of the passages cut by a central projection is the cut of the cable.** -/
theorem wcable_cutBy {z : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)} (hzz : z ≫ z = z)
    (hz : ∀ w : List (Fin R.letters), Chains.UnitCommutes z (⟨w⟩ : WordCat laws)) :
    ∀ x : List (Fin R.letters),
      wcable laws (cutBy z E) (fun c => cutBy z (p c)) x = cutBy z (wcable laws E p x)
  | [] => by
    change (ρ_ h).hom ≫ cutBy z E ≫ (λ_ h).inv = cutBy z ((ρ_ h).hom ≫ E ≫ (λ_ h).inv)
    rw [cutBy_comp_left, comp_cutBy]
  | c :: x => by
    change cab (cutBy z (p c)) (wcable laws (cutBy z E) (fun c => cutBy z (p c)) x) =
      cutBy z (cab (p c) (wcable laws E p x))
    rw [wcable_cutBy hzz hz x, cab_cutBy hzz (hz [c])]

/-- **A map of the passing word commuting with the projection and with the passages passes the cable.** -/
theorem wcable_comm_left {q : h ⟶ h} (hq : q ≫ E = E ≫ q)
    (hpq : ∀ c, (q ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c ≫ ((⟨[c]⟩ : WordCat laws) ◁ q)) :
    ∀ x : List (Fin R.letters),
      (q ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x = wcable laws E p x ≫ ((⟨x⟩ : WordCat laws) ◁ q)
  | [] => by
    change (q ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv =
      ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) ≫ (𝟙_ (WordCat laws) ◁ q)
    rw [MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hq, Category.assoc, Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality]
  | c :: x => by
    change (q ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p c) (wcable laws E p x) =
      cab (p c) (wcable laws E p x) ≫ (((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ q)
    rw [whiskerRight_cab, hpq, cab_comp_whiskerLeft, wcable_comm_left hq hpq x, cab_whiskerLeft]

/-- **The cable of the passages restricted to a projection** of the passing word below `E` and commuting with the
passages is the cable restricted to the projection. -/
theorem wcable_restrict {q : h ⟶ h} (hqE : q ≫ E = q) (hqq : q ≫ q = q)
    (hpq : ∀ c, (q ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = p c ≫ ((⟨[c]⟩ : WordCat laws) ◁ q)) :
    ∀ x : List (Fin R.letters), wcable laws q (fun c => (q ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c ≫
      ((⟨[c]⟩ : WordCat laws) ◁ q)) x = (q ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x
  | [] => by
    change (ρ_ h).hom ≫ q ≫ (λ_ h).inv = (q ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv
    rw [MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hqE]
  | c :: x => by
    have hpe : ((q ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ q) =
        (q ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c := by
      rw [Category.assoc, ← hpq, ← MonoidalCategory.comp_whiskerRight_assoc, hqq]
    change cab ((q ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c ≫ ((⟨[c]⟩ : WordCat laws) ◁ q)) (wcable laws q _ x) =
      (q ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p c) (wcable laws E p x)
    rw [wcable_restrict hqE hqq hpq x, whiskerRight_cab, ← Category.assoc (q ▷ _) (p c), cab_comp_whiskerLeft,
      ← MonoidalCategory.comp_whiskerRight_assoc, hqq]
    conv_rhs => rw [← hpe, cab_comp_whiskerLeft]

/-- **A product of the passing word natural for the passages is natural for the cable.** -/
theorem wcable_mul {M : h ⊗ h ⟶ h} (hME : M ≫ E = M) (hEM : (E ⊗ₘ E) ≫ M = M)
    (hp : ∀ c, (M ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c = twoCable (p c) (p c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ M)) :
    ∀ x : List (Fin R.letters), (M ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x =
      twoCable (wcable laws E p x) (wcable laws E p x) ≫ ((⟨x⟩ : WordCat laws) ◁ M)
  | [] => by
    change (M ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv =
      twoCable ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) ((ρ_ h).hom ≫ E ≫ (λ_ h).inv) ≫ (𝟙_ (WordCat laws) ◁ M)
    rw [twoCable_unit, MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hME, Category.assoc, Category.assoc,
      ← MonoidalCategory.leftUnitor_inv_naturality, reassoc_of% hEM]
  | c :: x => by
    change (M ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p c) (wcable laws E p x) =
      twoCable (cab (p c) (wcable laws E p x)) (cab (p c) (wcable laws E p x)) ≫
        (((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ M)
    exact Structure.whiskerRight_cab_mul (hp c) (wcable_mul hME hEM hp x)

/-- **A unit of the passing word flipped by the passages is flipped by the cable.** -/
theorem wcable_unit {U : 𝟙_ (WordCat laws) ⟶ h} (hUE : U ≫ E = U)
    (hp : ∀ c, (U ▷ (⟨[c]⟩ : WordCat laws)) ≫ p c =
      (λ_ (⟨[c]⟩ : WordCat laws)).hom ≫ (ρ_ (⟨[c]⟩ : WordCat laws)).inv ≫ ((⟨[c]⟩ : WordCat laws) ◁ U)) :
    ∀ x : List (Fin R.letters), (U ▷ (⟨x⟩ : WordCat laws)) ≫ wcable laws E p x =
      (λ_ (⟨x⟩ : WordCat laws)).hom ≫ (ρ_ (⟨x⟩ : WordCat laws)).inv ≫ ((⟨x⟩ : WordCat laws) ◁ U)
  | [] => by
    change (U ▷ 𝟙_ (WordCat laws)) ≫ (ρ_ h).hom ≫ E ≫ (λ_ h).inv =
      (λ_ (𝟙_ (WordCat laws))).hom ≫ (ρ_ (𝟙_ (WordCat laws))).inv ≫ (𝟙_ (WordCat laws) ◁ U)
    rw [MonoidalCategory.rightUnitor_naturality_assoc, reassoc_of% hUE]
    monoidal
  | c :: x => by
    change (U ▷ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)) ≫ cab (p c) (wcable laws E p x) =
      (λ_ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)).hom ≫ (ρ_ ((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩)).inv ≫
        (((⟨[c]⟩ : WordCat laws) ⊗ ⟨x⟩) ◁ U)
    exact Structure.whiskerRight_cab_unit (hp c) (wcable_unit hUE hp x)

end Cable

/-- **The cable of the passages of two blocks is the passage of the two blocks by their cables**: the block `Y`
passes first. -/
theorem wcable_twoCable {X Y : WordCat laws} (EX : X ⟶ X) (EY : Y ⟶ Y)
    (qX : ∀ c, X ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ X) (qY : ∀ c, Y ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ Y) :
    ∀ x : List (Fin R.letters), wcable laws (EX ⊗ₘ EY) (fun c => twoCable (qY c) (qX c)) x =
      twoCable (wcable laws EY qY x) (wcable laws EX qX x)
  | [] => by
    change (ρ_ (X ⊗ Y)).hom ≫ (EX ⊗ₘ EY) ≫ (λ_ (X ⊗ Y)).inv =
      twoCable ((ρ_ Y).hom ≫ EY ≫ (λ_ Y).inv) ((ρ_ X).hom ≫ EX ≫ (λ_ X).inv)
    rw [twoCable_unit]
  | c :: x => by
    change cab (twoCable (qY c) (qX c)) (wcable laws (EX ⊗ₘ EY) (fun c => twoCable (qY c) (qX c)) x) =
      twoCable (cab (qY c) (wcable laws EY qY x)) (cab (qX c) (wcable laws EX qX x))
    rw [wcable_twoCable EX EY qX qY x, twoCable_cab]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
