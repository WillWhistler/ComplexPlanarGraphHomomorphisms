module

public import SymPlGH.Evaluation.Odd.Chains.ChainData
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Total-zero lifts and their passages through words (Lemma 15.16, preamble)

Lemma 15.16 (the lift `X` of a total-zero range `P_B B`, the range of the
projection that `P_B` induces on the corresponding word in `P`, and `r_T`, the passage of `X`
through an independent product `T` of `W` and `Wᵛ`, the empty product included), and
Section 15 (words).

On a `ChainData d act`:

* `ChainData.letter b` is `W` for `b = false` and `Wᵛ` for `b = true`; `ChainData.wordObj T` is
  the independent product of the letters of `T : List Bool`, the empty word being the unit `K`.
* `Passage.cable` is the passage of an object through a tensor product of two carriers, letter
  after letter; `Passage.tensorLeft` the passage of a tensor product of two objects through one
  carrier, factor after factor; `Passage.restrict` the passage of the range of a projection that
  commutes with a passage.
* `ProbeSide` is a probe with its passages through `W` and `Wᵛ`: the left probe `P` with the chain
  `R` and its mate `Rᵛ` (`ChainData.leftSide`), the right probe `Q` with `S`, `Sᵛ`
  (`ChainData.rightSide`). The mirror statements of Lemma 15.16 and Section 15 are the same theorems at
  `rightSide`.
* `TotalZeroLift D s` is the range of an actual orthogonal projection on a power `Pⁿ` of the probe
  commuting with the passages of `Pⁿ` through `W` and `Wᵛ`; `TotalZeroLift.wordPassage T` is the
  passage `r_T` of the lift through the word `T`.

The probe is a special dagger Frobenius algebra, so its dual is `P` itself through the cup
`μ^* η`; words in `P` and `Pᵛ` are therefore powers of `P`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

namespace LiftDagger

variable (d : MonoidalDagger C)

/-- The adjoint of a composite is the reversed composite of the adjoints. -/
@[simp] theorem adjoint_comp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    d.adjoint (f ≫ g) = d.adjoint g ≫ d.adjoint f := d.adjoint_comp f g

/-- The adjoint of a left whiskering is the left whiskering of the adjoint. -/
@[simp] theorem adjoint_whiskerLeft' (X : C) {Y Z : C} (f : Y ⟶ Z) :
    d.adjoint (X ◁ f) = X ◁ d.adjoint f := d.adjoint_whiskerLeft X f

/-- The adjoint of a right whiskering is the right whiskering of the adjoint. -/
@[simp] theorem adjoint_whiskerRight' {X Y : C} (f : X ⟶ Y) (Z : C) :
    d.adjoint (f ▷ Z) = d.adjoint f ▷ Z := d.adjoint_whiskerRight f Z

/-- The adjoint of the associator is its inverse. -/
@[simp] theorem adjoint_associator_hom (X Y Z : C) :
    d.adjoint (α_ X Y Z).hom = (α_ X Y Z).inv := d.adjoint_associator X Y Z

/-- The adjoint of the inverse associator is the associator. -/
@[simp] theorem adjoint_associator_inv (X Y Z : C) :
    d.adjoint (α_ X Y Z).inv = (α_ X Y Z).hom := by
  rw [← d.adjoint_associator, d.adjoint_adjoint]

/-- The adjoint of the left unitor is its inverse. -/
@[simp] theorem adjoint_leftUnitor_hom (X : C) : d.adjoint (λ_ X).hom = (λ_ X).inv :=
  d.adjoint_leftUnitor X

/-- The adjoint of the inverse left unitor is the left unitor. -/
@[simp] theorem adjoint_leftUnitor_inv (X : C) : d.adjoint (λ_ X).inv = (λ_ X).hom := by
  rw [← d.adjoint_leftUnitor, d.adjoint_adjoint]

/-- The adjoint of the right unitor is its inverse. -/
@[simp] theorem adjoint_rightUnitor_hom (X : C) : d.adjoint (ρ_ X).hom = (ρ_ X).inv :=
  d.adjoint_rightUnitor X

/-- The adjoint of the inverse right unitor is the right unitor. -/
@[simp] theorem adjoint_rightUnitor_inv (X : C) : d.adjoint (ρ_ X).inv = (ρ_ X).hom := by
  rw [← d.adjoint_rightUnitor, d.adjoint_adjoint]

/-- The adjoint of an identity is the identity. -/
@[simp] theorem adjoint_id' (X : C) : d.adjoint (𝟙 X) = 𝟙 X := d.adjoint_id X

/-- The adjoint is an involution. -/
@[simp] theorem adjoint_adjoint' {X Y : C} (f : X ⟶ Y) : d.adjoint (d.adjoint f) = f :=
  d.adjoint_adjoint f

end LiftDagger

open LiftDagger

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.Evaluation.Odd.Structure.Passage

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- The passage of an object through the unit: the unitors. -/
def throughUnit (A : C) : Passage d A (𝟙_ C) where
  map := (ρ_ A).hom ≫ (λ_ A).inv
  unitary_left := by simp
  unitary_right := by simp

/-- The passage of the unit through a carrier: the unitors. -/
def ofUnit (Z : C) : Passage d (𝟙_ C) Z where
  map := (λ_ Z).hom ≫ (ρ_ Z).inv
  unitary_left := by simp
  unitary_right := by simp

/-- **The cabled passage** through `Z₁ ⊗ Z₂`: pass `Z₁`, then `Z₂` (Lemma 15.16 preamble, the passage
`r_T` through an independent product). -/
def cable {A Z₁ Z₂ : C} (p : Passage d A Z₁) (q : Passage d A Z₂) : Passage d A (Z₁ ⊗ Z₂) where
  map := (α_ A Z₁ Z₂).inv ≫ (p.map ▷ Z₂) ≫ (α_ Z₁ A Z₂).hom ≫ (Z₁ ◁ q.map) ≫ (α_ Z₁ Z₂ A).inv
  unitary_left := by
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_associator_inv, Category.assoc]
    simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, q.unitary_left,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, p.unitary_left, MonoidalCategory.id_whiskerRight,
      Iso.inv_hom_id]
  unitary_right := by
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_associator_inv, Category.assoc]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, p.unitary_right,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, q.unitary_right, MonoidalCategory.whiskerLeft_id,
      Iso.hom_inv_id]

/-- **The passage of a tensor product** `A ⊗ B` through one carrier: pass `B`, then `A` (the
right side of the multiplication square `MulNatural`). -/
def tensorLeft {A B Z : C} (p : Passage d A Z) (q : Passage d B Z) : Passage d (A ⊗ B) Z where
  map := (α_ A B Z).hom ≫ (A ◁ q.map) ≫ (α_ A Z B).inv ≫ (p.map ▷ B) ≫ (α_ Z A B).hom
  unitary_left := by
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_associator_inv, Category.assoc]
    simp only [Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, p.unitary_left,
      MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, q.unitary_left, MonoidalCategory.whiskerLeft_id,
      Iso.hom_inv_id]
  unitary_right := by
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_associator_hom,
      adjoint_associator_inv, Category.assoc]
    simp only [Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, q.unitary_right,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc, p.unitary_right, MonoidalCategory.id_whiskerRight,
      Iso.inv_hom_id]

/-- **The passage of a range** (Lemma 15.16, the range of the projection that `P_B` induces):
for an isometric inclusion `i : X → D` whose range projection `i^* i` commutes with a passage of
`D`, the compression `(i ▷ Z) p (Z ◁ i^*)` is a passage of `X`. -/
def restrict {D X Z : C} (p : Passage d D Z) (i : X ⟶ D) (iso : i ≫ d.adjoint i = 𝟙 X)
    (comm : ((d.adjoint i ≫ i) ▷ Z) ≫ p.map = p.map ≫ (Z ◁ (d.adjoint i ≫ i))) :
    Passage d X Z where
  map := (i ▷ Z) ≫ p.map ≫ (Z ◁ d.adjoint i)
  unitary_left := by
    have ii : i ≫ d.adjoint i ≫ i = i := by rw [← Category.assoc, iso, Category.id_comp]
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint',
      Category.assoc]
    calc i ▷ Z ≫ p.map ≫ Z ◁ d.adjoint i ≫ Z ◁ i ≫ d.adjoint p.map ≫ d.adjoint i ▷ Z
        = i ▷ Z ≫ (p.map ≫ Z ◁ (d.adjoint i ≫ i)) ≫ d.adjoint p.map ≫ d.adjoint i ▷ Z := by
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = i ▷ Z ≫ ((d.adjoint i ≫ i) ▷ Z) ≫ (p.map ≫ d.adjoint p.map) ≫ d.adjoint i ▷ Z := by
          rw [← comm]; simp only [Category.assoc]
      _ = 𝟙 _ := by
          rw [p.unitary_left, Category.id_comp, ← MonoidalCategory.comp_whiskerRight_assoc, ii,
            ← MonoidalCategory.comp_whiskerRight, iso, MonoidalCategory.id_whiskerRight]
  unitary_right := by
    have ii : i ≫ d.adjoint i ≫ i = i := by rw [← Category.assoc, iso, Category.id_comp]
    have comm' : d.adjoint p.map ≫ ((d.adjoint i ≫ i) ▷ Z) ≫ p.map = Z ◁ (d.adjoint i ≫ i) := by
      rw [comm, ← Category.assoc, p.unitary_right, Category.id_comp]
    simp only [adjoint_comp', adjoint_whiskerLeft', adjoint_whiskerRight', adjoint_adjoint',
      Category.assoc]
    calc Z ◁ i ≫ d.adjoint p.map ≫ d.adjoint i ▷ Z ≫ i ▷ Z ≫ p.map ≫ Z ◁ d.adjoint i
        = Z ◁ i ≫ (d.adjoint p.map ≫ ((d.adjoint i ≫ i) ▷ Z) ≫ p.map) ≫ Z ◁ d.adjoint i := by
          simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
      _ = 𝟙 _ := by
          rw [comm', ← MonoidalCategory.whiskerLeft_comp_assoc, ii,
            ← MonoidalCategory.whiskerLeft_comp, iso, MonoidalCategory.whiskerLeft_id]

end SymPlGH.Evaluation.Odd.Structure.Passage

namespace SymPlGH.Evaluation.Odd.Chains.ChainData

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Detectors.LiftDagger

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable {d : MonoidalDagger C} {act : ActualClass d} (D : ChainData d act)

/-- The letters of the words: `W` (`false`) and `Wᵛ` (`true`). -/
def letter : Bool → C
  | false => D.W
  | true => D.Wd

/-- The independent product of the letters of a word (Section 15); the empty word is `K`. -/
def wordObj : List Bool → C
  | [] => 𝟙_ C
  | b :: T => D.letter b ⊗ wordObj T

/-- The wire word of the empty list is the unit. -/
@[simp] theorem wordObj_nil : D.wordObj [] = 𝟙_ C := rfl

/-- The wire word of `b :: T` is the letter `b` tensored with the word of `T`. -/
@[simp] theorem wordObj_cons (b : Bool) (T : List Bool) :
    D.wordObj (b :: T) = D.letter b ⊗ D.wordObj T := rfl

/-- The passage of an object through every word, cabled from its passages through the letters. -/
def cablePassage {A : C} (p : ∀ b, Passage d A (D.letter b)) : ∀ T, Passage d A (D.wordObj T)
  | [] => Passage.throughUnit A
  | b :: T => (p b).cable (cablePassage p T)

/-- A probe with its passages through `W` and `Wᵛ` (for Lemma 15.16). -/
structure ProbeSide where
  probe : FrobeniusAlgebra d
  toW : Passage d probe.obj D.W
  toWd : Passage d probe.obj D.Wd
  toW_actual : toW.map ∈ act.actual
  toWd_actual : toWd.map ∈ act.actual

/-- The left chain: the probe `P` with the chain `R` and its mate. -/
def leftSide : D.ProbeSide := ⟨D.P, D.R, D.Rd, D.R_actual, D.Rd_actual⟩

/-- The right chain: the probe `Q` with the chain `S` and its mate. -/
def rightSide : D.ProbeSide := ⟨D.Q, D.S, D.Sd, D.S_actual, D.Sd_actual⟩

namespace ProbeSide

variable {D} (s : D.ProbeSide)

/-- The passage of the probe through a letter. -/
def letterPassage : ∀ b, Passage d s.probe.obj (D.letter b)
  | false => s.toW
  | true => s.toWd

/-- The powers `Pⁿ` of the probe. -/
def power : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => s.probe.obj ⊗ power n

/-- The passage of `Pⁿ` through a letter, factor after factor. -/
def powerPassage (b : Bool) : ∀ n, Passage d (s.power n) (D.letter b)
  | 0 => Passage.ofUnit _
  | n + 1 => (s.letterPassage b).tensorLeft (powerPassage b n)

end ProbeSide

end SymPlGH.Evaluation.Odd.Chains.ChainData

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  LiftDagger

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable {d : MonoidalDagger C} {act : ActualClass d}

/-- **A total-zero lift** (Lemma 15.16 and Section 15): the range of an actual orthogonal
projection on a power of the probe, split by an actual isometric inclusion, whose projection commutes
with the passages of the power through `W` and `Wᵛ` (`P_B` passes the S-host and the seed cables,
so in the representative of Section 15 it induces a projection by acting on the probe in the
middle). -/
structure TotalZeroLift {D : ChainData d act} (s : D.ProbeSide) where
  /-- The length of the word in the probe. -/
  n : ℕ
  /-- The range object `X`. -/
  range : C
  /-- The inclusion of the range into the word `Pⁿ`. -/
  incl : range ⟶ s.power n
  incl_actual : incl ∈ act.actual
  incl_iso : incl ≫ d.adjoint incl = 𝟙 range
  /-- The projection passes the probe passages through the letters. -/
  passes : ∀ b, ((d.adjoint incl ≫ incl) ▷ D.letter b) ≫ (s.powerPassage b n).map =
    (s.powerPassage b n).map ≫ (D.letter b ◁ (d.adjoint incl ≫ incl))

namespace TotalZeroLift

variable {D : ChainData d act} {s : D.ProbeSide} (X : TotalZeroLift s)

/-- The projection `P_B` on `Pⁿ` whose range is the lift. -/
def proj : s.power X.n ⟶ s.power X.n := d.adjoint X.incl ≫ X.incl

/-- The projection of a total-zero lift is idempotent. -/
theorem proj_idem : X.proj ≫ X.proj = X.proj := by
  simp only [proj, Category.assoc]
  rw [← Category.assoc X.incl, X.incl_iso, Category.id_comp]

/-- The projection of a total-zero lift is self-adjoint. -/
theorem proj_adjoint : d.adjoint X.proj = X.proj := by simp [proj]

/-- The projection of a total-zero lift is actual. -/
theorem proj_actual : X.proj ∈ act.actual :=
  act.comp_mem (act.adjoint_mem X.incl_actual) X.incl_actual

/-- The passage of the lift through a letter. -/
def letterPassage (b : Bool) : Passage d X.range (D.letter b) :=
  (s.powerPassage b X.n).restrict X.incl X.incl_iso (X.passes b)

/-- **The passage `r_T` of the lift through a word** (Lemma 15.16 preamble). -/
def wordPassage : ∀ T, Passage d X.range (D.wordObj T) := D.cablePassage X.letterPassage

end TotalZeroLift

end SymPlGH.Evaluation.Odd.Detectors
