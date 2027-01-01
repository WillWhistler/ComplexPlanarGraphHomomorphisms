module

public import SymPlGH.Evaluation.Odd.Chains.BimTwistWords
public import SymPlGH.Evaluation.Odd.Detectors.WordDensity

/-!
# The words in the wire of a chain core and the cables of its probe (Section 15)

Section 15 (the chain `R` and its mate
`Rᵛ`), on a chain core (the chains without the resolutions of the identity by the positions, Section 15).

* `ChainCore.letter`, `ChainCore.wordObj`, `ChainCore.cablePassage`: the letters `W`, `Wᵛ`, the words in them and the
  cable of passages through the letters along a word, as for chain data;
* `ChainCore.leftPassage`, `ChainCore.rightPassage`, `cablePassage_actual`, `cablePassage_mul`, `cablePassage_unit`:
  the passages of the left and the right probe through the letters and their cables are actual, natural for the
  product and flip the unit;
* `BimCat.wordTwistCore`, `BimCat.LetterPassTwist`, `BimCat.cablePassage_twist_core`: the twisted unitaries of the
  words of a chain datum and of a chain core, and the cables of intertwined passages through them.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure ReadWords
  SymPlGH.Evaluation.Odd.Detectors

universe u v

section Generic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {act : ActualClass d}

namespace ChainCore

variable (D : ChainCore d act)

/-- The letters of the words: `W` (`false`) and `Wᵛ` (`true`). -/
def letter : Bool → C
  | false => D.W
  | true => D.Wd

/-- The independent product of the letters of a word; the empty word is the unit. -/
def wordObj : List Bool → C
  | [] => 𝟙_ C
  | b :: T => D.letter b ⊗ wordObj T

/-- The passage of an object through every word, cabled from its passages through the letters. -/
def cablePassage {A : C} (p : ∀ b, Passage d A (D.letter b)) : ∀ T, Passage d A (D.wordObj T)
  | [] => Passage.throughUnit A
  | b :: T => (p b).cable (cablePassage p T)

/-- The passages of the left probe through the letters: the chain and its mate. -/
def leftPassage : ∀ b, Passage d D.P.obj (D.letter b)
  | false => D.R
  | true => D.Rd

/-- The left passages of a chain core are actual. -/
theorem leftPassage_actual : ∀ b, (D.leftPassage b).map ∈ act.actual
  | false => D.R_actual
  | true => D.Rd_actual

/-- The left passages of a chain core are natural for the multiplication of `P`. -/
theorem leftPassage_mul : ∀ b, (D.leftPassage b).MulNatural D.P
  | false => D.R_mul
  | true => D.Rd_mul

/-- The left passages of a chain core respect the unit of `P`. -/
theorem leftPassage_unit : ∀ b, (D.leftPassage b).UnitFlip D.P
  | false => D.R_unit
  | true => D.Rd_unit

/-- The passages of the right probe through the letters: the chain of the mirror shore and its mate. -/
def rightPassage : ∀ b, Passage d D.Q.obj (D.letter b)
  | false => D.S
  | true => D.Sd

/-- The right passages of a chain core are actual. -/
theorem rightPassage_actual : ∀ b, (D.rightPassage b).map ∈ act.actual
  | false => D.S_actual
  | true => D.Sd_actual

/-- The right passages of a chain core are natural for the multiplication of `Q`. -/
theorem rightPassage_mul : ∀ b, (D.rightPassage b).MulNatural D.Q
  | false => D.S_mul
  | true => D.Sd_mul

/-- The right passages of a chain core respect the unit of `Q`. -/
theorem rightPassage_unit : ∀ b, (D.rightPassage b).UnitFlip D.Q
  | false => D.S_unit
  | true => D.Sd_unit

variable {D}

/-- The cable passage through every word of actual letter passages is actual. -/
theorem cablePassage_actual {A : C} {q : ∀ b, Passage d A (D.letter b)} (hq : ∀ b, (q b).map ∈ act.actual) :
    ∀ T, (D.cablePassage q T).map ∈ act.actual
  | [] => throughUnit_actual _
  | b :: T => cable_actual (hq b) (cablePassage_actual hq T)

/-- The cable passage through every word is natural for multiplication when the letter passages
    are. -/
theorem cablePassage_mul (A : FrobeniusAlgebra d) {q : ∀ b, Passage d A.obj (D.letter b)}
    (hq : ∀ b, (q b).MulNatural A) : ∀ T, (D.cablePassage q T).MulNatural A
  | [] => throughUnit_mulNatural _
  | b :: T => cable_mulNatural _ (hq b) (cablePassage_mul A hq T)

/-- The cable passage through every word respects the unit when the letter passages do. -/
theorem cablePassage_unit (A : FrobeniusAlgebra d) {q : ∀ b, Passage d A.obj (D.letter b)}
    (hq : ∀ b, (q b).UnitFlip A) : ∀ T, (D.cablePassage q T).UnitFlip A
  | [] => throughUnit_unitFlip _
  | b :: T => cable_unitFlip _ (hq b) (cablePassage_unit A hq T)

end ChainCore

end Generic

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {a : K ≃⋆ₐ[ℂ] K}

namespace BimCat

/-- **Maps intertwined through equal maps**: `U f₁ = f₂ U'` from `f₁ = g₁`, `f₂ = g₂` and `U g₁ = g₂ U'`. -/
theorem mat_comm_of_eq {X Y X' Y' : BimCat F} {U : Matrix Y'.bim.ι Y.bim.ι ℂ} {U' : Matrix X'.bim.ι X.bim.ι ℂ}
    {f₁ g₁ : X ⟶ Y} {f₂ g₂ : X' ⟶ Y'} (h₁ : f₁ = g₁) (h₂ : f₂ = g₂) (h : U * mat g₁ = mat g₂ * U') :
    U * mat f₁ = mat f₂ * U' := by
  subst h₁ h₂
  exact h

variable {L₁ L₂ : Type} {read₁ : L₁ → BimCat F} {read₂ : L₂ → BimCat F}
  {act₁ : ActualClass (dagger read₁ (bimMonoidalDagger (F := F)))}
  {act₂ : ActualClass (dagger read₂ (bimMonoidalDagger (F := F)))}
  (D₁ : ChainData (dagger read₁ (bimMonoidalDagger (F := F))) act₁)
  (D₂ : ChainCore (dagger read₂ (bimMonoidalDagger (F := F))) act₂)
  (uL : ∀ b, TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b))
    (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b)))

/-- **The twisted unitary of a word in `W` and `Wᵛ`** between a chain datum and a chain core: the balanced product of
those of its letters. -/
def wordTwistCore (T : List Bool) : TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.wordObj T))
    (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.wordObj T)) :=
  List.rec (motive := fun T => TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ (D₁.wordObj T))
      (SymPlGH.Decision.Spaces.Words.real read₂ (D₂.wordObj T)))
    (TwistIso.unit F a) (fun b _ ih => (uL b).tensor ih) T

/-- The words of a chain datum and a chain core with the twisted unitary between them. -/
abbrev twWordCore (T : List Bool) : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read₁ (D₁.wordObj T), SymPlGH.Decision.Spaces.Words.real read₂ (D₂.wordObj T),
    wordTwistCore D₁ D₂ uL T⟩

/-- The letters of a chain datum and a chain core with the twisted unitary between them. -/
abbrev twLetterCore (b : Bool) : Twisted F a :=
  ⟨SymPlGH.Decision.Spaces.Words.real read₁ (D₁.letter b), SymPlGH.Decision.Spaces.Words.real read₂ (D₂.letter b),
    uL b⟩

variable {X₁ : Words read₁} {X₂ : Words read₂}
  (p₁ : ∀ b, Passage (dagger read₁ (bimMonoidalDagger (F := F))) X₁ (D₁.letter b))
  (p₂ : ∀ b, Passage (dagger read₂ (bimMonoidalDagger (F := F))) X₂ (D₂.letter b))
  (uX : TwistIso a (SymPlGH.Decision.Spaces.Words.real read₁ X₁) (SymPlGH.Decision.Spaces.Words.real read₂ X₂))

/-- **Passages through the letters of a chain datum and of a chain core intertwined** by the twisted unitaries of the
letters and of the passing object. -/
def LetterPassTwist : Prop :=
  ∀ b, ((uL b).tensor uX).U * mat (p₁ b).map.hom = mat (p₂ b).map.hom * (uX.tensor (uL b)).U

variable (hp : LetterPassTwist D₁ D₂ uL p₁ p₂ uX)

/-- The passages through the letters of a chain datum and a chain core as maps of twisted correspondences. -/
abbrev twLetterPassCore (b : Bool) : twObj uX ⊗ twLetterCore D₁ D₂ uL b ⟶ twLetterCore D₁ D₂ uL b ⊗ twObj uX :=
  ⟨(p₁ b).map.hom, (p₂ b).map.hom, hp b⟩

include hp in
/-- **The cables of intertwined passages through the words of a chain datum and of a chain core are intertwined by
the twisted unitaries of the words.** -/
theorem cablePassage_twist_core (T : List Bool) :
    ((wordTwistCore D₁ D₂ uL T).tensor uX).U * mat (D₁.cablePassage p₁ T).map.hom =
      mat (D₂.cablePassage p₂ T).map.hom * (uX.tensor (wordTwistCore D₁ D₂ uL T)).U := by
  induction T with
  | nil => exact ((ρ_ (twObj uX)).hom ≫ (λ_ (twObj uX)).inv).comm
  | cons b T ih =>
    exact ((α_ (twObj uX) (twLetterCore D₁ D₂ uL b) (twWordCore D₁ D₂ uL T)).inv ≫
      (twLetterPassCore D₁ D₂ uL p₁ p₂ uX hp b ▷ twWordCore D₁ D₂ uL T) ≫
      (α_ (twLetterCore D₁ D₂ uL b) (twObj uX) (twWordCore D₁ D₂ uL T)).hom ≫
      (twLetterCore D₁ D₂ uL b ◁
        (⟨(D₁.cablePassage p₁ T).map.hom, (D₂.cablePassage p₂ T).map.hom, ih⟩ :
          twObj uX ⊗ twWordCore D₁ D₂ uL T ⟶ twWordCore D₁ D₂ uL T ⊗ twObj uX)) ≫
      (α_ (twLetterCore D₁ D₂ uL b) (twWordCore D₁ D₂ uL T) (twObj uX)).inv).comm

end BimCat

end SymPlGH.Evaluation.Odd.Chains
