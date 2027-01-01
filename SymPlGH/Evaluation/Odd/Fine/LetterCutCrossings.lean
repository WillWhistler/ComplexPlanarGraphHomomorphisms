module

public import SymPlGH.Evaluation.Odd.Fine.FineCutCrossings
public import SymPlGH.Evaluation.Odd.Fine.FineCodeLibrary

/-!
# The crossings of a cut in the balanced word category from its passages through the letters
(Lemmas 15.16 and 15.17)

See Lemmas 13.19 and 15.16.

Let `K` be a cut of the balanced word category of a family of letters.

* `CutLetterPassages K`: unitary passages of each strand through every letter; `CutLetterPassages.detector p`, the
  passage of the strand `p` through every word, cabled (`wordDetector`).
* `CutLetterLaws`: the laws of the crossings on the letters: the twist and its adjoint, naturality for the products,
  units and positions of both strands, the braid relation of a strand with the passage of a strand through a letter,
  the unit flip, product law and vacuum covariance in the passing slot at each letter, the trivial monodromy of the
  vacua and the scalar closed arrows.
* `CutLetterLaws.braid_word`, `flipUnit_word`, `flipMul_word`, `flipVac_word`: the braid relations and the
  passing-slot laws on every word, by induction on the word.
* `CutLetterLaws.crossings`: **the crossings of the cut**, a `CutCrossings K`.
* `cutLetter_scalar`: at a passing component of opened letters, when the two strands are letters, the closed arrows
  natural for both strands are scalars (`bal_scalar_of_passes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains

attribute [local instance] StrandComponent.positionGroup

section Word

variable {𝕂 : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] {F : RefFrobenius 𝕂} {L : Type}
  {A : L → BimCat F} {R : PositiveRead (BalObj.monoidalDagger A)}

/-- **Unitary passages of the two strands of a cut through every letter** (Lemmas 13.19 and 15.16). -/
structure CutLetterPassages (K : CutStrands R) where
  lp : ∀ (p : Bool) (l : L), (K.strand p).A.obj ⊗ letterObj A l ⟶ letterObj A l ⊗ (K.strand p).A.obj
  unitary : ∀ p l, (BalObj.monoidalDagger A).adjoint (lp p l) ≫ lp p l = 𝟙 _
  unitary' : ∀ p l, lp p l ≫ (BalObj.monoidalDagger A).adjoint (lp p l) = 𝟙 _

namespace CutLetterPassages

variable {K : CutStrands R} (P : CutLetterPassages K)

/-- **The passage of the strand `p` through every word**, cabled from its passages through the letters. -/
def detector (p : Bool) : DetectorPassage (BalObj.monoidalDagger A) :=
  wordDetector (K.strand p).A.obj (P.lp p) (P.unitary p) (P.unitary' p)

/-- The passages of the two strands through every word. -/
def toCutDetectors : CutDetectors K where
  pass p T := (P.detector p).pass T
  tensor p T T' := (P.detector p).tensor T T'
  unit p := (P.detector p).unit
  unitary p T := (P.detector p).unitary T
  unitary' p T := (P.detector p).unitary' T

theorem toCutDetectors_X (p : Bool) : P.toCutDetectors.X p = P.detector p := rfl

end CutLetterPassages

/-- **The laws of the crossings of a cut on the letters** (Lemmas 15.16 and 15.17): the
passage of `D_L` through `D_R` is the twist `τ` and that of `D_R` through `D_L` its adjoint; the products, units and
positions of both strands are natural for both passages; each strand passage is natural for the passage of each
strand through each letter (the braid relations); at each letter the unit of the passing strand flips, its product
passes as the cable and its vacuum projection is covariant; the vacuum of each strand has trivial monodromy with that
strand; the closed arrows natural for both strands are scalars. -/
structure CutLetterLaws {K : CutStrands R} (P : CutLetterPassages K) : Prop where
  twist : (P.detector false).pass (K.strand true).A.obj = K.τ
  twistBack : (P.detector true).pass (K.strand false).A.obj = (BalObj.monoidalDagger A).adjoint K.τ
  natMul : ∀ p p', (P.detector p).Natural (K.strand p').A.mul
  natUnit : ∀ p p', (P.detector p).Natural (K.strand p').A.unit
  natProj : ∀ p p' (g : (K.strand p').ι), (P.detector p).Natural ((K.strand p').proj g)
  braid : ∀ p p' (l : L), (P.detector p).Natural (P.lp p' l)
  flipUnit : ∀ p (l : L), (P.detector p).UnitFlip (K.strand p).A.unit (letterObj A l)
  flipMul : ∀ p (l : L), (P.detector p).MulFlip (K.strand p).A.mul (letterObj A l)
  flipVac : ∀ p (l : L), (P.detector p).EndoFlip ((K.strand p).proj (K.strand p).vac) (letterObj A l)
  vacuumLeft : ∀ p, ((K.strand p).proj (K.strand p).vac ▷ (K.strand p).A.obj) ≫
      (P.detector p).pass (K.strand p).A.obj ≫ (P.detector p).pass (K.strand p).A.obj =
    (K.strand p).proj (K.strand p).vac ▷ (K.strand p).A.obj
  vacuumRight : ∀ p, ((K.strand p).A.obj ◁ (K.strand p).proj (K.strand p).vac) ≫
      (P.detector p).pass (K.strand p).A.obj ≫ (P.detector p).pass (K.strand p).A.obj =
    (K.strand p).A.obj ◁ (K.strand p).proj (K.strand p).vac
  scalar : ∀ z : 𝟙_ (BalObj A) ⟶ 𝟙_ (BalObj A), (∀ p, (P.detector p).Natural z) → ∃ a : ℂ, z = a • 𝟙 _

namespace CutLetterLaws

variable {K : CutStrands R} {P : CutLetterPassages K} (h : CutLetterLaws P)

include h in
/-- **The braid relations on every word**: the passage of the strand `p` is natural for the passage of `p'` through
every word. -/
theorem braid_word (p p' : Bool) : ∀ T : BalObj A, (P.detector p).Natural ((P.detector p').pass T)
  | ⟨.empty⟩ => by
    change (P.detector p).Natural ((ρ_ _).hom ≫ (λ_ _).inv)
    refine DetectorPassage.natural_comp (DetectorPassage.natural_rightUnitor _) ?_
    have e := DetectorPassage.natural_adjoint (X := P.detector p)
      (DetectorPassage.natural_leftUnitor (K.strand p').A.obj)
    rwa [(BalObj.monoidalDagger A).adjoint_leftUnitor] at e
  | ⟨.letter l⟩ => h.braid p p' l
  | ⟨.tensor U W⟩ => by
    change (P.detector p).Natural (cablePass' ((P.detector p').pass ⟨U⟩) ((P.detector p').pass ⟨W⟩))
    have ai : ∀ X Y Z : BalObj A, (P.detector p).Natural (α_ X Y Z).inv := fun X Y Z => by
      have e := DetectorPassage.natural_adjoint (X := P.detector p) (DetectorPassage.natural_associator X Y Z)
      rwa [(BalObj.monoidalDagger A).adjoint_associator] at e
    unfold cablePass'
    exact DetectorPassage.natural_comp (ai _ _ _) (DetectorPassage.natural_comp
      (DetectorPassage.natural_whiskerRight (braid_word p p' ⟨U⟩) _) (DetectorPassage.natural_comp
        (DetectorPassage.natural_associator _ _ _) (DetectorPassage.natural_comp
          (DetectorPassage.natural_whiskerLeft _ (braid_word p p' ⟨W⟩)) (ai _ _ _))))

include h in
/-- The unit of the passing strand flips through every word. -/
theorem flipUnit_word (p : Bool) : ∀ T : BalObj A, (P.detector p).UnitFlip (K.strand p).A.unit T
  | ⟨.empty⟩ => DetectorPassage.unitFlip_unit _ _
  | ⟨.letter l⟩ => h.flipUnit p l
  | ⟨.tensor U W⟩ => (flipUnit_word p ⟨U⟩).tensor (flipUnit_word p ⟨W⟩)

include h in
/-- The product of the passing strand passes every word as the cable. -/
theorem flipMul_word (p : Bool) : ∀ T : BalObj A, (P.detector p).MulFlip (K.strand p).A.mul T
  | ⟨.empty⟩ => DetectorPassage.mulFlip_unit _ _
  | ⟨.letter l⟩ => h.flipMul p l
  | ⟨.tensor U W⟩ => (flipMul_word p ⟨U⟩).tensor (flipMul_word p ⟨W⟩)

include h in
/-- The vacuum projection of the passing strand is covariant through every word. -/
theorem flipVac_word (p : Bool) :
    ∀ T : BalObj A, (P.detector p).EndoFlip ((K.strand p).proj (K.strand p).vac) T
  | ⟨.empty⟩ => DetectorPassage.endoFlip_unit _ _
  | ⟨.letter l⟩ => h.flipVac p l
  | ⟨.tensor U W⟩ => (flipVac_word p ⟨U⟩).tensor (flipVac_word p ⟨W⟩)

/-- **The crossings of the cut** (Lemmas 15.16 and 15.17), from its passages through
the letters and their laws. -/
def crossings : CutCrossings K where
  toCutDetectors := P.toCutDetectors
  twist := h.twist
  twistBack := h.twistBack
  natMul := h.natMul
  natUnit := h.natUnit
  natProj := h.natProj
  braid p p' T := h.braid_word p p' T
  flipUnit p T := h.flipUnit_word p T
  flipMul p T := h.flipMul_word p T
  flipVac p T := h.flipVac_word p T
  vacuumLeft := h.vacuumLeft
  vacuumRight := h.vacuumRight
  scalar := h.scalar

theorem crossings_toCutDetectors : h.crossings.toCutDetectors = P.toCutDetectors := rfl

theorem crossings_X (p : Bool) : h.crossings.X p = P.detector p := rfl

end CutLetterLaws

end Word

section Opened

open Matrix SymPlGH.CopyPartition

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  {L : Type} {Dl : L → OpenedLetterData laws std hV hp} {hk : 0 < (cornerRefFrobenius hV).k}

/-- **The closed arrows natural for both strands are scalars** at a passing component of opened letters, when each
strand is a letter `σ p` and the component is minimal among the projections passing the two strand letters
(Lemma 15.16, `bal_scalar_of_passes`). -/
theorem cutLetter_scalar {K : CutStrands (balPositiveRead (openedLetters Dl) hk)} (P : CutLetterPassages K)
    (σ : Bool → L) (hσ : ∀ p, (K.strand p).A.obj = letterObj (openedLetters Dl) (σ p))
    (hmin : ∀ z, PassingProj m η laws (fun j => (Dl (σ j)).c) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0)
    (z : 𝟙_ (BalObj (openedLetters Dl)) ⟶ 𝟙_ (BalObj (openedLetters Dl)))
    (hz : ∀ p, (P.detector p).Natural z) : ∃ a : ℂ, z = a • 𝟙 _ := by
  refine ⟨_, bal_scalar_of_passes Dl σ hk hmin z fun p => ?_⟩
  have e := FineCodeData.CodeExchange.natural_unit_passes (P.detector p) (hz p)
  have key : ∀ Z : BalObj (openedLetters Dl), Z = letterObj (openedLetters Dl) (σ p) →
      (λ_ Z).inv ≫ (z ▷ Z) ≫ (λ_ Z).hom = (ρ_ Z).inv ≫ (Z ◁ z) ≫ (ρ_ Z).hom →
      (λ_ (letterObj (openedLetters Dl) (σ p))).inv ≫ (z ▷ letterObj (openedLetters Dl) (σ p)) ≫
          (λ_ (letterObj (openedLetters Dl) (σ p))).hom =
        (ρ_ (letterObj (openedLetters Dl) (σ p))).inv ≫ (letterObj (openedLetters Dl) (σ p) ◁ z) ≫
          (ρ_ (letterObj (openedLetters Dl) (σ p))).hom := by
    rintro Z rfl hZ
    exact hZ
  exact key _ (hσ p) e

end Opened

end SymPlGH.Evaluation.Odd.Fine
