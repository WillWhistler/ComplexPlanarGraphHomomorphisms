module

public import SymPlGH.Evaluation.Odd.Fine.WordBridge

/-!
# The crossings of a cut carried to a further opening (Lemmas 15.16 and 15.17)

See Lemmas 15.16 and 15.17.

In the balanced word category the passages of a detector through the words are the cables of its passages through
the letters (the tensor and unit laws), so the crossings of a cut are determined by their letters:

* `CutCrossings.letterPassages`, `CutCrossings.letterPassages_pass`: the passages of the strands through the letters,
  whose cables are the passages of the crossings through every word;
* `CutCrossings.letterLaws`: the crossings satisfy the laws on the letters;
* `WordBridge.carriedCrossings`: **the crossings of a cut carried along a realization of words**, the scalar closed
  arrows of the second category being an input;
* `WordBridge.openedCrossings`: at a passing component of opened letters on which the two strands are letters, the
  scalar closed arrows come from the minimality of the component (`cutLetter_scalar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Chains

attribute [local instance] StrandComponent.positionGroup

section Letters

variable {𝕂 : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] {F : RefFrobenius 𝕂} {L : Type}
  {A : L → BimCat F} {R : PositiveRead (BalObj.monoidalDagger A)} {K : CutStrands R} (Cr : CutCrossings K)

namespace CutCrossings

/-- **The passages of the strands of a cut through the letters.** -/
def letterPassages : CutLetterPassages K where
  lp p l := Cr.pass p (letterObj A l)
  unitary p _ := Cr.unitary p _
  unitary' p _ := Cr.unitary' p _

/-- **The passages of the crossings through every word are the cables of their passages through the letters.** -/
theorem letterPassages_pass (p : Bool) : ∀ T : BalObj A, (Cr.letterPassages.detector p).pass T = Cr.pass p T
  | ⟨.empty⟩ => (Cr.unit p).symm
  | ⟨.letter _⟩ => rfl
  | ⟨.tensor U W⟩ => by
    change cablePass' ((Cr.letterPassages.detector p).pass ⟨U⟩) ((Cr.letterPassages.detector p).pass ⟨W⟩) = _
    rw [letterPassages_pass p ⟨U⟩, letterPassages_pass p ⟨W⟩]
    exact (Cr.tensor p ⟨U⟩ ⟨W⟩).symm

theorem letterPassages_natural {p : Bool} {T T' : BalObj A} {f : T ⟶ T'} (h : (Cr.X p).Natural f) :
    (Cr.letterPassages.detector p).Natural f := by
  unfold DetectorPassage.Natural at h ⊢
  rw [Cr.letterPassages_pass, Cr.letterPassages_pass]
  exact h

theorem natural_of_letterPassages {p : Bool} {T T' : BalObj A} {f : T ⟶ T'}
    (h : (Cr.letterPassages.detector p).Natural f) : (Cr.X p).Natural f := by
  unfold DetectorPassage.Natural at h ⊢
  rw [Cr.letterPassages_pass, Cr.letterPassages_pass] at h
  exact h

/-- **The crossings of a cut satisfy their laws on the letters.** -/
theorem letterLaws : CutLetterLaws Cr.letterPassages where
  twist := (Cr.letterPassages_pass false _).trans Cr.twist
  twistBack := (Cr.letterPassages_pass true _).trans Cr.twistBack
  natMul p p' := Cr.letterPassages_natural (Cr.natMul p p')
  natUnit p p' := Cr.letterPassages_natural (Cr.natUnit p p')
  natProj p p' g := Cr.letterPassages_natural (Cr.natProj p p' g)
  braid p p' l := Cr.letterPassages_natural (Cr.braid p p' (letterObj A l))
  flipUnit p l := by
    have h := Cr.flipUnit p (letterObj A l)
    exact h
  flipMul p l := by
    have h := Cr.flipMul p (letterObj A l)
    exact h
  flipVac p l := by
    have h := Cr.flipVac p (letterObj A l)
    exact h
  vacuumLeft p := by
    rw [Cr.letterPassages_pass]
    exact Cr.vacuumLeft p
  vacuumRight p := by
    rw [Cr.letterPassages_pass]
    exact Cr.vacuumRight p
  scalar z hz := Cr.scalar z fun p => Cr.natural_of_letterPassages (hz p)

end CutCrossings

end Letters

namespace WordBridge

variable {𝕂 𝕂' : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] [Ring 𝕂'] [Algebra ℂ 𝕂'] [StarRing 𝕂']
  {F : RefFrobenius 𝕂} {F' : RefFrobenius 𝕂'} {L : Type} {A : L → BimCat F} {A' : L → BimCat F'}
  {R : PositiveRead (BalObj.monoidalDagger A)} {R' : PositiveRead (BalObj.monoidalDagger A')}
  (B : WordBridge A A' R R') {K : CutStrands R} (Cr : CutCrossings K)
  (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit) (hpR : ∀ a, B.Nat (K.KR.proj a))
  (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit) (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ)
  (hlp : ∀ p l, B.Nat (Cr.pass p (letterObj A l)))

/-- **The crossings of a carried cut** (Lemma 15.17): the realized passages through the letters, cabled;
the scalar closed arrows of the second category are an input. -/
def carriedCrossings
    (hscalar : ∀ z : 𝟙_ (BalObj A') ⟶ 𝟙_ (BalObj A'),
      (∀ p, ((B.letterPassages K hmR huR hpR hmL huL hpL hτ Cr.letterPassages hlp).detector p).Natural z) →
        ∃ a : ℂ, z = a • 𝟙 _) :
    CutCrossings (B.cutStrands K hmR huR hpR hmL huL hpL hτ) :=
  (B.letterLaws K hmR huR hpR hmL huL hpL hτ Cr.letterPassages hlp Cr.letterLaws hscalar).crossings

theorem carriedCrossings_X
    (hscalar : ∀ z : 𝟙_ (BalObj A') ⟶ 𝟙_ (BalObj A'),
      (∀ p, ((B.letterPassages K hmR huR hpR hmL huL hpL hτ Cr.letterPassages hlp).detector p).Natural z) →
        ∃ a : ℂ, z = a • 𝟙 _) (p : Bool) :
    (B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp hscalar).X p =
      (B.letterPassages K hmR huR hpR hmL huL hpL hτ Cr.letterPassages hlp).detector p := rfl

end WordBridge

section Opened

open Matrix SymPlGH.CopyPartition

variable {𝕂 : Type} [Ring 𝕂] [Algebra ℂ 𝕂] [StarRing 𝕂] {F : RefFrobenius 𝕂} {L : Type} {A : L → BimCat F}
  {R : PositiveRead (BalObj.monoidalDagger A)}
  {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  {Dl : L → OpenedLetterData laws std hV hp} {hk : 0 < (cornerRefFrobenius hV).k}

namespace WordBridge

variable (B : WordBridge A (openedLetters Dl) R (balPositiveRead (openedLetters Dl) hk)) {K : CutStrands R}
  (Cr : CutCrossings K)
  (hmR : B.Nat K.KR.A.mul) (huR : B.Nat K.KR.A.unit) (hpR : ∀ a, B.Nat (K.KR.proj a))
  (hmL : B.Nat K.KL.A.mul) (huL : B.Nat K.KL.A.unit) (hpL : ∀ a, B.Nat (K.KL.proj a)) (hτ : B.Nat K.τ)
  (hlp : ∀ p l, B.Nat (Cr.pass p (letterObj A l)))

/-- **The crossings of a cut carried to a passing component of opened letters** (Lemmas 15.16 and 15.17): when the two
carried strands are the letters `σ p` and the component is minimal among the projections passing these letters, the
closed arrows natural for both strands are scalars. -/
def openedCrossings (σ : Bool → L)
    (hσ : ∀ p, ((B.cutStrands K hmR huR hpR hmL huL hpL hτ).strand p).A.obj = letterObj (openedLetters Dl) (σ p))
    (hmin : ∀ z, PassingProj m η laws (fun j => (Dl (σ j)).c) z → z * (V * Vᴴ) = V * Vᴴ ∨ z * (V * Vᴴ) = 0) :
    CutCrossings (B.cutStrands K hmR huR hpR hmL huL hpL hτ) :=
  B.carriedCrossings Cr hmR huR hpR hmL huL hpL hτ hlp
    (cutLetter_scalar (B.letterPassages K hmR huR hpR hmL huL hpL hτ Cr.letterPassages hlp) σ hσ hmin)

end WordBridge

end Opened

end SymPlGH.Evaluation.Odd.Fine
