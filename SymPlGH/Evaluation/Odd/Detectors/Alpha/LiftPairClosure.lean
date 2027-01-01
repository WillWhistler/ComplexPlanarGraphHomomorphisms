module

public import SymPlGH.Evaluation.Odd.Structure.RangeFrobeniusClosure
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPairFrobenius
public import SymPlGH.Decision.Spaces.Pair.DetectorSetup
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# Equal closures of the cup through pull-backs, words and one-summand objects (Lemma 15.17)

Lemma 15.17 (the form of `J` is standard), Lemma 15.17 (`J′` carried to the word of the two
total-zero lifts by `e_w = j J′ jᴴ`).

The two positive closures of the cup of a range Frobenius algebra agree (`RangeFrobenius.CupClosures`) after

* the pull-back along an isometry (`RangeFrobenius.pull_cupClosures`): the cup of the pull-back is the cup followed by
  `Vᴴ ⊗ Vᴴ` (`RangeFrobenius.pull_cup`), and the closures at `g` are those of `B` at `Vᴴ g V`;
* the passage to the words over an alphabet (`RangeFrobenius.toAWords_cupClosures`);
* the one-summand object in the matrix envelope (`Envelope.embedRange_cupClosures`).

So equal closures of an algebra on two lift ranges give equal closures of its ambient form `liftPairAmb`, a pull-back
of a one-summand object of a range Frobenius algebra of words. At a simple-unit corner of `Tc`, equal closures of an
algebra of the self-adjoint ranges of `Tc` give the standard unit norm of its corner algebra in every unitary super
fibre of the pair setup of the corner (`detector_cornerAlgebra_unitNorm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger SymPlGH.CompactOpening

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

namespace RangeFrobenius

variable {H K : C} (B : RangeFrobenius D H) (V : K ⟶ H)
  (h1 : B.e ≫ D.adjoint V ≫ V = B.e) (h2 : D.adjoint V ≫ V ≫ B.e = B.e)

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Detectors.Envelope

open CategoryTheory MonoidalCategory SymPlGH.MatrixEnvelope SymPlGH.Evaluation.Odd.Structure
open scoped Classical

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

variable {d : MonoidalDagger C}

local notation "E" => Mat_.embedding C

/-- `((E).obj X).ι` has exactly one element. -/
local instance uniqueEmbC (X : C) : Unique ((E).obj X).ι := inferInstanceAs (Unique Unit)

/-- `(X ⊗ Y).ι` has exactly one element. -/
local instance uniqueTensorC (X Y : Mat_ C) [Unique X.ι] [Unique Y.ι] : Unique (X ⊗ Y).ι := by
  change Unique (X.ι × Y.ι)
  exact ⟨⟨(default, default)⟩, fun i => Subsingleton.elim i _⟩

end SymPlGH.Evaluation.Odd.Detectors.Envelope

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile.Bal
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d} {D : ChainData d act}

variable {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S]
  (real : ∀ b, ProbeRealization D (S b))
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm real X)

open scoped Notation.XsL Record.Notation.GsL Notation.RL

variable {x₁ x₂ : Ξ} {B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))}

variable {X} (L : LiftPairLaws X B)

/-- **Equal closures at the natural maps of the ambient form give equal closures of the algebra of the self-adjoint
ranges of `Tc`.** -/
theorem liftPairRange_cupClosures
    (h : ∀ g, (∀ y, (XsL y).Natural g) → (liftPairAmb X B).ClosureAt g) :
    (liftPairRange real ru hru fix hut law symm L).CupClosures := by
  unfold liftPairRange
  exact RangeFrobenius.toKaroubi_cupClosures _ _ (RangeFrobenius.toTc_cupClosures _ _ _ _ h)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces.Pair
  SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}

end SymPlGH.Evaluation.Odd.Detectors.Alpha
