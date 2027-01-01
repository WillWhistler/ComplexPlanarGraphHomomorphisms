module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJCornerData
public import SymPlGH.Evaluation.Odd.Structure.CornerGradedNorm
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftOmega
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The standard norm of the corners of the comparison code from the grade data of its range (Lemma 15.17)

Lemma 15.17 (the Frobenius pairing is zero between grades not adding to zero; the squared
norm of the whole unit is the dimension and the form is standard (Section 15); the diagonal ideals give a block of
dimension one).

* `CornerUnitNorm A`: the unit of `A` has squared norm the fibre dimension in every unitary super fibre;
  `CornerIdeal A`: `A` has a nonzero central idempotent point whose ideal is braided commutative;
* `RangeFrobenius.GradeData`: **the grade data of an algebra on a central word**: central grade maps of the range
  summing to its projection, an involution of the labels, central points of the range, with the counit killing the
  products of grades not adding to zero, the products of opposite grades on the line of the point of the grade, and
  the point a two-sided unit on the grade; `GradeData.cornerUnitNorm`: the algebra of every corner has the standard
  norm (`cornerAlgebra_unitNorm_of_gradeMaps`);
* `Detectors.Alpha.liftPairRange_cornerNormIdealAt`: on two lift ranges, the standard norm in every fibre and a
  diagonal ideal give the norm and the ideal in the fibre of the corner (`exists_liftOmega`);
* `RNatCell.JGradeData`, `RNatCell.JCornerIdeal`, `RNatCell.jCornerNormIdeal_of`: the same for the comparison code
  at the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Structure

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.ComplexDagger SymPlGH.CompactOpening SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
  SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Frames

attribute [local instance] karoubiLinear SymPlGH.IdempotentCompletion.monoidal
  CompactOpening.karoubi_monoidal_preadditive CompactOpening.karoubi_monoidal_linear Corner.monoidal
  SymPlGH.IdempotentCompletion.symmetric

section Props

variable {S : Type*} [Category S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

/-- **The standard norm in every unitary super fibre.** -/
def CornerUnitNorm (A : FrobeniusAlgebra e) : Prop :=
  ∀ ω : UnitarySuperFibre S e, A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S)

/-- **A diagonal ideal**: a nonzero central idempotent point whose ideal is braided commutative. -/
def CornerIdeal (A : FrobeniusAlgebra e) : Prop :=
  ∃ x : 𝟙_ S ⟶ A.obj, ((λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = (ρ_ A.obj).inv ≫ (A.obj ◁ x) ≫ A.mul) ∧
    (x ≫ (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = x) ∧ x ≠ 0 ∧
    ((algPointMul A x ⊗ₘ algPointMul A x) ≫ (β_ A.obj A.obj).hom ≫ A.mul =
      (algPointMul A x ⊗ₘ algPointMul A x) ≫ A.mul)

/-- The standard norm in every fibre, a fibre and a diagonal ideal give the norm and the ideal in a fibre. -/
theorem cornerNormIdealAt_of {A : FrobeniusAlgebra e} (hn : CornerUnitNorm A) (hω : Nonempty (UnitarySuperFibre S e))
    (hx : CornerIdeal A) : Record.CornerNormIdealAt A := by
  obtain ⟨ω⟩ := hω
  exact ⟨ω, hn ω, hx⟩

end Props

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {Λ : Type} {D : Λ → TargetRanges d} (Z : CentralLetters D (DaggerKaroubi.monoidalDagger d))

namespace RangeFrobenius

variable {W : Word Λ} (B : RangeFrobenius (DaggerKaroubi.monoidalDagger d) (real D W))

/-- **The grade data of an algebra on a central word** (Lemma 15.17): central grade maps of the range summing to
its projection, an involution of the labels, central points of the range, nonzero scalars, with the counit killing
the products of grades not adding to zero, the products of opposite grades on the line of the point of the grade, and
the point a two-sided unit on the grade. -/
structure GradeData where
  Γ : Type
  [fin : Fintype Γ]
  p : Γ → (real D W ⟶ real D W)
  hpc : ∀ a, IsCentral Z (p a)
  hp : ∀ a, B.e ≫ p a ≫ B.e = p a
  σ : Γ → Γ
  w : Γ → (real D .empty ⟶ real D W)
  hwc : ∀ a, IsCentral Z (U := .empty) (W := W) (w a)
  hw : ∀ a, w a ≫ B.e = w a
  c : Γ → ℂ
  hc : ∀ a, c a ≠ 0
  hsum : ∑ a, p a = B.e
  hσ : ∀ a, σ (σ a) = a
  hzero : ∀ a b, b ≠ σ a → (p a ⊗ₘ p b) ≫ B.mul ≫ (DaggerKaroubi.monoidalDagger d).adjoint B.unit = 0
  hlineL : ∀ a, (p a ⊗ₘ p (σ a)) ≫ B.mul ≫ (DaggerKaroubi.monoidalDagger d).adjoint (w a) ≫ w a =
    c a • ((p a ⊗ₘ p (σ a)) ≫ B.mul)
  hlineR : ∀ a, (p (σ a) ⊗ₘ p a) ≫ B.mul ≫ (DaggerKaroubi.monoidalDagger d).adjoint (w a) ≫ w a =
    c a • ((p (σ a) ⊗ₘ p a) ≫ B.mul)
  hunitL : ∀ a, p a ≫ (λ_ (real D W)).inv ≫ (w a ▷ real D W) ≫ B.mul = p a
  hunitR : ∀ a, p a ≫ (ρ_ (real D W)).inv ≫ (real D W ◁ w a) ≫ B.mul = p a

attribute [instance] GradeData.fin

variable {Z B}

end RangeFrobenius

end SymPlGH.Evaluation.Odd.Structure

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory Idempotents SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair SymPlGH.MatrixEnvelope SymPlGH.CompactOpening
  SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces.Sharp
  SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Fine
open scoped Classical

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal IdempotentCompletion.symmetric
  Envelope.uniqueEntE Envelope.uniqueEntU Envelope.uniqueEntT

universe u v

section LiftPair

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

open scoped Notation.E Notation.XsL Record.Notation.GsL Notation.RL

variable {x₁ x₂ : Ξ} [Fintype Ξ]

/-- **On two lift ranges, the standard norm in every fibre and a diagonal ideal of the algebra of a simple-unit
corner give the norm and the ideal in a fibre of the corner** (Lemmas 15.16 and 15.17). -/
theorem liftPairRange_cornerNormIdealAt {B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))}
    (L : LiftPairLaws X B)
    (rows : ∀ T : AAmbient (lobj X), (aAmbientDagger d (lobj X)).toComplexDagger.RowState T)
    (fin : ∀ T T' : AAmbient (lobj X), FiniteDimensional ℂ (T ⟶ T'))
    (Q : CentralDuals (RL).tcRangeCentralLetters)
    {o : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ 𝟙_ (NaturalComponent (XsL) (GsL))}
    [Fact (UnitProj (tcDagger (XsL) (GsL)) o)] (ho : SimpleUnit (tcDagger (XsL) (GsL)) o) {c : Pk → ℂ}
    (hc : ∀ b, (S b).probe.unit ≫ d.adjoint (S b).probe.unit = c b • 𝟙 (𝟙_ C)) (hc0 : ∀ b, c b ≠ 0)
    (he : IsCentral (RL).tcRangeCentralLetters (liftPairRange real ru hru fix hut law symm L).e)
    (hm : IsCentral (RL).tcRangeCentralLetters
      (U := .tensor (.tensor (.letter x₁) (.letter x₂)) (.tensor (.letter x₁) (.letter x₂)))
      (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).mul)
    (hu : IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x₁) (.letter x₂))
      (liftPairRange real ru hru fix hut law symm L).unit)
    (hn : CornerUnitNorm ((liftPairRange real ru hru fix hut law symm L).cornerAlgebra o
      (RL).tcRangeCentralLetters he hm hu))
    (hx : CornerIdeal ((liftPairRange real ru hru fix hut law symm L).cornerAlgebra o
      (RL).tcRangeCentralLetters he hm hu)) :
    Record.CornerNormIdealAt ((liftPairRange real ru hru fix hut law symm L).cornerAlgebra o
      (RL).tcRangeCentralLetters he hm hu) :=
  cornerNormIdealAt_of hn (exists_liftOmega real ru X hru fix hut law symm rows fin Q ho hc hc0) hx

end LiftPair

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal SymPlGH.IdempotentCompletion.symmetric

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal Notation.PLiftY Notation.HutY_2 Notation.PFixY Notation.PLawY
  Notation.PSymmY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
