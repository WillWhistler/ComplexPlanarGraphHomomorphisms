module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftCommCorners
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPairRays
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The corner block data of the comparison code from the norm and a diagonal ideal (Lemma 15.17)

Lemma 15.17 (the squared norm of the special unit at (i, j) is n, so the squared norm of
the whole unit is the dimension and the form is standard; in J the two diagrams of the graded centre projection have
actual powers, and the diagonal ideals give a block of dimension one).

* `CornerNormIdealAt`: an algebra of a symmetric monoidal dagger category has, in some unitary super fibre, the
  standard norm and the unit of a diagonal ideal (a nonzero central idempotent point whose ideal is braided
  commutative); `cornerDataAt_of`: with finitely many power rays of its diagram `G` in that fibre it carries corner
  block data;
* `liftPairRange_cornerDataAt`: **for the compression of an algebra on two lift ranges to a simple-unit corner of
  `Tc`, the standard norm and a diagonal ideal give corner block data**, the power rays coming from the actual
  reading on the words (`liftPairRange_cornerAlgebra_hG`);
* `RNatCell.JCornerNormIdeal`, `RNatCell.jCornerData_of`: the same for the comparison code at the cell.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric
  SymPlGH.Evaluation.Frames

section NormIdeal

variable {S : Type*} [Category S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

/-- **The standard norm and a diagonal ideal in a unitary super fibre** (Lemma 15.17): a unitary super fibre in which
the unit has squared norm the dimension, and a nonzero central idempotent point whose ideal is braided
commutative. -/
def CornerNormIdealAt (A : FrobeniusAlgebra e) : Prop :=
  ∃ ω : UnitarySuperFibre S e, A.unit ≫ e.adjoint A.unit = (ω.n A.obj : ℂ) • 𝟙 (𝟙_ S) ∧
    ∃ x : 𝟙_ S ⟶ A.obj, ((λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = (ρ_ A.obj).inv ≫ (A.obj ◁ x) ≫ A.mul) ∧
      (x ≫ (λ_ A.obj).inv ≫ (x ▷ A.obj) ≫ A.mul = x) ∧ x ≠ 0 ∧
      ((algPointMul A x ⊗ₘ algPointMul A x) ≫ (β_ A.obj A.obj).hom ≫ A.mul =
        (algPointMul A x ⊗ₘ algPointMul A x) ≫ A.mul)

/-- **The standard norm and a diagonal ideal, with finitely many power rays of the diagram `G` in every unitary super
fibre, give corner block data.** -/
theorem cornerDataAt_of {A : FrobeniusAlgebra e} (hG : ∀ ω : UnitarySuperFibre S e,
    FinitePowerRays (ω.map (centreDiagram A))) (h : CornerNormIdealAt A) : CornerDataAt A := by
  obtain ⟨ω, hn, x, hxc, hxx, hx0, hid⟩ := h
  exact ⟨⟨ω, A, hn, hG ω, x, hxc, hxx, hx0, hid⟩, rfl⟩

end NormIdeal

end SymPlGH.Evaluation.Odd.Record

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

variable {x₁ x₂ : Ξ}

/-- **The compression of an algebra on two lift ranges to a simple-unit corner of `Tc` carries corner block data**
when its unit has the standard norm and it has a diagonal ideal in a unitary super fibre (Lemma 15.17): the diagram
`G` has finitely many power rays in every unitary super fibre of the corner (`liftPairRange_cornerAlgebra_hG`). -/
theorem liftPairRange_cornerDataAt {B : RangeFrobenius d (aread (lobj X) (liftPairWord X x₁ x₂))}
    (L : LiftPairLaws X B) (ha : L.a ≠ 0) (hb : L.b ≠ 0) (finite : ActualFiniteRays act)
    (rows : ∀ T : AAmbient (lobj X), (aAmbientDagger d (lobj X)).toComplexDagger.RowState T)
    (fin : ∀ T T' : AAmbient (lobj X), FiniteDimensional ℂ (T ⟶ T'))
    (Q : CentralDuals (RL).tcRangeCentralLetters)
    {o : 𝟙_ (NaturalComponent (XsL) (GsL)) ⟶ 𝟙_ (NaturalComponent (XsL) (GsL))}
    [Fact (UnitProj (tcDagger (XsL) (GsL)) o)] (ho : SimpleUnit (tcDagger (XsL) (GsL)) o)
    (he : IsCentral (RL).tcRangeCentralLetters (liftPairRange real ru hru fix hut law symm L).e)
    (hm : IsCentral (RL).tcRangeCentralLetters
      (U := .tensor (.tensor (.letter x₁) (.letter x₂)) (.tensor (.letter x₁) (.letter x₂)))
      (W := .tensor (.letter x₁) (.letter x₂)) (liftPairRange real ru hru fix hut law symm L).mul)
    (hu : IsCentral (RL).tcRangeCentralLetters (U := .empty) (W := .tensor (.letter x₁) (.letter x₂))
      (liftPairRange real ru hru fix hut law symm L).unit)
    (hP : Record.CornerNormIdealAt ((liftPairRange real ru hru fix hut law symm L).cornerAlgebra o
      (RL).tcRangeCentralLetters he hm hu)) :
    Record.CornerDataAt ((liftPairRange real ru hru fix hut law symm L).cornerAlgebra o
      (RL).tcRangeCentralLetters he hm hu) :=
  Record.cornerDataAt_of (fun ω => liftPairRange_cornerAlgebra_hG real ru X hru fix hut law symm L ha hb finite
    rows fin Q ho ω he hm hu) hP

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
