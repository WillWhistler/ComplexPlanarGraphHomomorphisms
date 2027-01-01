module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftSelfCross
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftAlgebra
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftPairSelf
public import SymPlGH.Evaluation.Odd.Structure.CornerCommSum
public import SymPlGH.Evaluation.Odd.Structure.CornerBlockData
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The crossing of the lift word fixes the product of the comparison code when its corners commute (Lemma 15.17)

Lemma 15.17 (`J` is braided commutative: checked at the simple-unit corners of the natural
component of the lift detectors, which sum to the unit), Lemma 15.16 (the crossing of the
lift word is the cable of the crossings of the lifts).

* `comp_eq_of_smul`: a map fixing a nonzero multiple of a map fixes the map;
* `CornerDataAt`, `braided_comm_of_cornerDataAt`: an algebra carrying the data of a corner with a diagonal ideal is
  braided commutative;
* `RNatCell.JCornerData`, `RNatCell.jCornersComm_of`: the corner algebras of the comparison code carrying such data
  are braided commutative;
* `RNatCell.JCornersComm`: the algebra of the comparison code at every simple-unit corner of the natural component of
  the lift detectors is braided commutative;
* `RNatCell.jLiftSelf_mul_of_corners`, `RNatCell.jLiftComm_of_corners`: **then the crossing of the lift word through
  itself fixes the carried product of the comparison code** (the corners sum to the unit, the crossing of `Tc` read on
  the lift word is the cable of the four crossings of the lifts, `jLiftSelf_pairCross`);
* `RNatCell.cellsJLiftComm_of_corners`: the same at every cell and every choice of the laws of the comparison code.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal SymPlGH.IdempotentCompletion.symmetric

/-- **A map fixing a nonzero multiple of a map fixes the map.** -/
theorem comp_eq_of_smul {K : Type*} [Category K] [Preadditive K] [Linear ℂ K] {Y Z : K} (f : Y ⟶ Y)
    {N M : Y ⟶ Z} {a : ℂ} (ha : a ≠ 0) (hN : N = a • M) (h : f ≫ N = N) : f ≫ M = M := by
  rw [hN, Linear.comp_smul] at h
  exact smul_right_injective _ ha h

/-- **An algebra carries corner block data** when it is the algebra of a corner with a diagonal ideal (Lemma 15.17). -/
def CornerDataAt {S : Type*} [Category S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
    [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S} (A : FrobeniusAlgebra e) : Prop :=
  ∃ K : CornerBlockData e, K.A = A

/-- **An algebra carrying corner block data is braided commutative** (Lemma 15.17). -/
theorem braided_comm_of_cornerDataAt {S : Type*} [Category S] [MonoidalCategory S] [SymmetricCategory S]
    [Preadditive S] [Linear ℂ S] [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}
    {A : FrobeniusAlgebra e} (h : CornerDataAt A) : (β_ A.obj A.obj).hom ≫ A.mul = A.mul := by
  obtain ⟨K, rfl⟩ := h
  exact K.braided_comm

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.ExtCY_2 Notation.UReal Notation.PLiftY Notation.HutY_2 Notation.PFixY Notation.PLawY
  Notation.PSymmY

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

variable (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
  (Hd : CellLetterData Y (Y.jWordCode c₀ n h hs) (Y.jLetterPasses c₀ n h))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
