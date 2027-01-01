module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLiftAlgebra
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.FamilyNatural
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The inclusion of the two total-zero lifts into the two host letters is natural for the lift detectors
(Lemmas 15.16 and 15.17)

Lemma 15.16 (an actual map carrying the product state to the product state is natural),
Lemma 15.17.

The inclusion `j : X_t ⊗ X_f → C ⊗ C` of the word of the two total-zero lifts into the word of two host letters
`(P_R P_L)(P_R P_L)`, read over the alphabet of the lifts, carries the tensor of the lift states to the tensor of the
units of the probes: the unit `ι ⊗ ι` of the comparison code read through `j^*` is the tensor of the lift states
(`jUnit₀_incl`), and `j^* j` fixes it (`jUnit₀_e`, `jW_pdd`). So `j` is natural for every lift detector
(`RNatCell.jIncl_wordNat`), and a point or an endomorphism of the host letters natural for the lift detectors pulls
back to natural maps of the lift word (`DetectorFamily.WordNat.pull_point`, `DetectorFamily.WordNat.conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors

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
  (law : ∀ x, AnchorLaw (X x).wordPassage)

end SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.CompactOpening SymPlGH.IdempotentCompletion CategoryTheory.Idempotents

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)


open scoped Notation.ExtCY_2 Notation.LObjY Notation.AlphY Notation.EActY Notation.EDagY Notation.RngY Notation.QPY
  Notation.JRgY Notation.RawY Notation.InclY Notation.PLiftY Notation.UReal Notation.HutY_2 Notation.PFixY
  Notation.PLawY Notation.PSymmY Notation.PairW Notation.PLL

variable (c₀ : Fine.FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c₀ n)

open scoped Notation.FamY_3

/-- **The word of two host letters** `(P_R P_L)(P_R P_L)` over the alphabet of the total-zero lifts. -/
abbrev jWordLift : Detectors.Alpha.AWords (Detectors.Alpha.lobj (PLiftY)) :=
  (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))) ⊗
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
