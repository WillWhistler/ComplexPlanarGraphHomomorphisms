module

public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyRule
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedWordIso
public import SymPlGH.Evaluation.Odd.Fine.FrontPassage
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCopy.Notation

/-!
# The rule of the vacuum lift of the cell for a summand of the pairs carried into a word through an isometry
(Lemmas 15.16 and 15.17)

Lemma 15.16 (after forgetting to `K′`, `A` is an actual supported object in a word of `F_(K′)(V)`
and its dual; one old pair only for every factor that is a bundle), Section 15 (a subspace of a
word kept by the passages is a carrier), Lemma 15.17.

* `copyPairsSummand_rule_carrier`: **the rule for a summand `J_c` of the pairs of a map `X′` beside a general
  coordinate space `A′`, carried into the word `a` through an isometry `V : A′ → a`** whose range the passage of the
  frame keeps (`hPi`, `hPi′`): the old cable compressed by `1 ⊗ (V ⊗ 1)` is natural for `J_c`. This is
  `copyPairsSummand_rule_range` at `isoWordConj V X′`, with the premises on `X′` carried by `isoWordConj_comm`,
  `isoWordConj_idem`, `isoWordConj_passage_comm`, and the conclusion compressed by `cable_natural_compress_iso`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

section FrameHom

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y X : Type} [Fintype Y] [DecidableEq Y]
  [Fintype X] [DecidableEq X]

/-- **A natural map of carriers intertwines the frame passages**: `Π_P (1 ⊗ M) = (M ⊗ 1) Π_P′`. -/
theorem framePassage_hom_kron {P' : F.Carrier X} {P : F.Carrier Y} {M : Matrix Y X ℂ}
    (h : CodeFamily.Carrier.Hom P' P M) {N : ℕ} (sort : Fin N → σ) :
    F.framePassage P sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ)) * F.framePassage P' sort := by
  ext ⟨z, A⟩ ⟨C, y⟩
  have hb := congrFun₂ (Fine.framePassage_hom_block h sort A C) z y
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul,
    one_mul, zero_mul, mul_ite, mul_one, mul_zero]
  conv_lhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [Matrix.mul_apply, passageBlock] using hb

section ProjPassage

variable {T A A' Y : Type} [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  [Fintype Y] [DecidableEq Y]

/-- **A passage commuting with the range projection of an isometry is intertwined with its compression**:
`Π (1 ⊗ (V ⊗ 1)) = ((V ⊗ 1) ⊗ 1) Π′`, `Π′ = ((V ⊗ 1)ᴴ ⊗ 1) Π (1 ⊗ (V ⊗ 1))`, when `Π` commutes with `V Vᴴ ⊗ 1`. -/
theorem passage_mul_wordIso_of_proj (V : Matrix A A' ℂ) (h_vv : V * Vᴴ * V = V)
    (Pi : Matrix ((A × Y) × T) (T × (A × Y)) ℂ)
    (hcomm : Pi * ((1 : Matrix T T ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Pi) :
    Pi * ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
        (((V ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Pi *
          ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ)))) := by
  have hWW : (V ⊗ₖ (1 : Matrix Y Y ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = (V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  have hPW : ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) = V ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, h_vv, Matrix.mul_one]
  calc Pi * ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ)))
      = Pi * ((1 : Matrix T T ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
          ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ))) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, hPW]
    _ = _ := by
        rw [hcomm, ← hWW, ← Matrix.one_mul (1 : Matrix T T ℂ), mul_kronecker_mul]
        simp only [Matrix.mul_assoc, Matrix.mul_one]

/-- **The inverse passage commuting with the range projection of an isometry is intertwined with the compression**:
`Πᴴ ((V ⊗ 1) ⊗ 1) = (1 ⊗ (V ⊗ 1)) Π′ᴴ`. -/
theorem passage_adjoint_mul_wordIso_of_proj (V : Matrix A A' ℂ) (h_vv : V * Vᴴ * V = V)
    (Pi : Matrix ((A × Y) × T) (T × (A × Y)) ℂ)
    (hcomm : Pi * ((1 : Matrix T T ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) =
      (((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) * Pi) :
    Piᴴ * ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) =
      ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (((V ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ ⊗ₖ (1 : Matrix T T ℂ)) * Pi *
          ((1 : Matrix T T ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix Y Y ℂ))))ᴴ := by
  have hWW : (V ⊗ₖ (1 : Matrix Y Y ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = (V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  have hPW : ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (V ⊗ₖ (1 : Matrix Y Y ℂ)) = V ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [← mul_kronecker_mul, h_vv, Matrix.mul_one]
  have hca : ((1 : Matrix T T ℂ) ⊗ₖ ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) * Piᴴ =
      Piᴴ * (((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) := by
    have := congrArg conjTranspose hcomm
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
      Matrix.mul_assoc] using this
  simp only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  calc Piᴴ * ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ))
      = Piᴴ * (((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
          ((V ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) := by
        rw [Matrix.mul_assoc, ← mul_kronecker_mul, hPW, Matrix.mul_one]
    _ = _ := by
        rw [← hca, ← hWW, ← Matrix.one_mul (1 : Matrix T T ℂ), mul_kronecker_mul]
        simp only [Matrix.mul_assoc, Matrix.mul_one, conjTranspose_kronecker, conjTranspose_one]

end ProjPassage
end FrameHom

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.FExtY Notation.FSidesY Notation.FUnitY Notation.FVacY Notation.FRngY
  Notation.FAlphY Notation.FObjY Notation.FFixY Notation.FHutY Notation.FLawY Notation.FFamY Notation.FEWY Notation.FBWY
  Notation.FJCY Notation.FWAY Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.passcY_2 Notation.BBY
  Notation.jFY_FDagY_etc Notation.K_Pab Notation.Wab


set_option hygiene false in
local notation "PiV" => ((V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ))ᴴ ⊗ₖ
  (1 : Matrix (S.outer.Tup (K′)) (S.outer.Tup (K′)) ℂ)) * S.outer.framePassage (Pab) (K′) *
  ((1 : Matrix (S.outer.Tup (K′)) (S.outer.Tup (K′)) ℂ) ⊗ₖ
    (V ⊗ₖ (1 : Matrix (Fine.wordTy (YB) b) (Fine.wordTy (YB) b) ℂ)))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
