module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleLetters
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassRangeRead
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Readings of passages through a letter natural for maps of the letter (Lemma 15.16)

Lemma 15.16 (the reading of the passage is natural for the fine projections of the letter),
Lemma 15.16 (the projection rule).

A passage `p : X ⊗ L ⟶ L ⊗ X` through a letter `L` that is natural for a map `g` of the letter
(`(X ◁ g) ≫ p = p ≫ (g ▷ X)`) has a reading that commutes with the reading of `g`, carried past the word by the
points (`cellLetterRead_letterMap_natural`). When `g` reads pin-diagonally as `1 ⊗ g₀`, this is the naturality of the
reading for the letter action of `g₀` (`letterAction_natural_of_read`), the premise `hnat` of
`crossingFormOn_of_fineCommutant`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Mats

variable {Tp W Y : Type} [Fintype Tp] [DecidableEq Tp] [Fintype W] [DecidableEq W] [Fintype Y] [DecidableEq Y]

/-- **A pin-diagonal letter map carried past a word by a unitary passage of the points is unchanged**:
`ltensorMat F (1 ⊗ g)` acts as `g` on the letter and as the identity on the pins and the word. -/
theorem ltensorMat_one_kron {F : Matrix (W × Tp) (Tp × W) ℂ} (hF : Fᴴ * F = 1) (g : Matrix Y Y ℂ) :
    ltensorMat F ((1 : Matrix Tp Tp ℂ) ⊗ₖ g) =
      Matrix.of fun (a b : Tp × (W × Y)) => if a.1 = b.1 ∧ a.2.1 = b.2.1 then g a.2.2 b.2.2 else 0 := by
  set G : Matrix (Tp × (W × Y)) (Tp × (W × Y)) ℂ :=
    Matrix.of fun a b => if a.1 = b.1 ∧ a.2.1 = b.2.1 then g a.2.2 b.2.2 else 0
  have hcomm : ((1 : Matrix W W ℂ) ⊗ₖ ((1 : Matrix Tp Tp ℂ) ⊗ₖ g)) * passInMat F Y = passInMat F Y * G := by
    ext ⟨w, t, y⟩ ⟨t', w', y'⟩
    simp only [Matrix.mul_apply, passInMat, G, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, ite_and]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]
  have hiso : (passInMat F Y)ᴴ * passInMat F Y = 1 := passInMat_conjTranspose_mul hF
  unfold ltensorMat
  rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, hiso, Matrix.one_mul]

/-- **A matrix commuting with the left multiplications of the points is pin diagonal.** -/
theorem pinDiag_of_frameLeft {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {R : Matrix (Tp × A) (Tp × B) ℂ}
    (h : ∀ s, R * (leftMulR (SymPlGH.Evaluation.Odd.Codes.copyReg Tp) (Pi.single s 1) ⊗ₖ (1 : Matrix B B ℂ)) =
      (leftMulR (SymPlGH.Evaluation.Odd.Codes.copyReg Tp) (Pi.single s 1) ⊗ₖ (1 : Matrix A A ℂ)) * R)
    {s t : Tp} (hst : s ≠ t) (a : A) (b : B) : R (s, a) (t, b) = 0 := by
  have e := congrFun (congrFun (h t) (s, a)) (t, b)
  simp only [SymPlGH.Evaluation.Odd.Codes.leftMulR_copyReg, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply, Pi.single_apply, Fintype.sum_prod_type] at e
  simpa [hst] using e

end Mats

section RealLetter

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C) {A X L : C} (ι : A ⟶ X)

end RealLetter

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.EDagY Notation.ExtCY_2 Notation.AlphY Notation.CRY_2 Notation.RngY
  Notation.JCY_2 Notation.BWY Notation.YB Notation.PBY Notation.TUPY Notation.EWY Notation.FRY Notation.WTY

/-! The readings at the cell used below, with the data of the cell. -/

open scoped Notation.CRcomp Notation.CRadj Notation.CRtens_CRid_etc Notation.CRwl Notation.CPmagic Notation.CLcoiso
  Notation.CWcoiso

end RNatCell

end SymPlGH.Evaluation.Odd.Record
