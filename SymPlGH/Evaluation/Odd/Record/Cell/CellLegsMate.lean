module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegTranspose
public import SymPlGH.Evaluation.Odd.Record.CarriedPairMate
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedReadersOfAction
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinActSupport
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActionOne
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLegsActDef
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mate of the action of the comparison codes by the legs of a chart (Lemma 15.17)

Lemma 15.17 (at the matching cut the two `C` legs act by the right action on `S^v` and by the left action
on `S`; a dual reader is the mate of a reader through the cup of the pair).

On the pair the mate exchanges the two legs of a product action and transposes them, `Φ(A ⊗ B) = Bᵀ ⊗ Aᵀ`
(`pairMate_kron_pair`). At the cell the action of a coordinate `(t, a, b)` of the opened word of `H H` is
`δ_(t t₀) R̂_a ⊗ L_b` (`cellPinAct_of_legSupport`), and the chart with its first letter turned is the transpose of the
left leg, `X_a = L_aᵀ` (`cellLegRChart_eq_transpose`). So when the chart lies in the position blocks (`R̂_a = X_a`) the
mate of the action of `(t, a, b)` is the action of `(t, b, a)` (`cellPinAct_legs_mate`). The action of the second fused
letter, read along the source, is mated likewise when the mate of the unitary of its pair is its adjoint
(`pairMate_openedActOne`). The mate of the comparison slices needs only the mate law of the actions of the points
in the middle (`openedPointAction_adj_mate_of_middle`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair
open SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Mate

variable {X : Type} [Fintype X] [DecidableEq X]

/-- **The mate of a product action on the pair**: `Φ(A ⊗ B) = Bᵀ ⊗ Aᵀ`, the legs exchanged and transposed. -/
theorem pairMate_kron_pair (A : Matrix X X ℂ) (B : Matrix (X × Unit) (X × Unit) ℂ) :
    pairMate (A ⊗ₖ B) = (Matrix.of fun x y => B (y, ()) (x, ())) ⊗ₖ (Aᵀ ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  ext ⟨a₁, a₂, u⟩ ⟨b₁, b₂, v⟩
  have hu : u = () := rfl
  have hv : v = () := rfl
  subst hu hv
  simp only [pairMate, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    mul_one]
  ring

/-- The mate on a pair word commutes with the adjoint. -/
theorem pairMate_conjTranspose (M : Matrix (X × (X × Unit)) (X × (X × Unit)) ℂ) :
    pairMate Mᴴ = (pairMate M)ᴴ := by
  ext a b
  rfl

end Mate

section Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

/-- `(N - (-1).val) mod N` is the value of `1` in `ZMod N`. -/
theorem zmod_sub_neg_one_val (N : ℕ) [NeZero N] : (N - (-1 : ZMod N).val) % N = (1 : ZMod N).val := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [ZMod.val_neg_one, ZMod.val_one_eq_one_mod]
  congr 1
  omega

/-- **The mate of the unitary of the pair of the second fused letter is its adjoint** (Lemmas 15.16 and 15.17): the
grades of the two letters are dual, so their unitaries are conjugate. -/
theorem pairOneSrc_mate (C : FramedCyclicPresentation D period) :
    pairMate (pairOneSrc (period := period) D) = (pairOneSrc (period := period) D)ᴴ := by
  have h1 : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.one))
      (Charged.isKeptD_one period true)).1 = ((-1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_one]
  have h2 : (Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true)).1 = ((1 : ZMod period)).val := by
    rw [Charged.keptGradeOf_val, Charged.chargeOf_dletter]
    unfold Charged.letter
    rw [Equiv.apply_symm_apply]
    simp only [↓reduceIte, Charged.grade, Degree.charge_negOne, neg_neg]
  have hd : Charged.keptGradeOf period (Charged.chargeOf period (Charged.dletter period true Degree.negOne))
      (Charged.isKeptD_negOne period true) = Charged.KeptGrade.dual period (Charged.keptGradeOf period
        (Charged.chargeOf period (Charged.dletter period true Degree.one)) (Charged.isKeptD_one period true)) :=
    Subtype.ext (by rw [Charged.KeptGrade.dual_val, h1, h2, zmod_sub_neg_one_val])
  unfold pairOneSrc
  rw [hd, srcMat_dual C, pairMate_kron_pair]
  ext ⟨a₁, a₂, u⟩ ⟨b₁, b₂, v⟩
  simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Matrix.one_apply_eq, mul_one, star_mul', star_star]

end Generic

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.CBaseY Notation.AlphY Notation.PosEY Notation.ExtCY_2
  Notation.CRY Notation.CRc Notation.EDagY

end RNatCell

end SymPlGH.Evaluation.Odd.Record
