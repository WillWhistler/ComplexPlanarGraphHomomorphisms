module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStar
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The presented passage relative to the frame with the pairs (Lemmas 15.17 and 13.19)

Lemmas 15.17 and 13.19 (the passage through a word is the successive passage through
its letters).

* `rel_cancel`: the passage `succ(Π, O)` after the adjoint of `succ(Π, Sp)` beside the word is the old frame unchanged
  beside the passage relative to the pairs `(Spᴴ ⊗ 1) O` (`relRows`, `relCols`), when `Π` is an isometry;
* `listRelPass`, `listPresentedPass_rel`: **the presented passage of the lift through the codes `ts`, relative to the
  passage of the lift through the frame with the pairs, is the old frame unchanged beside the passage relative to the
  pairs of `ts`** (the star form of the cut then carries no passage of the old frame).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)


section RelAlgebra

variable {X T Z W S : Type} [Fintype X] [DecidableEq X] [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
  [Fintype W] [DecidableEq W]

/-- The rows of the passage relative to the frame with the pairs: the old frame in front. -/
def relRows : ((T × Z) × X) × W ≃ T × ((Z × X) × W) where
  toFun r := (r.1.1.1, ((r.1.1.2, r.1.2), r.2))
  invFun d := (((d.1, d.2.1.1), d.2.1.2), d.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The columns of the passage relative to the frame with the pairs: the old frame in front. -/
def relCols : ((T × Z) × W) × X ≃ T × ((Z × W) × X) where
  toFun c := (c.1.1.1, ((c.1.1.2, c.1.2), c.2))
  invFun d := (((d.1, d.2.1.1), d.2.1.2), d.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The passage relative to the frame with the pairs**: the presented passage after the adjoint of the passage of
the frame with the pairs beside the word is the old frame unchanged beside the passage relative to the pairs,
`(Spᴴ ⊗ 1) O`. -/
theorem rel_cancel (Pi : Matrix (X × T) (T × X) ℂ) (hPi : Piᴴ * Pi = 1) (Sp : Matrix (X × Z) (Z × X) ℂ)
    (Opn : Matrix (X × (Z × W)) ((Z × W) × X) ℂ) :
    (((successiveCablePassage Pi Sp) ⊗ₖ (1 : Matrix W W ℂ)).submatrix (Equiv.prodAssoc X (T × Z) W).symm id)ᴴ *
        (successiveCablePassage Pi Opn).submatrix ((Equiv.refl X).prodCongr (Equiv.prodAssoc T Z W))
          ((Equiv.prodAssoc T Z W).prodCongr (Equiv.refl X)) =
      ((1 : Matrix T T ℂ) ⊗ₖ ((Spᴴ ⊗ₖ (1 : Matrix W W ℂ)) * Opn.submatrix (Equiv.prodAssoc X Z W) id)).submatrix
        relRows relCols := by
  have hP : ∀ a v b u, ∑ y₁ : X, ∑ a₁ : T, star (Pi (y₁, a₁) (a, v)) * Pi (y₁, a₁) (b, u) =
      if a = b ∧ v = u then 1 else 0 := by
    intro a v b u
    have h := congrFun (congrFun hPi (a, v)) (b, u)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Prod.mk.injEq] at h
    exact h
  ext ⟨⟨⟨a, f⟩, y⟩, w⟩ ⟨⟨⟨b, g⟩, w'⟩, y'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    successiveCablePassage, passageBlock, Fintype.sum_prod_type, Matrix.one_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, relRows, relCols,
    Equiv.coe_fn_mk]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, apply_ite star, star_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum]
  have e1 : ∀ x : X, ∀ x₁ : T, ∀ x₂ : Z,
      (∑ x₃ : W, ∑ x₄ : X, if x₃ = w then ∑ i : X, star (Pi (x, x₁) (a, i)) * star (Sp (i, x₂) (f, y)) *
        (Pi (x, x₁) (b, x₄) * Opn (x₄, x₂, x₃) ((g, w'), y')) else 0) =
      ∑ x₄ : X, ∑ i : X, (star (Pi (x, x₁) (a, i)) * Pi (x, x₁) (b, x₄)) *
        (star (Sp (i, x₂) (f, y)) * Opn (x₄, x₂, w) ((g, w'), y')) := by
    intro x x₁ x₂
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun x₄ _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ =>
    e1 x x₁ x₂).trans ?_
  have e2 : (∑ x : X, ∑ x₁ : T, ∑ x₂ : Z, ∑ x₄ : X, ∑ i : X, (star (Pi (x, x₁) (a, i)) * Pi (x, x₁) (b, x₄)) *
        (star (Sp (i, x₂) (f, y)) * Opn (x₄, x₂, w) ((g, w'), y'))) =
      ∑ i : X, ∑ x₄ : X, ∑ x₂ : Z, ∑ x : X, ∑ x₁ : T, (star (Pi (x, x₁) (a, i)) * Pi (x, x₁) (b, x₄)) *
        (star (Sp (i, x₂) (f, y)) * Opn (x₄, x₂, w) ((g, w'), y')) := by
    have h1 : (∑ x : X, ∑ x₁ : T, ∑ x₂ : Z, ∑ x₄ : X, ∑ i : X, (star (Pi (x, x₁) (a, i)) * Pi (x, x₁) (b, x₄)) *
        (star (Sp (i, x₂) (f, y)) * Opn (x₄, x₂, w) ((g, w'), y'))) =
        ∑ q : X × T × Z × X × X, (star (Pi (q.1, q.2.1) (a, q.2.2.2.2)) * Pi (q.1, q.2.1) (b, q.2.2.2.1)) *
          (star (Sp (q.2.2.2.2, q.2.2.1) (f, y)) * Opn (q.2.2.2.1, q.2.2.1, w) ((g, w'), y')) := by
      simp only [Fintype.sum_prod_type]
    have h2 : (∑ i : X, ∑ x₄ : X, ∑ x₂ : Z, ∑ x : X, ∑ x₁ : T, (star (Pi (x, x₁) (a, i)) * Pi (x, x₁) (b, x₄)) *
        (star (Sp (i, x₂) (f, y)) * Opn (x₄, x₂, w) ((g, w'), y'))) =
        ∑ q : X × X × Z × X × T, (star (Pi (q.2.2.2.1, q.2.2.2.2) (a, q.1)) * Pi (q.2.2.2.1, q.2.2.2.2) (b, q.2.1)) *
          (star (Sp (q.1, q.2.2.1) (f, y)) * Opn (q.2.1, q.2.2.1, w) ((g, w'), y')) := by
      simp only [Fintype.sum_prod_type]
    rw [h1, h2]
    exact Fintype.sum_equiv
      { toFun := fun q => (q.2.2.2.2, q.2.2.2.1, q.2.2.1, q.1, q.2.1)
        invFun := fun q => (q.2.2.2.1, q.2.2.2.2, q.2.2.1, q.2.1, q.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ (fun _ => rfl)
  rw [e2]
  simp only [← Finset.sum_mul, hP, ite_mul, one_mul, zero_mul]
  by_cases hab : a = b
  · subst hab
    simp only [true_and, ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp [hab]

end RelAlgebra

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY_cellC2



section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))

/-- **The passage of a strand through the codes `ts` relative to their pairs** (`Ô_ts`): the opened passage, then the
pairs passed back, the strand ending between the pairs and the cell word. -/
abbrev strandListRelPass (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (ts : List N.τ) :
    Matrix (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) A)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
      (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
        ts)) × Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length)ᴴ ⊗ₖ
      (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
        (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ)) *
    (strandListOpenedPass Y N Sw eI A Q ts).submatrix (Equiv.prodAssoc _ _ _) id

/-- **The presented passage relative to the frame with the pairs is the passage relative to the pairs beside the old
frame** (Lemma 15.17): the old frame is passed and passed back. -/
theorem strandListPresentedPass_rel (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (ts : List N.τ) :
    (besideW (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
        (adjoinedPass S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A)) ts.length))ᴴ *
        strandListPresentedPass Y N Sw eI A Q ts =
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q ts).submatrix relRows relCols := by
  have e := adjoinedPass_eq_successive S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A)) ts.length
  have h := rel_cancel (W := Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
    (compPass_old_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A))).1
    (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length) (strandListOpenedPass Y N Sw eI A Q ts)
  rw [e]
  exact h

/-- **The passage of the lift through the codes `ts` relative to their pairs** (`Ô_ts`): the opened passage, then the
pairs passed back, the lift ending between the pairs and the cell word. -/
abbrev listRelPass (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (ts : List N.τ) :
    Matrix (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
      (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t))
        ts)) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandListRelPass Y N Sw eI (cellLiftLetter Y x) Q ts

/-- **The presented passage relative to the frame with the pairs is the passage relative to the pairs beside the old
frame** (Lemma 15.17): the old frame is passed and passed back. -/
theorem listPresentedPass_rel (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (ts : List N.τ) :
    (besideW (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
        (adjoinedPass S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) ts.length))ᴴ *
        listPresentedPass Y N Sw eI x Q ts =
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q ts).submatrix relRows relCols :=
  strandListPresentedPass_rel Y N Sw eI (cellLiftLetter Y x) Q ts

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
