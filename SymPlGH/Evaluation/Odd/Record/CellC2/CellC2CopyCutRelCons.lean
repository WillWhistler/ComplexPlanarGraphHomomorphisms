module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRel
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The passage relative to the pairs through a list of codes with one more code (Lemmas 15.17 and 13.19)

Lemmas 15.17 and 13.19 (the passage through a word is the successive passage through
its letters).

* `relPass_cons` (matrix algebra): the passage relative to the pairs through a regrouped successive passage is the code
  part after the passage of the later codes relative to their pairs, lifted beside the pair and the cell word of the
  first code and read back through the regrouping (`submatrix_mul_left_id`);
* `listRelPass_cons`: **the passage of the lift through `t :: ts` relative to the pairs is the code part of `t` after
  the passage through `ts` relative to its pairs, beside the pair and the cell word of `t`, read back through the
  regrouping step**.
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


section RelConsAlgebra

variable {X P Zr Wt Wr Z' : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [Fintype Zr]
  [DecidableEq Zr] [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr] [Fintype Z'] [DecidableEq Z']

omit [DecidableEq X] [DecidableEq P] [DecidableEq Zr] [DecidableEq Wt] [DecidableEq Wr] [DecidableEq Z'] in
/-- A product read through a bijection of its rows only. -/
theorem submatrix_mul_left_id {A B C D : Type} [Fintype B] (M : Matrix A B ℂ) (N : Matrix B C ℂ) (e : D → A) :
    M.submatrix e id * N = (M * N).submatrix e id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- **The relative passage through `t :: ts` splits** (Lemma 13.19): the passage relative to the pairs through the
regrouped successive passage is the code part (the opened passage of `t`, the lift passing the later pairs) after the
passage of `ts` relative to its pairs beside the pair and the cell word of `t`, read back through the regrouping. -/
theorem relPass_cons (Sp' : Matrix (X × Z') (Z' × X) ℂ) (Spr : Matrix (X × Zr) (Zr × X) ℂ) (hSpr : Spr * Sprᴴ = 1)
    (Sm : Matrix (Z' × (Wt × Wr)) ((P × Wt) × (Zr × Wr)) ℂ)
    (Ot : Matrix (X × (P × Wt)) ((P × Wt) × X) ℂ) (Or : Matrix (X × (Zr × Wr)) ((Zr × Wr) × X) ℂ) :
    (Sp'ᴴ ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)) *
        (((1 : Matrix X X ℂ) ⊗ₖ Sm) * successiveCablePassage Ot Or * (Sm ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
          (Equiv.prodAssoc _ _ _) id =
      ((Sp'ᴴ ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)) *
        (((1 : Matrix X X ℂ) ⊗ₖ Sm) *
          (Ot ⊗ₖ (1 : Matrix (Zr × Wr) (Zr × Wr) ℂ)).submatrix (Equiv.prodAssoc X (P × Wt) (Zr × Wr)).symm
            (Equiv.prodAssoc (P × Wt) X (Zr × Wr)).symm *
          ((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
            (Spr ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc X Zr Wr).symm id)).submatrix
          (Equiv.prodAssoc _ _ _) id) *
      (((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
          ((Sprᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * Or.submatrix (Equiv.prodAssoc X Zr Wr) id)).submatrix id
          (Equiv.prodAssoc (P × Wt) (Zr × Wr) X) * (Sm ⊗ₖ (1 : Matrix X X ℂ))ᴴ) := by
  have hO : Or = (Spr ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc X Zr Wr).symm id *
      ((Sprᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * Or.submatrix (Equiv.prodAssoc X Zr Wr) id) := by
    have e1 : (Spr ⊗ₖ (1 : Matrix Wr Wr ℂ)) * ((Sprᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) *
        Or.submatrix (Equiv.prodAssoc X Zr Wr) id) = Or.submatrix (Equiv.prodAssoc X Zr Wr) id := by
      rw [← Matrix.mul_assoc, ← mul_kronecker_mul, hSpr, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul]
    have e2 := congrArg (fun M => M.submatrix (Equiv.prodAssoc X Zr Wr).symm id) e1
    simp only at e2
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_id_id] at e2
    rw [e2]
    ext i j
    simp only [Matrix.submatrix_apply, id, Equiv.apply_symm_apply]
  have hK : (1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ Or =
      ((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
          (Spr ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc X Zr Wr).symm id) *
        ((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
          ((Sprᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * Or.submatrix (Equiv.prodAssoc X Zr Wr) id)) := by
    conv_lhs => rw [hO]
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have hB : successiveCablePassage Ot Or =
      (Ot ⊗ₖ (1 : Matrix (Zr × Wr) (Zr × Wr) ℂ)).submatrix (Equiv.prodAssoc X (P × Wt) (Zr × Wr)).symm
          (Equiv.prodAssoc (P × Wt) X (Zr × Wr)).symm *
        (((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
            (Spr ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix (Equiv.prodAssoc X Zr Wr).symm id) *
          ((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
            ((Sprᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * Or.submatrix (Equiv.prodAssoc X Zr Wr) id)).submatrix id
            (Equiv.prodAssoc (P × Wt) (Zr × Wr) X)) := by
    rw [successiveCablePassage_eq_placements, hK, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id]
  rw [hB, Matrix.mul_assoc (Sp'ᴴ ⊗ₖ (1 : Matrix (Wt × Wr) (Wt × Wr) ℂ)), ← submatrix_mul_left_id]
  conv_lhs => rw [← Matrix.mul_assoc _ _ (((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
    ((Sprᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * Or.submatrix (Equiv.prodAssoc X Zr Wr) id)).submatrix id
      (Equiv.prodAssoc (P × Wt) (Zr × Wr) X)), ← Matrix.mul_assoc _ _ (((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ
    ((Sprᴴ ⊗ₖ (1 : Matrix Wr Wr ℂ)) * Or.submatrix (Equiv.prodAssoc X Zr Wr) id)).submatrix id
      (Equiv.prodAssoc (P × Wt) (Zr × Wr) X)), ← submatrix_mul_left_id]
  simp only [Matrix.mul_assoc]

end RelConsAlgebra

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

open scoped Notation.XC Notation.WT_WR_etc Notation.PP Notation.ZR_ZT

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

/-- **The passage through `t :: ts` relative to the pairs** is the code part of `t` (the opened passage of `t`, the
lift passing the pairs of `ts` there and back) after the passage through `ts` relative to its pairs beside the pair and
the cell word of `t`, read back through the regrouping step. -/
theorem strandListRelPass_cons (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        A))) ℂ) (t : N.τ) (ts : List N.τ) :
    strandListRelPass Y N Sw eI A Q (t :: ts) =
      (((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) (ts.length + 1))ᴴ ⊗ₖ
          (1 : Matrix WTT WTT ℂ)) *
        (((1 : Matrix XCA XCA ℂ) ⊗ₖ regroupStep Y N Sw t ts) *
          (strandOpenedCodePass Y N Sw eI A Q t ⊗ₖ (1 : Matrix (ZR × WR) (ZR × WR) ℂ)).submatrix
            (Equiv.prodAssoc XCA (PP × WT) (ZR × WR)).symm (Equiv.prodAssoc (PP × WT) XCA (ZR × WR)).symm *
          ((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ
            ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length) ⊗ₖ
              (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc XCA ZR WR).symm id)).submatrix
          (Equiv.prodAssoc XCA ZT WTT) id) *
      (((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q ts).submatrix id
          (Equiv.prodAssoc (PP × WT) (ZR × WR) XCA) *
        (regroupStep Y N Sw t ts ⊗ₖ (1 : Matrix XCA XCA ℂ))ᴴ) := by
  have h := relPass_cons (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) (ts.length + 1))
    (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length)
    (slotPairsPass_unitary (Fine.wordCar (PcY) ((CBaseY) A)) ts.length).2
    (regroupStep Y N Sw t ts) (strandOpenedCodePass Y N Sw eI A Q t) (strandListOpenedPass Y N Sw eI A Q ts)
  have hc := congrArg (fun M => ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A))
      (ts.length + 1))ᴴ ⊗ₖ (1 : Matrix WTT WTT ℂ)) * M.submatrix (Equiv.prodAssoc XCA ZT WTT) id)
    (strandListOpenedPass_cons Y N Sw eI A Q t ts)
  exact hc.trans h

/-- **The passage through `t :: ts` relative to the pairs** is the code part of `t` (the opened passage of `t`, the
lift passing the pairs of `ts` there and back) after the passage through `ts` relative to its pairs beside the pair and
the cell word of `t`, read back through the regrouping step. -/
theorem listRelPass_cons (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t) (I t × (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ) :
    listRelPass Y N Sw eI x Q (t :: ts) =
      (((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) (ts.length + 1))ᴴ ⊗ₖ
          (1 : Matrix WTT WTT ℂ)) *
        (((1 : Matrix XC XC ℂ) ⊗ₖ regroupStep Y N Sw t ts) *
          (openedCodePass Y N Sw eI x Q t ⊗ₖ (1 : Matrix (ZR × WR) (ZR × WR) ℂ)).submatrix
            (Equiv.prodAssoc XC (PP × WT) (ZR × WR)).symm (Equiv.prodAssoc (PP × WT) XC (ZR × WR)).symm *
          ((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ
            ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) ts.length) ⊗ₖ
              (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc XC ZR WR).symm id)).submatrix
          (Equiv.prodAssoc XC ZT WTT) id) *
      (((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q ts).submatrix id
          (Equiv.prodAssoc (PP × WT) (ZR × WR) XC) *
        (regroupStep Y N Sw t ts ⊗ₖ (1 : Matrix XC XC ℂ))ᴴ) :=
  strandListRelPass_cons Y N Sw eI (cellLiftLetter Y x) Q t ts

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
