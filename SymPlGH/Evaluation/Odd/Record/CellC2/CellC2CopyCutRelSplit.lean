module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutTailCell
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutLhsSplit
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The relative passage through `t :: ts` as the code part after the later passage (Lemmas 15.17 and 13.19)

See Lemmas 15.17 and 13.19.

* `besidePass_absorb`, `rel_split`: a passage beside the first pair is a coisometry when the passage is, and the
  relative passage splits at it;
* `RNatCell.codePartPass`: the code part of the relative passage through `t :: ts`, with the later pairs passing the
  cell word of `t`;
* `RNatCell.listRelPass_cons_split`: **the relative passage through `t :: ts` is the code part after the relative
  passage through `ts` moved past the cell word of `t` by the later pairs** (the input `hRel` of `lhsSplit_algebra`).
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


section PassUnitary

variable {Z Xa Yy P0 R0 : Type} [Fintype Z] [DecidableEq Z] [Fintype Xa] [DecidableEq Xa] [Fintype Yy]
  [DecidableEq Yy] [Fintype P0] [DecidableEq P0] [Fintype R0]

/-- The passage beside the first pair, on reordered rows, is a coisometry: `Π (Πᴴ M) = M`. -/
theorem besidePass_absorb {E : Type} (c : Matrix (Z × Xa) (Xa × Z) ℂ) (hc : c * cᴴ = 1)
    (ρ : R0 ≃ P0 × (Z × (Xa × Yy))) (M : Matrix R0 E ℂ) :
    ((1 : Matrix P0 P0 ℂ) ⊗ₖ passInMat c Yy).submatrix ρ id *
      ((((1 : Matrix P0 P0 ℂ) ⊗ₖ passInMat c Yy).submatrix ρ id)ᴴ * M) = M := by
  classical
  rw [← Matrix.mul_assoc]
  convert Matrix.one_mul M
  rw [Matrix.conjTranspose_submatrix]
  refine (Matrix.submatrix_mul _ _ ρ (Equiv.refl _) ρ (Equiv.bijective _)).symm.trans ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, passInMat_mul_adj c hc, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The relative passage split at a coisometry `Π`: `Ct Rts = (Ct Π) (Πᴴ Rts)`. -/
theorem rel_split {A B D E : Type} [Fintype B] [Fintype D] (Ct : Matrix A B ℂ)
    (Rts : Matrix B E ℂ) (Pi : Matrix B D ℂ) (L : Matrix D E ℂ) (hU : Pi * (Piᴴ * Rts) = Rts)
    (hT : Piᴴ * Rts = L) : Ct * Rts = Ct * Pi * L := by
  rw [← hT, Matrix.mul_assoc Ct, hU]

end PassUnitary

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.FExtY Notation.FSidesY Notation.FVacY Notation.FObjY
  Notation.FBaseY Notation.FCTY Notation.FYw Notation.FXl Notation.XC Notation.WT_WR_etc Notation.ZR_ZT Notation.UT_VR

section RelSplit

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.ONEX_2 Notation.VTT_VRR_etc_2 Notation.WOf_VOf_etc Notation.TAILY Notation.PP Notation.SPW_LRP
  Notation.PIW

open scoped Notation.LObjY

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "LRPA" => (strandListRelPass Y N Sw eI A Q ts).submatrix (Equiv.prodAssoc ZR XCA WR).symm
  (Equiv.prodAssoc ZR WR XCA).symm

set_option hygiene false in
local notation "PIWA" => ((1 : Matrix PP PP ℂ) ⊗ₖ passInMat (SPW) (XCA × WR)).submatrix
  (fun r : (PP × WT) × ((ZR × XCA) × WR) => (r.1.1, (r.1.2, (r.2.1.1, (r.2.1.2, r.2.2))))) id

/-- **The code part of the relative passage of a strand through `t :: ts`** (Lemma 13.19): the strand passing back all
the pairs, after the regrouping step, the opened passage of `t` beside the later pairs and the strand passing the
later pairs, after the later pairs passing the cell word of `t`. -/
def strandCodePartPass (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) (ts : List N.τ) :
    Matrix ((ZT × XCA) × WTT) (PP × (ZR × (WT × (XCA × WR)))) ℂ :=
  (((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) (ts.length + 1))ᴴ ⊗ₖ
      (1 : Matrix WTT WTT ℂ)) *
    (((1 : Matrix XCA XCA ℂ) ⊗ₖ regroupStep Y N Sw t ts) *
      (strandOpenedCodePass Y N Sw eI (A := A) Q t ⊗ₖ (1 : Matrix (ZR × WR) (ZR × WR) ℂ)).submatrix
        (Equiv.prodAssoc XCA (PP × WT) (ZR × WR)).symm (Equiv.prodAssoc (PP × WT) XCA (ZR × WR)).symm *
      ((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ
        ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length) ⊗ₖ
          (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc XCA ZR WR).symm id)).submatrix
      (Equiv.prodAssoc XCA ZT WTT) id) * PIWA

/-- **The relative passage of a strand through `t :: ts` is the code part after the relative passage through `ts`
moved past the cell word of `t` by the later pairs**, beside the first pair (`strandListRelPass_cons`,
`relTail_ltensor`). -/
theorem strandListRelPass_cons_split (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) (ts : List N.τ) :
    strandListRelPass Y N Sw eI A Q (t :: ts) = strandCodePartPass Y N Sw eI A Q t ts *
      ((1 : Matrix PP PP ℂ) ⊗ₖ ltensorMat (SPW) (LRPA)).submatrix id
        (fun q : (ZT × (WT × WR)) × XCA => (((Fin.consEquiv fun _ => PP).symm q.1.1).1,
          (((Fin.consEquiv fun _ => PP).symm q.1.1).2, (q.1.2.1, (q.1.2.2, q.2))))) := by
  have h := strandListRelPass_cons Y N Sw eI (A := A) Q t ts
  have hT := relTail_ltensor (P := PP) (Wr := WR) (X := XCA) (Fin.consEquiv fun _ => PP) (SPW)
    (strandListRelPass Y N Sw eI A Q ts)
  have hU := fun {E : Type} (M : Matrix ((PP × WT) × ((ZR × XCA) × WR)) E ℂ) =>
    besidePass_absorb (E := E) (P0 := PP) (Yy := XCA × WR) (R0 := (PP × WT) × ((ZR × XCA) × WR)) (SPW)
    (slotPairsPass_unitary (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).2
    ⟨fun r : (PP × WT) × ((ZR × XCA) × WR) => (r.1.1, (r.1.2, (r.2.1.1, (r.2.1.2, r.2.2)))),
      fun r => ((r.1, r.2.1), ((r.2.2.1, r.2.2.2.1), r.2.2.2.2)), fun _ => rfl, fun _ => rfl⟩ M
  exact h.trans (rel_split _ _ _ _ (hU _) hT)

/-- **The code part of the relative passage through `t :: ts`** (Lemma 13.19): the lift passing back all the pairs,
after the regrouping step, the opened passage of `t` beside the later pairs and the lift passing the later pairs,
after the later pairs passing the cell word of `t`. -/
def codePartPass (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ) :
    Matrix ((ZT × XC) × WTT) (PP × (ZR × (WT × (XC × WR)))) ℂ :=
  strandCodePartPass Y N Sw eI (cellLiftLetter Y x) Q t ts

/-- **The relative passage through `t :: ts` is the code part after the relative passage through `ts` moved past the
cell word of `t` by the later pairs**, beside the first pair (`listRelPass_cons`, `relTail_ltensor`). -/
theorem listRelPass_cons_split (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ) :
    listRelPass Y N Sw eI x Q (t :: ts) = codePartPass Y N Sw eI x Q t ts *
      ((1 : Matrix PP PP ℂ) ⊗ₖ ltensorMat (SPW) (LRP)).submatrix id
        (fun q : (ZT × (WT × WR)) × XC => (((Fin.consEquiv fun _ => PP).symm q.1.1).1,
          (((Fin.consEquiv fun _ => PP).symm q.1.1).2, (q.1.2.1, (q.1.2.2, q.2))))) := by
  kernel_exact strandListRelPass_cons_split Y N Sw eI (cellLiftLetter Y x) Q t ts

end RelSplit

end RNatCell

end SymPlGH.Evaluation.Odd.Record
