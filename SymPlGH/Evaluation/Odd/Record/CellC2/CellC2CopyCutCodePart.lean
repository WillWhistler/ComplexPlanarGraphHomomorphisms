module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRelCons
public import SymPlGH.Evaluation.Odd.Record.Copy.CopyCutCodeSplit
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutSide
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellC2.Notation

/-!
# The code part of the cut at a list of codes with one more code (Lemmas 15.17 and 13.19)

Lemmas 15.17 and 13.19 (the passage through a word is the successive passage through
its letters).

The passage relative to the pairs through `t :: ts` on the coordinates of the codes is the code part of `t` after the
passage relative to the pairs through `ts` on the coordinates of `ts`, beside the code `t`:

* `codePart_factor_apply`, `codePart_apply`, `regroup_cancel`, `ofEquivConj_unitary` (matrix algebra);
* `regroupStep_unitary`: the regrouping step is unitary;
* `codePartMat`: the code part of `t` on the coordinates of `t`, the later pairs and the lift entering;
* `listRelCodes_cons`: **the passage relative to the pairs through `t :: ts` on the coordinates of the codes is the
  code part of `t` after the passage relative to the pairs through `ts` on the coordinates of `ts`**, entrywise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSimpArgs false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_adj ofEquiv_mul)

section CodePartAlgebra

variable {X P Zr Wt Wr Ht Wd : Type} [Fintype X] [DecidableEq X] [Fintype P] [DecidableEq P] [Fintype Zr]
  [DecidableEq Zr] [Fintype Wt] [DecidableEq Wt] [Fintype Wr] [DecidableEq Wr] [Fintype Ht] [DecidableEq Ht]
  [Fintype Wd]

/-- Entrywise formula for the factored code part of the cut. -/
theorem codePart_factor_apply (Λt : Matrix (P × Wt) Ht ℂ)
    (Rel0 : Matrix ((Zr × X) × Wr) ((Zr × Wr) × X) ℂ) (L0 : Matrix (Zr × Wr) Wd ℂ) (pw : P × Wt)
    (y : (Zr × X) × Wr) (h : Ht) (ω : Wd) (x' : X) :
    (((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ Rel0).submatrix id (Equiv.prodAssoc (P × Wt) (Zr × Wr) X) *
        ((Λt ⊗ₖ L0) ⊗ₖ (1 : Matrix X X ℂ))) (pw, y) ((h, ω), x') =
      Λt pw h * (Rel0 * (L0 ⊗ₖ (1 : Matrix X X ℂ))) y (ω, x') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.sum_eq_single pw (fun pw' _ hp => Finset.sum_eq_zero fun ζ _ => Finset.sum_eq_zero fun x'' _ => by
      simp [Matrix.one_apply_ne (Ne.symm hp)]) (by simp)]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodAssoc_apply, id,
    ite_true, one_mul, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- A unitary between two permutations is unitary. -/
theorem ofEquivConj_unitary {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]
    [DecidableEq C] [Fintype D] [DecidableEq D] (e1 : B ≃ A) (M : Matrix B C ℂ) (e2 : D ≃ C) (hM : Mᴴ * M = 1) :
    (ofEquiv e1 * M * ofEquiv e2)ᴴ * (ofEquiv e1 * M * ofEquiv e2) = 1 := by
  have hp : ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] (e : U ≃ V),
      (ofEquiv e)ᴴ * ofEquiv e = 1 := by
    intro U V _ _ _ _ e
    rw [ofEquiv_adj, ofEquiv_mul]
    ext u u'
    simp [ofEquiv_apply, Matrix.one_apply]
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ofEquiv e1)ᴴ, hp, Matrix.one_mul, ← Matrix.mul_assoc Mᴴ, hM, Matrix.one_mul, hp]

/-- The regrouping cancels on the coordinates it regroups. -/
theorem regroup_cancel {R0 R1 A B C : Type} [Fintype R1] [Fintype A] [Fintype B] [DecidableEq B]
    (CP : Matrix R0 R1 ℂ) (Sec : Matrix R1 (B × X) ℂ) (RS : Matrix A B ℂ) (Mx : Matrix B C ℂ)
    (hRS : RSᴴ * RS = 1) :
    CP * (Sec * (RS ⊗ₖ (1 : Matrix X X ℂ))ᴴ) * ((RS * Mx) ⊗ₖ (1 : Matrix X X ℂ)) =
      CP * (Sec * (Mx ⊗ₖ (1 : Matrix X X ℂ))) := by
  rw [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul,
    ← Matrix.mul_assoc RSᴴ, hRS, Matrix.one_mul, Matrix.mul_one]

/-- **The code part after the passage of the later codes, entrywise**: the code part of `t` placed on the coordinates
of `t`, after the passage relative to the pairs of the later codes on their coordinates. -/
theorem codePart_entry {R0 : Type} [Fintype R0] (RC : Matrix R0 ((P × Wt) × ((Zr × X) × Wr)) ℂ)
    (Λt : Matrix (P × Wt) Ht ℂ) (Rel0 : Matrix ((Zr × X) × Wr) ((Zr × Wr) × X) ℂ) (L0 : Matrix (Zr × Wr) Wd ℂ)
    (r : R0) (h : Ht) (ω : Wd) (x' : X) :
    (RC * (((1 : Matrix (P × Wt) (P × Wt) ℂ) ⊗ₖ Rel0).submatrix id (Equiv.prodAssoc (P × Wt) (Zr × Wr) X) *
        ((Λt ⊗ₖ L0) ⊗ₖ (1 : Matrix X X ℂ)))) r ((h, ω), x') =
      ∑ y : (Zr × X) × Wr, (RC * (Λt ⊗ₖ (1 : Matrix ((Zr × X) × Wr) ((Zr × X) × Wr) ℂ))) r (h, y) *
        (Rel0 * (L0 ⊗ₖ (1 : Matrix X X ℂ))) y (ω, x') := by
  have hD : ∀ y : (Zr × X) × Wr, (RC * (Λt ⊗ₖ (1 : Matrix ((Zr × X) × Wr) ((Zr × X) × Wr) ℂ))) r (h, y) =
      ∑ pw : P × Wt, RC r (pw, y) * Λt pw h := by
    intro y
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun pw _ => ?_
    rw [Finset.sum_eq_single y (fun y' _ hy => by simp [Matrix.one_apply_ne hy]) (by simp)]
    simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [codePart_factor_apply, hD]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun pw _ => ?_
  ring

end CodePartAlgebra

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

variable (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

/-- **The regrouping step is unitary.** -/
theorem regroupStep_unitary (t : N.τ) (ts : List N.τ) :
    (regroupStep Y N Sw t ts)ᴴ * regroupStep Y N Sw t ts = 1 := by
  refine ofEquivConj_unitary _ _ _ ?_
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose, ← mul_kronecker_mul, Matrix.one_mul,
    (slotPairsPass_unitary (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length).2, Matrix.one_kronecker_one,
    Matrix.one_kronecker_one]

open scoped Notation.ONEX

set_option hygiene false in
local notation "XCA" => Fine.wordTy (YB) ((CBaseY) A)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix XCA XCA ℂ)

/-- **The passage relative to the pairs through `ts` on the coordinates of the codes** (`C_ts`). -/
abbrev strandListRelCodes (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (ts : List N.τ) :
    Matrix (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) A)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
      (N.G.word ts × Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  strandListRelPass Y N Sw eI A Q ts *
    ((regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts) ⊗ₖ ONEA)

/-- The passage of the strand through the code `t` relative to its pair (`(p₁ᴴ ⊗ 1) O_t`). -/
abbrev strandCodeRelPass (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) :
    Matrix ((PP × XCA) × WT) ((PP × WT) × XCA) ℂ :=
  ((slotPairPass (Fine.wordCar (PcY) ((CBaseY) A)))ᴴ ⊗ₖ (1 : Matrix WT WT ℂ)) *
    (strandOpenedCodePass Y N Sw eI (A := A) Q t).submatrix (Equiv.prodAssoc XCA PP WT) id

/-- **The code part of `t`** on the coordinates of `t`, the later pairs and the strand entering beside the word of the
later codes: the later pairs pass the strand, the strand passes `t` relative to its pair, the later pairs pass back
through the word of `t` and the strand. -/
abbrev strandCodePartCell (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) (ts : List N.τ) :
    Matrix ((ZT × XCA) × (WT × WR)) ((N.G.code t).H × ((ZR × XCA) × WR)) ℂ :=
  relCodeSplitRHS (Wr := WR) (Fin.consEquiv fun _ : Fin (ts.length + 1) => PP)
      (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length)
      (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length) (strandCodeRelPass Y N Sw eI A Q t) *
    ((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ
      ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length) ⊗ₖ
        (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc XCA ZR WR).symm id) *
    ((ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix ((ZR × XCA) × WR) ((ZR × XCA) × WR) ℂ))

/-- **The passage relative to the pairs through `t :: ts` on the coordinates of the codes** (Lemma 13.19): the code
part of `t` after the passage relative to the pairs through `ts` on its coordinates, as matrices. -/
theorem strandListRelCodes_eq (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) (ts : List N.τ) :
    strandListRelCodes Y N Sw eI emb A Q (t :: ts) =
      (relCodeSplitRHS (Wr := WR) (Fin.consEquiv fun _ : Fin (ts.length + 1) => PP)
          (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length)
          (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length) (strandCodeRelPass Y N Sw eI A Q t) *
        ((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ
          ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length) ⊗ₖ
            (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc XCA ZR WR).symm id)) *
      (((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q ts).submatrix id
          (Equiv.prodAssoc (PP × WT) (ZR × WR) XCA) *
        (((ofEquiv (eI t) * emb t) ⊗ₖ (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts *
          FrameChain.listEmb emb ts)) ⊗ₖ ONEA)) := by
  have h2 := strandListRelPass_cons Y N Sw eI (A := A) Q t ts
  have hRS := regroupStep_unitary Y N Sw t ts
  have h1 := relCodeSplit (Wr := WR) (Fin.consEquiv fun _ : Fin (ts.length + 1) => PP)
    (slotPairPass (Fine.wordCar (PcY) ((CBaseY) A)))
    (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) A)) ts.length)
    (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length) (strandOpenedCodePass Y N Sw eI (A := A) Q t)
  have hE : regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI (t :: ts) * FrameChain.listEmb emb (t :: ts) =
      regroupStep Y N Sw t ts * ((ofEquiv (eI t) * emb t) ⊗ₖ
        (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)) := by
    rw [regroupMat_cons Y N Sw eI t ts]
    exact (Matrix.mul_assoc _ _ _).trans (congrArg (fun M => regroupStep Y N Sw t ts * M)
      (mul_kronecker_mul (ofEquiv (eI t)) (emb t) (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts)
        (FrameChain.listEmb emb ts)).symm)
  unfold strandListRelCodes
  rw [hE, h2]
  refine (regroup_cancel _ _ _ _ hRS).trans ?_
  refine congrArg (fun M => M * _) ?_
  rw [← submatrix_mul_left_id]
  refine (Matrix.mul_assoc _ _ _).symm.trans ?_
  exact congrArg (fun M => M * _) h1

/-- **The passage relative to the pairs through `t :: ts` on the coordinates of the codes, entrywise**: the code part
of `t` after the passage relative to the pairs through `ts`. -/
theorem strandListRelCodes_cons_apply (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) (t : N.τ) (ts : List N.τ)
    (r : (ZT × XCA) × (WT × WR)) (h : (N.G.code t).H) (ω : N.G.word ts) (x' : XCA) :
    strandListRelCodes Y N Sw eI emb A Q (t :: ts) r ((h, ω), x') =
      ∑ y : (ZR × XCA) × WR, strandCodePartCell Y N Sw eI emb A Q t ts r (h, y) *
        strandListRelCodes Y N Sw eI emb A Q ts y (ω, x') := by
  rw [strandListRelCodes_eq]
  exact codePart_entry _ _ _ _ r h ω x'

/-- **The passage relative to the pairs through `ts` on the coordinates of the codes** (`C_ts`). -/
abbrev listRelCodes (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (ts : List N.τ) :
    Matrix (((Fin ts.length → S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
      (N.G.word ts × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandListRelCodes Y N Sw eI emb (cellLiftLetter Y x) Q ts

/-- The passage of the lift through the code `t` relative to its pair (`(p₁ᴴ ⊗ 1) O_t`). -/
abbrev codeRelPass (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) :
    Matrix ((PP × XC) × WT) ((PP × WT) × XC) ℂ :=
  strandCodeRelPass Y N Sw eI (cellLiftLetter Y x) Q t

/-- **The code part of `t`** on the coordinates of `t`, the later pairs and the lift entering beside the word of the
later codes: the later pairs pass the lift, the lift passes `t` relative to its pair, the later pairs pass back
through the word of `t` and the lift. -/
abbrev codePartCell (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ) :
    Matrix ((ZT × XC) × (WT × WR)) ((N.G.code t).H × ((ZR × XC) × WR)) ℂ :=
  strandCodePartCell Y N Sw eI emb (cellLiftLetter Y x) Q t ts

/-- **The passage relative to the pairs through `t :: ts` on the coordinates of the codes** (Lemma 13.19): the code
part of `t` after the passage relative to the pairs through `ts` on its coordinates, as matrices. -/
theorem listRelCodes_eq (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ) :
    listRelCodes Y N Sw eI emb x Q (t :: ts) =
      (relCodeSplitRHS (Wr := WR) (Fin.consEquiv fun _ : Fin (ts.length + 1) => PP)
          (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) ts.length)
          (slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (Sw t))) ts.length) (codeRelPass Y N Sw eI x Q t) *
        ((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ
          ((slotPairsPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) ts.length) ⊗ₖ
            (1 : Matrix WR WR ℂ)).submatrix (Equiv.prodAssoc XC ZR WR).symm id)) *
      (((1 : Matrix (PP × WT) (PP × WT) ℂ) ⊗ₖ listRelPass Y N Sw eI x Q ts).submatrix id
          (Equiv.prodAssoc (PP × WT) (ZR × WR) XC) *
        (((ofEquiv (eI t) * emb t) ⊗ₖ (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts *
          FrameChain.listEmb emb ts)) ⊗ₖ ONEX)) := by
  kernel_exact strandListRelCodes_eq Y N Sw eI emb (cellLiftLetter Y x) Q t ts

/-- **The passage relative to the pairs through `t :: ts` on the coordinates of the codes, entrywise**: the code part
of `t` after the passage relative to the pairs through `ts`. -/
theorem listRelCodes_cons_apply (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) (t : N.τ) (ts : List N.τ)
    (r : (ZT × XC) × (WT × WR)) (h : (N.G.code t).H) (ω : N.G.word ts) (x' : XC) :
    listRelCodes Y N Sw eI emb x Q (t :: ts) r ((h, ω), x') =
      ∑ y : (ZR × XC) × WR, codePartCell Y N Sw eI emb x Q t ts r (h, y) *
        listRelCodes Y N Sw eI emb x Q ts y (ω, x') := by
  kernel_exact strandListRelCodes_cons_apply Y N Sw eI emb (cellLiftLetter Y x) Q t ts r h ω x'

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
