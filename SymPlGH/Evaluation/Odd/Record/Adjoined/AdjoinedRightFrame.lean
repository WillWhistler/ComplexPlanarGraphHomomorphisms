module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairCarried
public import SymPlGH.Evaluation.Odd.Codes.FrobRightAt
public import SymPlGH.Evaluation.Odd.Structure.OpenedInverseLaws
public import SymPlGH.Evaluation.Odd.Structure.DatumReaderHerm

/-!
# The right action of a frame through the passage of a carrier, at the points of one slot (Lemma 13.19)

Lemma 13.19 (the right action of the frame on its opening through the inverse passage of the frame;
the right `K'`-action is the inverse passage of `K'`, Lemma 15.17).

For a family `F` of COPY codes, a frame of sorts `sort` and a carrier `P` of the codes:

* `FrameChain.cableBlocks_colSum`, `FrameChain.sum_cableBlocks_slot`: the blocks of a cable of magic arrays sum to the
  identity along each column; summed over the labels with a given point at one slot, the other slots pass freely and
  the block of the slot remains;
* `FrameChain.framePassage_productLaw`: the passage of the frame through the carrier is natural for the frame product;
* `FrameChain.framePassage_conj_rightMulM`: the right multiplication of the frame, conjugated by its passage through
  the carrier, is the right action through the inverse passage (the element passes the carrier back and multiplies
  from the right);
* `FrameChain.rightActM_slotPoint`: the right action of a point at one slot is the sum of the right multiplications by
  the points at the slot, beside the adjoint blocks of the passage of the code of the slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

section CableSums

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The blocks of a cable of magic arrays sum to the identity along each column. -/
theorem cableBlocks_colSum : ∀ {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ), (∀ i c, ∑ a, passageBlock (P i) a c = 1) →
      ∀ c, ∑ a, cableBlocks P a c = 1
  | 0, D, _, _, P, _, c => by
    simp [cableBlocks]
  | k + 1, D, _, _, P, h, c => by
    have ih := cableBlocks_colSum (fun i => P i.succ) (fun i => h i.succ) (fun i : Fin k => c i.succ)
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
    simp only [h 0 (c 0), Matrix.one_mul, ih]

/-- **A point at one slot passing a cable**: summing the cable over the labels with the given point at the slot, the
other slots pass freely and the block of the slot remains. -/
theorem sum_cableBlocks_slot : ∀ {N : ℕ} {D : Fin N → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    (P : ∀ i, Matrix (Y × D i) (D i × Y) ℂ), (∀ i c, ∑ a, passageBlock (P i) a c = 1) →
    ∀ (k : Fin N) (a : D k) (t : ∀ i, D i),
      ∑ b : (∀ i, D i), (if b k = a then (1 : ℂ) else 0) • cableBlocks P b t = passageBlock (P k) a (t k)
  | 0, _, _, _, _, _, k, _, _ => k.elim0
  | N + 1, D, _, _, P, h, k, a, t => by
    rw [← (Fin.consEquiv D).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, cableBlocks_succ]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · simp only [Fin.cons_zero, Fin.cons_succ, ite_smul, one_smul, zero_smul, Finset.sum_ite_irrel,
        Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Matrix.mul_sum, cableBlocks_colSum (fun i => P i.succ) (fun i => h i.succ), Matrix.mul_one]
    · have ih := sum_cableBlocks_slot (fun i => P i.succ) (fun i => h i.succ) k' a (fun i => t i.succ)
      simp only [Fin.cons_succ, Fin.cons_zero]
      calc ∑ x : D 0, ∑ y : (∀ i : Fin N, D i.succ), (if y k' = a then (1 : ℂ) else 0) •
            (passageBlock (P 0) x (t 0) * cableBlocks (fun i => P i.succ) y fun i => t i.succ)
          = ∑ x : D 0, passageBlock (P 0) x (t 0) * ∑ y : (∀ i : Fin N, D i.succ),
              (if y k' = a then (1 : ℂ) else 0) • cableBlocks (fun i => P i.succ) y fun i => t i.succ := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Matrix.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Matrix.mul_smul]
        _ = passageBlock (P k'.succ) a (t k'.succ) := by
            rw [ih, ← Finset.sum_mul, h 0 (t 0), Matrix.one_mul]

end CableSums

section RightThrough

variable (F : CodeFamily Bool) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The passage of the frame through a carrier is natural for the frame product**, on the entries (the product law
of Lemma 13.19). -/
theorem framePassage_productLaw {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) (y' : Y) (v x y'' : F.Tup sort)
    (y : Y) :
    ∑ t, F.framePassage P sort (y', v) (t, y) * F.frameMul sort t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, F.framePassage P sort (y₁, s) (y'', y) * F.framePassage P sort (y', t) (x, y₁) *
        F.frameMul sort v (t, s) := by
  have e := congrFun (congrFun (F.frameMul_cable (fun s => P.pass s) (fun s => P.magic s) (fun s t => P.braid s t)
    sort v x y'') y') y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at e
  show ∑ t, cableBlocks (fun i => P.pass (sort i)) v t y' y * F.frameMul sort t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, cableBlocks (fun i => P.pass (sort i)) s y'' y₁ y *
      cableBlocks (fun i => P.pass (sort i)) t x y' y₁ * F.frameMul sort v (t, s)
  calc ∑ t, cableBlocks (fun i => P.pass (sort i)) v t y' y * F.frameMul sort t (x, y'')
      = ∑ c, F.frameMul sort c (x, y'') * cableBlocks (fun i => P.pass (sort i)) v c y' y :=
        Finset.sum_congr rfl fun t _ => mul_comm _ _
    _ = ∑ x', ∑ y''', F.frameMul sort v (x', y''') * ∑ y₁, cableBlocks (fun i => P.pass (sort i)) x' x y' y₁ *
          cableBlocks (fun i => P.pass (sort i)) y''' y'' y₁ y := e
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
        ring

/-- **The right multiplication of the frame, conjugated by its passage through a carrier, is the right action through
the inverse passage** (Lemma 13.19): the element passes the carrier back and multiplies from the right. -/
theorem framePassage_conj_rightMulM {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) (y : F.Tup sort → ℂ) :
    (F.framePassage P sort)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.frameMul sort) y) * F.framePassage P sort =
      rightActM (F.frameMul sort) (F.framePassage P sort)ᴴ y := by
  have hu := CodeFamily.cablePass_unitary (fun i => P.pass (sort i)) (fun i => P.magic (sort i))
  exact (rightActM_eq_conj (F.frameMul sort) (F.framePassage P sort) (F.framePassage P sort)ᴴ hu.2
    (inverse_productLaw _ _ _ hu.2 hu.1 (framePassage_productLaw F sort P)) y).symm

/-- **The right action of a point at one slot through the inverse passage**: the right multiplications by the points
at the slot, beside the adjoint blocks of the passage of the code of the slot. -/
theorem rightActM_slotPoint {N : ℕ} (sort : Fin N → Bool) (P : F.Carrier Y) (k : Fin N) (a : F.X (sort k)) :
    rightActM (F.frameMul sort) (F.framePassage P sort)ᴴ (slotPoint F sort k a) =
      ∑ a', rightMulM (F.frameMul sort) (slotPoint F sort k a') ⊗ₖ (passageBlock (P.pass (sort k)) a a')ᴴ := by
  have hs : ∀ t : F.Tup sort, ∑ b, (if b k = a then (1 : ℂ) else 0) • cableBlocks (fun i => P.pass (sort i)) b t =
      passageBlock (P.pass (sort k)) a (t k) :=
    sum_cableBlocks_slot (fun i => P.pass (sort i)) (fun i => (P.magic (sort i)).columnSum) k a
  ext ⟨k₁, w⟩ ⟨k₂, w'⟩
  simp only [rightActM, of_apply, Matrix.sum_apply, kroneckerMap_apply, rightMulM, slotPoint,
    Matrix.conjTranspose_apply]
  show ∑ s, F.frameMul sort k₁ (k₂, s) * ∑ b, star (cableBlocks (fun i => P.pass (sort i)) b s w' w) *
      (if b k = a then 1 else 0) = _
  have e : ∀ s : F.Tup sort, ∑ b, star (cableBlocks (fun i => P.pass (sort i)) b s w' w) *
      (if b k = a then (1 : ℂ) else 0) = star (passageBlock (P.pass (sort k)) a (s k) w' w) := by
    intro s
    have h := congrFun (congrFun (hs s) w') w
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    rw [← h, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> simp
  simp only [e, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s k) (fun a' _ ha => by simp [Ne.symm ha]) (by simp)]
  simp

end RightThrough

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
