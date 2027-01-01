module

public import SymPlGH.Evaluation.Odd.Fine.FrameRightUnits
public import SymPlGH.Evaluation.Odd.Fine.OpenedPosition
public import SymPlGH.Evaluation.Odd.Fine.FrameCentralUnits
public import SymPlGH.Evaluation.Odd.Fine.LastPairCount

/-!
# The reading at the last two slots is linear over the frame of the last two slots (Lemma 15.17)

Lemma 15.17 (in the proof, the realisation of a lift `X` at the first pair of slots of `K` is
`X^1 := F_B(U X)` with the opened `A`-actions), Lemma 13.19 (the right action of the reference on an opened
carrier through its passage).

For a map of opened words actual over the members opened by the slots before the last two, its reading `f` at the last
two slots (`PairReads`) commutes with the right actions of the frame of the last two slots through the passages of the
words: `(f ⊗ 1_∅)(1_u ⊗ R(w)) = (1_v ⊗ R(w))(f ⊗ 1_∅)` for every state `w` of that frame (`PairReads.right`). The member
`F_B(f)` commutes on the regular range with the right action of the placed state through the passage of the frame
(the bimodule property of its compression), both sides are opened by the slots before the last two
(`pairOpened_frameRight`, `PairOpened.ltensor`), and a matrix opened by those slots that vanishes on the regular lists
is zero (`PairOpened.eq_zero_of_regular`).

It also commutes with the left multiplications of that frame: `f (L(w) ⊗ 1) = (L(w) ⊗ 1) f` (`PairReads.left`). The left
multiplication by a state placed on the last two slots is not opened by the slots before them (a slot of one sort
crosses the placed points by the self-passage of its code), but on the elements constant in those slots it is the left
multiplication of the last two slots (`frameLeft_lastPairUnits`). So the commutation of `F_B(f)` with it on the
regular range, contracted by the units of the slots before the last two, is `c (f (L(w) ⊗ 1) - (L(w) ⊗ 1) f) = 0`
with `c` the count of regular completions (`lastPairUnits_regular`, `lastPairCount_ne_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section UnitWord

variable {T Z : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]

/-- **The left tensor rule at the empty word** is the right tensor rule of the matrix moved past the word. -/
theorem ltensorMat_kron_unit (c : Matrix (Z × T) (T × Z) ℂ) (X : Matrix T T ℂ) :
    ltensorMat c (X ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      rtensorMat (cᴴ * ((1 : Matrix Z Z ℂ) ⊗ₖ X) * c) Unit := by
  ext ⟨a, z, ⟨⟩⟩ ⟨b, z', ⟨⟩⟩
  simp only [ltensorMat, passInMat, rtensorMat, Matrix.mul_apply, Matrix.of_apply, conjTranspose_apply,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.univ_punit, Finset.sum_singleton, ite_true,
    mul_one]

/-- A matrix tensored with the scalar `1` is determined by the matrix. -/
theorem rtensorMat_unit_injective {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    {A B : Matrix (T × Y') (T × Y) ℂ} (h : rtensorMat A Unit = rtensorMat B Unit) : A = B := by
  ext ⟨i, y'⟩ ⟨j, y⟩
  have e := congrFun (congrFun h (i, (y', ()))) (j, (y, ()))
  simpa [rtensorMat] using e

end UnitWord

section Placed

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The units of the slots before the last two place a state of the last two slots.** -/
theorem lastPairUnits_mul : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (v : Matrix (F.Tup (lastTwo sort)) Unit ℂ),
    lastPairUnits F sort * v = placeLast sort v
  | 0, sort, v => by
    change (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) * (show Matrix (F.Tup sort) Unit ℂ from v) = placeLast sort v
    rw [Matrix.one_mul]
    ext τ u
    rfl
  | n + 1, sort, v => by
    change F.headMat sort * lastPairUnits F (slotTail sort) *
        (show Matrix (F.Tup (lastTwo (slotTail sort))) Unit ℂ from v) = placeLast sort v
    rw [Matrix.mul_assoc, lastPairUnits_mul (slotTail sort)]
    ext τ u
    simp only [Matrix.mul_apply, CodeFamily.headMat, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl

/-- Matrices agreeing on every basis column agree. -/
theorem eq_of_mul_single_col {A B : Type} [Fintype B] [DecidableEq B] {M N : Matrix A B ℂ}
    (h : ∀ b : B, M * Matrix.single b () (1 : ℂ) = N * Matrix.single b () (1 : ℂ)) : M = N := by
  ext a b
  have e := congrFun (congrFun (h b) a) ()
  simpa [Matrix.mul_apply, Matrix.single_apply] using e

/-- **The left multiplication by a placed state on the placed states** is the left multiplication of the last two
slots: `L(placeLast w) H = H L₂(w)` (the units at the slots before the last two pass every crossing). -/
theorem frameLeft_lastPairUnits {n : ℕ} (sort : Fin (n + 2) → σ) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    frobeniusLeftAction (F.frameMul sort) (placeLast sort w) * lastPairUnits F sort =
      lastPairUnits F sort * frobeniusLeftAction (F.frameMul (lastTwo sort)) w := by
  have hR : ∀ v : Matrix (F.Tup (lastTwo sort)) Unit ℂ,
      frobeniusRightAction (F.frameMul sort) (placeLast sort v) * lastPairUnits F sort =
        lastPairUnits F sort * frobeniusRightAction (F.frameMul (lastTwo sort)) v := by
    intro v
    have e := PairOpened.mul_lastPairUnits (pairOpened_frameRight (F := F) sort v)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at e
    ext i j
    have e' := congrFun (congrFun e (i, ())) (j, ())
    simpa [Matrix.kroneckerMap_apply] using e'
  refine eq_of_mul_single_col fun b => ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, lastPairUnits_mul, leftAction_mul_eq_frobRight_mul,
    frobRight_eq_rightAction, ← lastPairUnits_mul sort w, ← Matrix.mul_assoc, hR, Matrix.mul_assoc,
    ← frobRight_eq_rightAction, ← leftAction_mul_eq_frobRight_mul]

end Placed

section Right

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

variable {R hV hp P pass}

/-- A regular frame matrix with zero compression vanishes on the regular lists. -/
theorem regular_proj_eq_zero_of_cmp {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb] [DecidableEq Yb]
    {D : Matrix (F.Tup sort × Yb) (F.Tup sort × Ya) ℂ} (hD : FrameBank.Regular (R := R) D)
    (h0 : FrameBank.cmp (R := R) D = 0) :
    (F.regularProjectionOn sort ⊗ₖ (1 : Matrix Yb Yb ℂ)) * D = 0 := by
  have eb : (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ) := by rw [← mul_kronecker_mul, Matrix.one_mul]
  have ea : (R.ι ⊗ₖ (1 : Matrix Ya Ya ℂ)) * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ) := by rw [← mul_kronecker_mul, Matrix.one_mul]
  have pp : ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) =
      (R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ) := by
    rw [← mul_kronecker_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.ιᴴ, R.iso, Matrix.one_mul, Matrix.one_mul]
  rw [← R.range]
  calc ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * D
      = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * D := by rw [pp]
    _ = ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Yb Yb ℂ)) * (D * ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Ya Ya ℂ))) := by
        rw [Matrix.mul_assoc, ← hD]
    _ = (R.ι ⊗ₖ (1 : Matrix Yb Yb ℂ)) * FrameBank.cmp (R := R) D * (R.ιᴴ ⊗ₖ (1 : Matrix Ya Ya ℂ)) := by
        rw [← eb, ← ea]
        simp only [FrameBank.cmp, Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- **The reading at the last two slots commutes with the right actions of their frame** (Lemma 15.17 of the base
change: the opened `A`-actions): for a map read at the last two slots and a state `w` of their frame,
`(f ⊗ 1_∅)(1_u ⊗ R(w)) = (1_v ⊗ R(w))(f ⊗ 1_∅)`. -/
theorem PairReads.right (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    rtensorMat f Unit * ltensorMat (F.framePassage (wordCar P u) (lastTwo sort))
        (frobeniusRightAction (F.frameMul (lastTwo sort)) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ltensorMat (F.framePassage (wordCar P v) (lastTwo sort))
        (frobeniusRightAction (F.frameMul (lastTwo sort)) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) * rtensorMat f Unit := by
  obtain ⟨M, -, hpo, rM, g, hb, hg, -⟩ := h
  have hRpo := pairOpened_frameRight (F := F) sort w
  have hRreg : FrameBank.Regular (R := R)
      (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
        frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameRight_regular, Matrix.mul_one]
  have hRcmp : FrameBank.cmp (R := R)
      (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ) := by
    change R.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ) * (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) * (R.ι ⊗ₖ (1 : Matrix Unit Unit ℂ)) = _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      compress_frameRight]
  have hT : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ∈ R.refAlg :=
    frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc
  have hTη : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) * R.unitCol =
      R.ιᴴ * placeLast sort w := by
    rw [leftAction_mul_eq_frobRight_mul, frobRight_eq_rightAction,
      show frobeniusRightAction (F.compMulOf sort R.ι) R.unitCol = 1 from R.specialDaggerFrobenius.rightUnit,
      Matrix.one_mul]
  have hN : ∀ x : Word L, FrameBank.cmp (R := R) (ltensorMat (F.framePassage (wordCar P x) sort)
      (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ))) =
      rtensorMat (openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P x) sort R.ι)
        (frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w))) Unit := by
    intro x
    rw [← FrameBank.cmp_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) x) hRreg, hRcmp,
      ltensorMat_kron_unit]
    unfold openedRight
    rw [hTη, frobRight_eq_rightAction]
    rfl
  have hreg : ∀ x : Word L, FrameBank.Regular (R := R) (ltensorMat (F.framePassage (wordCar P x) sort)
      (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ))) :=
    fun x => FrameBank.regular_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) x) hRreg
  have hMreg : FrameBank.Regular (R := R) (rtensorMat M Unit) := FrameBank.regular_rtensor rM Unit
  have hbim := hb.2 _ hT
  change g * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P u) sort R.ι) _ =
    openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P v) sort R.ι) _ * g at hbim
  set Nu := ltensorMat (F.framePassage (wordCar P u) sort)
    (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ)) with hNu
  set Nv := ltensorMat (F.framePassage (wordCar P v) sort)
    (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ)) with hNv
  have hDpo := ((hRpo.ltensor (wordCar P u)).mul (hpo.rtensor Unit)).sub
    ((hpo.rtensor Unit).mul (hRpo.ltensor (wordCar P v)))
  have hDreg : FrameBank.Regular (R := R) (rtensorMat M Unit * Nu - Nv * rtensorMat M Unit) := by
    have h1 := FrameBank.regular_mul (hreg u) hMreg
    have h2 := FrameBank.regular_mul hMreg (hreg v)
    unfold FrameBank.Regular at h1 h2 ⊢
    rw [Matrix.sub_mul, Matrix.mul_sub, h1, h2]
  have hDcmp : FrameBank.cmp (R := R) (rtensorMat M Unit * Nu - Nv * rtensorMat M Unit) = 0 := by
    have e1 : FrameBank.cmp (R := R) (rtensorMat M Unit * Nu) =
        rtensorMat (g * openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P u) sort R.ι)
          (frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w))) Unit := by
      rw [← FrameBank.cmp_mul (hreg u), FrameBank.cmp_rtensor, hN u, ← hg, rtensorMat_mul]
    have e2 : FrameBank.cmp (R := R) (Nv * rtensorMat M Unit) =
        rtensorMat (openedRight (F.compMulOf sort R.ι) R.unitCol (F.compPass (wordCar P v) sort R.ι)
          (frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w)) * g) Unit := by
      rw [← FrameBank.cmp_mul hMreg, FrameBank.cmp_rtensor, hN v, ← hg, rtensorMat_mul]
    have e3 : FrameBank.cmp (R := R) (rtensorMat M Unit * Nu - Nv * rtensorMat M Unit) =
        FrameBank.cmp (R := R) (rtensorMat M Unit * Nu) - FrameBank.cmp (R := R) (Nv * rtensorMat M Unit) := by
      simp only [FrameBank.cmp, Matrix.mul_sub, Matrix.sub_mul]
    rw [e3, e1, e2, hbim, sub_self]
  exact sub_eq_zero.mp (PairOpened.eq_zero_of_regular hcard hA hDpo (regular_proj_eq_zero_of_cmp hDreg hDcmp))

/-- **The reading at the last two slots commutes with the left multiplications of their frame** (Lemma 15.17 of
the base change: the opened `A`-actions): for a map read at the last two slots and a state `w` of their frame,
`f (L(w) ⊗ 1) = (L(w) ⊗ 1) f`. The member `F_B(f)` commutes on the regular range with the left multiplication by the
placed state; contracting by the units of the slots before the last two (`frameLeft_lastPairUnits`,
`PairOpened.mul_lastPairUnits`) and counting the regular completions (`lastPairUnits_regular`) gives the equation of the
last two slots. -/
theorem PairReads.left (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    f * (frobeniusLeftAction (F.frameMul (lastTwo sort)) w ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
      (frobeniusLeftAction (F.frameMul (lastTwo sort)) w ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * f := by
  obtain ⟨M, -, hpo, rM, g, hb, hg, -⟩ := h
  have hLreg : ∀ (W : Type) [Fintype W] [DecidableEq W], FrameBank.Regular (R := R)
      (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix W W ℂ)) := by
    intro W _ _
    change frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix W W ℂ) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix W W ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix W W ℂ)) * frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ
        (1 : Matrix W W ℂ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameLeft_regular, Matrix.mul_one]
  have hLcmp : ∀ (W : Type) [Fintype W] [DecidableEq W], FrameBank.cmp (R := R)
      (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix W W ℂ)) =
      frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ⊗ₖ (1 : Matrix W W ℂ) := by
    intro W _ _
    change R.ιᴴ ⊗ₖ (1 : Matrix W W ℂ) * (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ
        (1 : Matrix W W ℂ)) * (R.ι ⊗ₖ (1 : Matrix W W ℂ)) = _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one, compress_frameLeft]
  have hT : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ∈ R.refAlg :=
    frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc
  have hbim : g * (frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * placeLast sort w) ⊗ₖ
      (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) = (frobeniusLeftAction (F.compMulOf sort R.ι)
        (R.ιᴴ * placeLast sort w) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * g := hb.1 _ hT
  have hDreg : FrameBank.Regular (R := R)
      (M * (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) -
        (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
          M) := by
    have h1 := FrameBank.regular_mul (hLreg (wordTy Y u)) rM
    have h2 := FrameBank.regular_mul rM (hLreg (wordTy Y v))
    unfold FrameBank.Regular at h1 h2 ⊢
    rw [Matrix.sub_mul, Matrix.mul_sub, h1, h2]
  have hDcmp : FrameBank.cmp (R := R)
      (M * (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) -
        (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
          M) = 0 := by
    have e3 : ∀ (X₁ X₂ : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ),
        FrameBank.cmp (R := R) (X₁ - X₂) = FrameBank.cmp (R := R) X₁ - FrameBank.cmp (R := R) X₂ := by
      intro X₁ X₂
      simp only [FrameBank.cmp, Matrix.mul_sub, Matrix.sub_mul]
    rw [e3, ← FrameBank.cmp_mul (hLreg (wordTy Y u)), ← FrameBank.cmp_mul rM, hLcmp, hLcmp, ← hg, hbim, sub_self]
  have hQ := regular_proj_eq_zero_of_cmp hDreg hDcmp
  have hcount : ∀ (W : Type) [Fintype W] [DecidableEq W],
      (lastPairUnits F sort ⊗ₖ (1 : Matrix W W ℂ))ᴴ * (F.regularProjectionOn sort ⊗ₖ (1 : Matrix W W ℂ)) *
        (lastPairUnits F sort ⊗ₖ (1 : Matrix W W ℂ)) = lastPairCount F sort • (1 : Matrix _ _ ℂ) := by
    intro W _ _
    rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul, lastPairUnits_regular, regularProjectionOn_two (F := F) (lastTwo sort) hA,
      Matrix.smul_kronecker, Matrix.one_kronecker_one]
  have hLH : ∀ (W : Type) [Fintype W] [DecidableEq W],
      (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix W W ℂ)) *
        (lastPairUnits F sort ⊗ₖ (1 : Matrix W W ℂ)) =
      (lastPairUnits F sort ⊗ₖ (1 : Matrix W W ℂ)) *
        (frobeniusLeftAction (F.frameMul (lastTwo sort)) w ⊗ₖ (1 : Matrix W W ℂ)) := by
    intro W _ _
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameLeft_lastPairUnits]
  have hMH := PairOpened.mul_lastPairUnits hpo
  have key := congrArg (fun X => (lastPairUnits F sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ * X *
    (lastPairUnits F sort ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) hQ
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_sub, Matrix.sub_mul] at key
  have k1 : (lastPairUnits F sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ *
      ((F.regularProjectionOn sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        (M * (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ
          (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)))) *
      (lastPairUnits F sort ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
      lastPairCount F sort • (f * (frobeniusLeftAction (F.frameMul (lastTwo sort)) w ⊗ₖ
        (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ))) := by
    simp only [Matrix.mul_assoc]
    rw [hLH, ← Matrix.mul_assoc M, hMH]
    simp only [← Matrix.mul_assoc]
    rw [hcount, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  have k2 : (lastPairUnits F sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ))ᴴ *
      ((F.regularProjectionOn sort ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
        ((frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) *
          M)) * (lastPairUnits F sort ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) =
      lastPairCount F sort • ((frobeniusLeftAction (F.frameMul (lastTwo sort)) w ⊗ₖ
        (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)) * f) := by
    simp only [Matrix.mul_assoc]
    rw [hMH, ← Matrix.mul_assoc (frobeniusLeftAction (F.frameMul sort) (placeLast sort w) ⊗ₖ
      (1 : Matrix (wordTy Y v) (wordTy Y v) ℂ)), hLH]
    simp only [← Matrix.mul_assoc]
    rw [hcount, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  rw [k1, k2, ← smul_sub] at key
  exact sub_eq_zero.mp ((smul_eq_zero.mp key).resolve_left (lastPairCount_ne_zero sort hcard))

/-- **The reading at the last two slots commutes with the right actions of their frame**, without the empty word:
`f (cᴴ (1 ⊗ R(w)) c) = (c'ᴴ (1 ⊗ R(w)) c') f` for the passages `c`, `c'` of the frame of the last two slots through the
two words. -/
theorem PairReads.right' (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s))
    (hA : lastTwo sort 0 ≠ lastTwo sort 1) {B : FrameBank (sort := sort) (Y := Y) P} {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    {f : Matrix (F.Tup (lastTwo sort) × wordTy Y v) (F.Tup (lastTwo sort) × wordTy Y u) ℂ}
    (h : PairReads R hV hp P pass B φ f) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    f * ((F.framePassage (wordCar P u) (lastTwo sort))ᴴ * ((1 : Matrix (wordTy Y u) (wordTy Y u) ℂ) ⊗ₖ
        frobeniusRightAction (F.frameMul (lastTwo sort)) w) * F.framePassage (wordCar P u) (lastTwo sort)) =
      ((F.framePassage (wordCar P v) (lastTwo sort))ᴴ * ((1 : Matrix (wordTy Y v) (wordTy Y v) ℂ) ⊗ₖ
        frobeniusRightAction (F.frameMul (lastTwo sort)) w) * F.framePassage (wordCar P v) (lastTwo sort)) * f := by
  have e := PairReads.right hcard hA h w
  rw [ltensorMat_kron_unit (F.framePassage (wordCar P u) (lastTwo sort)),
    ltensorMat_kron_unit (F.framePassage (wordCar P v) (lastTwo sort)), ← rtensorMat_mul, ← rtensorMat_mul] at e
  exact rtensorMat_unit_injective e

end Right

end SymPlGH.Evaluation.Odd.Fine
