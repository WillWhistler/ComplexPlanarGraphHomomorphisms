module

public import SymPlGH.Evaluation.Odd.Fine.FrameCentralUnits
public import SymPlGH.Evaluation.Odd.Fine.FrameBaseChange
public import SymPlGH.Evaluation.Frames.FrameHeadConst

/-!
# Central units at the last pair of slots over the opened members Lemma 15.16, Lemma 15.17; Section 13

Lemma 15.16 (the point projections `z_c = z^L_l z^R_r`; the positions are actual),
Lemma 15.17 (in the proof, the realisation `F_B(U X)` of a lift at a pair of slots), Section 13 (the
multiplication by the indicator of a pattern is a central orthogonal projection even in the original algebra),
Lemma 13.19 (opened points).

The right multiplication `R(w) = m (1 ⊗ w)` of the frame by a state `w` commutes with the regular projection
(`frameRight_regular`), and its compression is the right multiplication of the reference by the compressed state
(`compress_frameRight`). For a state of the last two slots placed on the frame (`placeLast`, constant in the other
slots), the right multiplication is opened by the slots before the last two (`pairOpened_frameRight`): in the frame
product the second factor passes the first one only through its units at those slots, which every crossing fixes
(`headCross_rowSum`). So a central element of the reference given by such a state is the compression of a member
opened by the slots before the last two, and its central unit is actual over the opened members
(`pairOpenedAct_centralUnit`), when its left and right multiplications agree.

The literal slot columns of the last two slots are placed states (`slotColumn_last_eq_placeLast`,
`slotColumn_castSucc_eq_placeLast`, through `lastPart_last`, `lastPart_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces
open scoped Kronecker

/-- Placing a unit after the input commutes a map on the input to the first factor. -/
theorem insertRightUnit_mul_right {X : Type} [Fintype X] [DecidableEq X] (a : Matrix X Unit ℂ) (B : Matrix X X ℂ) :
    insertRightUnit a * B = (B ⊗ₖ (1 : Matrix X X ℂ)) * insertRightUnit a := by
  ext ⟨x, y⟩ z
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- A map on the inserted state is a map on the second factor. -/
theorem insertRightUnit_mul_state {Y : Type} [Fintype Y] [DecidableEq Y] (P : Matrix Y Y ℂ) (a : Matrix Y Unit ℂ) :
    insertRightUnit (P * a) = ((1 : Matrix Y Y ℂ) ⊗ₖ P) * insertRightUnit a := by
  ext ⟨x, y⟩ z
  simp [insertRightUnit, Matrix.mul_apply, kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k)

/-- **The right multiplication of the frame by a state commutes with the regular projection** (Section 13: the regular
projection is central for the frame product). -/
theorem frameRight_regular (w : Matrix (F.Tup sort) Unit ℂ) :
    frobeniusRightAction (F.frameMul sort) w * (R.ι * R.ιᴴ) =
      R.ι * R.ιᴴ * frobeniusRightAction (F.frameMul sort) w := by
  unfold frobeniusRightAction
  rw [Matrix.mul_assoc, insertRightUnit_mul_right, ← Matrix.mul_assoc, R.frameMul_regular_left, Matrix.mul_assoc]

/-- **The compression of the right multiplication by a state** is the right multiplication of the reference by the
compressed state: `ιᴴ R(w) ι = R(ιᴴ w)`. -/
theorem compress_frameRight (w : Matrix (F.Tup sort) Unit ℂ) :
    R.ιᴴ * frobeniusRightAction (F.frameMul sort) w * R.ι =
      frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * w) := by
  unfold frobeniusRightAction
  have hreg : R.ιᴴ * (R.ι * R.ιᴴ) = R.ιᴴ := by rw [← Matrix.mul_assoc, R.iso, Matrix.one_mul]
  calc R.ιᴴ * (F.frameMul sort * insertRightUnit w) * R.ι
      = R.ιᴴ * (R.ι * R.ιᴴ) * F.frameMul sort * insertRightUnit w * R.ι := by
        rw [hreg]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * (F.frameMul sort * ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (R.ι * R.ιᴴ))) *
          insertRightUnit w * R.ι := by
        rw [R.frameMul_regular_right]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * F.frameMul sort * (insertRightUnit (R.ι * (R.ιᴴ * w)) * R.ι) := by
        rw [← Matrix.mul_assoc R.ι, insertRightUnit_mul_state]; simp only [Matrix.mul_assoc]
    _ = R.ιᴴ * F.frameMul sort * (R.ι ⊗ₖ R.ι) * insertRightUnit (R.ιᴴ * w) := by
        rw [← kron_self_mul_insertRightUnit]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [R.compMulOf_eq]

end Frame

section Placed

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}

/-- **The points of the last two slots** of a tuple. -/
def lastPart : {n : ℕ} → (sort : Fin (n + 2) → σ) → F.Tup sort → F.Tup (lastTwo sort)
  | 0, _, τ => τ
  | n + 1, sort, τ => lastPart (n := n) (slotTail sort) (Fin.tail τ)

/-- **A state of the last two slots placed on the frame**, constant in the slots before them. -/
def placeLast {n : ℕ} (sort : Fin (n + 2) → σ) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ) :
    Matrix (F.Tup sort) Unit ℂ :=
  Matrix.of fun τ u => w (lastPart sort τ) u

/-- The first of the last two points of a tuple is its point at the slot `n`. -/
theorem lastPart_zero : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (τ : F.Tup sort),
    (⟨lastTwo sort 0, lastPart sort τ 0⟩ : F.Pt) =
      ⟨sort (Fin.castSucc (Fin.last n)), τ (Fin.castSucc (Fin.last n))⟩
  | 0, _, _ => rfl
  | n + 1, sort, τ => lastPart_zero (n := n) (slotTail sort) (Fin.tail τ)

/-- The second of the last two points of a tuple is its point at the last slot. -/
theorem lastPart_last : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (τ : F.Tup sort),
    (⟨lastTwo sort 1, lastPart sort τ 1⟩ : F.Pt) = ⟨sort (Fin.last (n + 1)), τ (Fin.last (n + 1))⟩
  | 0, _, _ => rfl
  | n + 1, sort, τ => lastPart_last (n := n) (slotTail sort) (Fin.tail τ)

/-- **The literal slot column of the last slot is a placed state.** -/
theorem slotColumn_last_eq_placeLast {n : ℕ} (sort : Fin (n + 2) → σ) (s : σ) (x : F.X s) :
    (F.slotColumn sort (Fin.last (n + 1)) s).submatrix id (fun _ : Unit => x) =
      placeLast sort ((F.slotColumn (lastTwo sort) 1 s).submatrix id (fun _ : Unit => x)) := by
  ext τ u
  simp only [Matrix.submatrix_apply, placeLast, Matrix.of_apply, CodeFamily.slotColumn, id]
  rw [lastPart_last sort τ]

/-- **The literal slot column of the slot `n` is a placed state.** -/
theorem slotColumn_castSucc_eq_placeLast {n : ℕ} (sort : Fin (n + 2) → σ) (s : σ) (x : F.X s) :
    (F.slotColumn sort (Fin.castSucc (Fin.last n)) s).submatrix id (fun _ : Unit => x) =
      placeLast sort ((F.slotColumn (lastTwo sort) 0 s).submatrix id (fun _ : Unit => x)) := by
  ext τ u
  simp only [Matrix.submatrix_apply, placeLast, Matrix.of_apply, CodeFamily.slotColumn, id]
  rw [lastPart_zero sort τ]

/-- **The right multiplication by a state constant in the first slot is opened by the first slot** (Section 13: the
second factor passes the first slot only through its unit, which every crossing fixes). -/
theorem firstOpened_frameRight {n : ℕ} (sort : Fin (n + 1) → σ) (v : Matrix (F.Tup (slotTail sort)) Unit ℂ) :
    FirstOpened sort
      (frobeniusRightAction (F.frameMul sort) (Matrix.of fun τ u => v (Fin.tail τ) u) ⊗ₖ (1 : Matrix Unit Unit ℂ))
      (frobeniusRightAction (F.frameMul (slotTail sort)) v ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
  intro x ρ y x' ρ' y'
  simp only [Matrix.kroneckerMap_apply, frobeniusRightAction_apply, Matrix.of_apply]
  rw [F.sum_tup_succ sort]
  simp only [frameMul_succ, Fin.cons_zero, Fin.tail_cons]
  by_cases hx : x = x'
  · subst hx
    simp only [ite_true]
    congr 1
    calc ∑ k₀ : F.X (sort 0), ∑ k' : F.Tup (fun i : Fin n => sort i.succ),
          (∑ a : F.Tup (fun i : Fin n => sort i.succ), F.headCross sort a ρ' x k₀ *
            F.frameMul (fun i : Fin n => sort i.succ) ρ (a, k')) * v k' ()
        = ∑ k' : F.Tup (fun i : Fin n => sort i.succ), ∑ a : F.Tup (fun i : Fin n => sort i.succ),
            (∑ k₀ : F.X (sort 0), F.headCross sort a ρ' x k₀) *
              (F.frameMul (fun i : Fin n => sort i.succ) ρ (a, k') * v k' ()) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k₀ _ => by ring
      _ = ∑ k' : F.Tup (fun i : Fin n => sort i.succ),
            F.frameMul (fun i : Fin n => sort i.succ) ρ (ρ', k') * v k' () := by
          refine Finset.sum_congr rfl fun k' _ => ?_
          simp only [F.headCross_rowSum sort, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true]
  · have hx' : ¬ x' = x := fun h => hx h.symm
    simp [hx, hx']

/-- **The right multiplication by a placed state is opened by the slots before the last two** (Lemma 15.17 of the
base change). -/
theorem pairOpened_frameRight : ∀ {n : ℕ} (sort : Fin (n + 2) → σ) (w : Matrix (F.Tup (lastTwo sort)) Unit ℂ),
    PairOpened sort (frobeniusRightAction (F.frameMul sort) (placeLast sort w) ⊗ₖ (1 : Matrix Unit Unit ℂ))
      (frobeniusRightAction (F.frameMul (lastTwo sort)) w ⊗ₖ (1 : Matrix Unit Unit ℂ))
  | 0, _, _ => rfl
  | _ + 1, sort, w => ⟨_, firstOpened_frameRight sort (placeLast (slotTail sort) w),
      pairOpened_frameRight (slotTail sort) w⟩

end Placed

section Actual

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **A central unit given by a member right multiplication opened by the slots before the last two is actual over
the opened members** Lemma 15.16, Lemma 15.17, Section 13: if `R(w) ⊗ 1` is a member of the frame
bank at the empty word,
opened by the slots before the last two, and the compressed element `z = ιᴴ w` has central left multiplication equal
to its right multiplication, the central unit of the corner image of `L(z)` is actual over the opened members. -/
theorem pairOpenedAct_centralUnit (B : FrameBank (sort := sort) (Y := Y) P) (w : Matrix (F.Tup sort) Unit ℂ)
    (mem : (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) ∈ B.mem .empty .empty)
    (hopen : ∃ f, PairOpened sort (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) f)
    (central : ∀ A ∈ R.refAlg, frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) * A =
      A * frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w))
    (hLR : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) =
      frobeniusRightAction (F.compMulOf sort R.ι) (R.ιᴴ * w))
    (c : cornerAlg hV) (hc : ∀ a, c * a = a * c)
    (hcz : (c : Matrix (Fin r) (Fin r) ℂ) = Vᴴ * frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) * V) :
    (InducedCategory.homMk (BimCat.centralUnit c hc) :
        @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ .empty .empty) ∈
      (pairOpenedAct R hV hp P pass B).actual := by
  have hz : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ∈ R.refAlg :=
    frobeniusLeftAction_intertwines _ _ R.specialDaggerFrobenius.assoc
  have hreg : FrameBank.Regular (R := R) (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ) *
        ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) =
      ((R.ι * R.ιᴴ) ⊗ₖ (1 : Matrix Unit Unit ℂ)) * frobeniusRightAction (F.frameMul sort) w ⊗ₖ
        (1 : Matrix Unit Unit ℂ)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, frameRight_regular, Matrix.mul_one]
  have hcmp : frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ⊗ₖ (1 : Matrix Unit Unit ℂ) =
      FrameBank.cmp (R := R) (frobeniusRightAction (F.frameMul sort) w ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    change _ = R.ιᴴ ⊗ₖ (1 : Matrix Unit Unit ℂ) * (frobeniusRightAction (F.frameMul sort) w ⊗ₖ
        (1 : Matrix Unit Unit ℂ)) * (R.ι ⊗ₖ (1 : Matrix Unit Unit ℂ))
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      compress_frameRight, hLR]
  exact ⟨frobeniusLeftAction (F.compMulOf sort R.ι) (R.ιᴴ * w) ⊗ₖ (1 : Matrix Unit Unit ℂ),
    ⟨OpenedCarrierData.isBimMat_left _ hz central, _, ⟨mem, hopen⟩, hreg, hcmp⟩,
    wordTransport_centralUnit R hV hp P pass c hc hz central hcz⟩

end Actual

end SymPlGH.Evaluation.Odd.Fine
