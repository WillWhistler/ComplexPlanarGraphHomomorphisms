module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightFrame

/-!
# The points of the adjoined frame carried from the right by the presentation (Section 15)

Lemma 15.17 (the right K′-action on the realisation is the inverse passage of K′ through the
cell word beside the word `Y`; the representative commutes with the right action of the frame through the passage of
the frame through the carrier of `Y`), Lemma 13.19 (the right action through a passage).

* `FrameChain.rightMulM_frameMul_adjoint`: the right multiplications of the frame of the outer codes are closed under
  adjoints (they commute with the left multiplications, which are);
* `FrameChain.rightThrough`: the right action of a point of the adjoined frame through the passage of the frame
  through the cell word and the extra word, `Qᴴ (1 ⊗ R_y) Q`; it is additive, reverses products, is the identity at
  the unit and is closed under adjoints;
* `FrameChain.RightCarried`: the right action is carried by the presentation beside the extra word to an operator
  fixed by the identity of the frame word and commuting with the representative; carried points form a subalgebra, so
  carried slot points make every point carried (`rightCarried_of_slotPoints`);
* `FrameChain.adjoinedLift_comm_rightThrough`: then the lift of the representative commutes with every right action
  through the words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Matrix Kronecker

/-! ### Commuting with a lift through an intertwining -/

section IntertwineGen

variable {A H : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]

/-- **A map intertwined, with its adjoint, with operators fixed by the support commutes with the lift of a map
commuting with them**: if `L i = i X`, `Lᴴ i = i X'` with `iᴴ i = P` fixing `X`, `X'`, and `X` commutes with `G`, then
`L` commutes with `i G iᴴ`. -/
theorem comm_of_intertwine_gen (I : Matrix A H ℂ) (P X X' : Matrix H H ℂ) (L : Matrix A A ℂ) (G : Matrix H H ℂ)
    (hIP : Iᴴ * I = P) (hPX : P * X = X) (hPX' : P * X' = X') (h1 : L * I = I * X) (h2 : Lᴴ * I = I * X')
    (hG : X * G = G * X) : L * (I * G * Iᴴ) = (I * G * Iᴴ) * L := by
  have hc1 : Iᴴ * L * I = X := by rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hIP, hPX]
  have hc2 : Iᴴ * Lᴴ * I = X' := by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hIP, hPX']
  have hxx : X'ᴴ = X := by
    rw [← hc1, ← hc2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h3 : X * Iᴴ = Iᴴ * L := by
    have h := congrArg conjTranspose h2
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hxx] at h
    exact h.symm
  calc L * (I * G * Iᴴ) = I * (X * G) * Iᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1]
        simp only [Matrix.mul_assoc]
    _ = I * G * (X * Iᴴ) := by
        rw [hG]
        simp only [Matrix.mul_assoc]
    _ = (I * G * Iᴴ) * L := by
        rw [h3]
        simp only [Matrix.mul_assoc]

end IntertwineGen

namespace FrameChain

/-! ### The right multiplications of a frame -/

section FrameRight

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-- Right multiplication through `m` is additive. -/
theorem rightMulM_add {X : Type} [Fintype X] (m : Matrix X (X × X) ℂ) (v w : X → ℂ) :
    rightMulM m (v + w) = rightMulM m v + rightMulM m w := by
  ext z u
  simp only [rightMulM, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right multiplication through `m` is homogeneous. -/
theorem rightMulM_smul {X : Type} [Fintype X] (m : Matrix X (X × X) ℂ) (c : ℂ) (v : X → ℂ) :
    rightMulM m (c • v) = c • rightMulM m v := by
  ext z u
  simp only [rightMulM, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **The right multiplications of a frame multiply in the opposite order.** -/
theorem rightMulM_frameProd {N : ℕ} (s : Fin N → σ) (v w : F.Tup s → ℂ) :
    rightMulM (F.frameMul s) (F.frameProd s v w) = rightMulM (F.frameMul s) w * rightMulM (F.frameMul s) v :=
  (rightMulM_mul (F.frameMul s) (fun i a b d => F.frameMul_assoc s i a b d) w v).symm

/-- The right multiplication by the unit of a frame is the identity. -/
theorem rightMulM_frameUnit {N : ℕ} (s : Fin N → σ) : rightMulM (F.frameMul s) (F.frameUnit s) = 1 := by
  ext z w
  simp only [rightMulM, Matrix.of_apply, CodeFamily.frameUnit, mul_one]
  rw [F.frame_mul_unit s z w, Matrix.one_apply]

/-- The left and the right multiplications of a frame commute (associativity). -/
theorem leftMulM_rightMulM_comm {N : ℕ} (s : Fin N → σ) (b y : F.Tup s → ℂ) :
    leftMulM (F.frameMul s) b * rightMulM (F.frameMul s) y =
      rightMulM (F.frameMul s) y * leftMulM (F.frameMul s) b := by
  ext k' k
  simp only [Matrix.mul_apply, leftMulM, rightMulM, Matrix.of_apply]
  calc ∑ j, (∑ a, F.frameMul s k' (a, j) * b a) * (∑ t, F.frameMul s j (k, t) * y t)
      = ∑ j, ∑ a, ∑ t, F.frameMul s k' (a, j) * b a * (F.frameMul s j (k, t) * y t) :=
        Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ = ∑ a, ∑ j, ∑ t, F.frameMul s k' (a, j) * b a * (F.frameMul s j (k, t) * y t) := Finset.sum_comm
    _ = ∑ a, ∑ t, ∑ j, F.frameMul s k' (a, j) * b a * (F.frameMul s j (k, t) * y t) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ t, ∑ j, F.frameMul s k' (j, t) * y t * (F.frameMul s j (a, k) * b a) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t _ => ?_
        calc ∑ j, F.frameMul s k' (a, j) * b a * (F.frameMul s j (k, t) * y t)
            = b a * y t * ∑ j, F.frameMul s k' (a, j) * F.frameMul s j (k, t) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = b a * y t * ∑ j, F.frameMul s k' (j, t) * F.frameMul s j (a, k) := by
              rw [← F.frameMul_assoc s k' a k t]
          _ = ∑ j, F.frameMul s k' (j, t) * y t * (F.frameMul s j (a, k) * b a) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ t, ∑ a, ∑ j, F.frameMul s k' (j, t) * y t * (F.frameMul s j (a, k) * b a) := Finset.sum_comm
    _ = ∑ t, ∑ j, ∑ a, F.frameMul s k' (j, t) * y t * (F.frameMul s j (a, k) * b a) :=
        Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ = ∑ j, ∑ t, ∑ a, F.frameMul s k' (j, t) * y t * (F.frameMul s j (a, k) * b a) := Finset.sum_comm
    _ = ∑ j, (∑ t, F.frameMul s k' (j, t) * y t) * (∑ a, F.frameMul s j (a, k) * b a) :=
        (Finset.sum_congr rfl fun j _ => by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]).symm

include G M in
/-- **The right multiplications of the frame of the outer codes are closed under adjoints**: the adjoint commutes with
the left multiplications, which are closed under adjoints, so it is the right multiplication by its value at the
unit. -/
theorem rightMulM_frameMul_adjoint {N : ℕ} (s : Fin N → σ) (y : F.Tup s → ℂ) :
    ∃ y' : F.Tup s → ℂ, (rightMulM (F.frameMul s) y)ᴴ = rightMulM (F.frameMul s) y' := by
  refine ⟨(rightMulM (F.frameMul s) y)ᴴ *ᵥ F.frameUnit s, ?_⟩
  have hcomm : ∀ c, leftMulM (F.frameMul s) c * (rightMulM (F.frameMul s) y)ᴴ =
      (rightMulM (F.frameMul s) y)ᴴ * leftMulM (F.frameMul s) c := by
    intro c
    obtain ⟨c', hc'⟩ := leftMulM_frameMul_adjoint F G M s c
    have h := congrArg conjTranspose (leftMulM_rightMulM_comm F s c' y)
    rw [conjTranspose_mul, conjTranspose_mul, ← hc', conjTranspose_conjTranspose] at h
    exact h.symm
  have h1 : ∀ x, leftMulM (F.frameMul s) (fun z => if z = x then 1 else 0) *ᵥ F.frameUnit s =
      fun z => if z = x then 1 else 0 := by
    intro x
    funext k'
    simp only [Matrix.mulVec, dotProduct, leftMulM, Matrix.of_apply, CodeFamily.frameUnit, mul_one, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact F.frame_mul_unit s k' x
  have h2 : ∀ x (w : F.Tup s → ℂ), leftMulM (F.frameMul s) (fun z => if z = x then 1 else 0) *ᵥ w =
      rightMulM (F.frameMul s) w *ᵥ fun z => if z = x then 1 else 0 := by
    intro x w
    funext k'
    simp only [Matrix.mulVec, dotProduct, leftMulM, rightMulM, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have e0 : ∀ (T : Matrix (F.Tup s) (F.Tup s) ℂ) (x' x : F.Tup s),
      T x' x = (T *ᵥ fun z => if z = x then 1 else 0) x' := by
    intro T x' x
    simp [Matrix.mulVec, dotProduct]
  ext x' x
  calc (rightMulM (F.frameMul s) y)ᴴ x' x
      = ((rightMulM (F.frameMul s) y)ᴴ *ᵥ fun z => if z = x then 1 else 0) x' := e0 _ x' x
    _ = ((rightMulM (F.frameMul s) y)ᴴ *ᵥ
          (leftMulM (F.frameMul s) (fun z => if z = x then 1 else 0) *ᵥ F.frameUnit s)) x' := by rw [h1 x]
    _ = (((rightMulM (F.frameMul s) y)ᴴ * leftMulM (F.frameMul s) (fun z => if z = x then 1 else 0)) *ᵥ
          F.frameUnit s) x' := by rw [Matrix.mulVec_mulVec]
    _ = ((leftMulM (F.frameMul s) (fun z => if z = x then 1 else 0) * (rightMulM (F.frameMul s) y)ᴴ) *ᵥ
          F.frameUnit s) x' := by rw [hcomm]
    _ = (leftMulM (F.frameMul s) (fun z => if z = x then 1 else 0) *ᵥ
          ((rightMulM (F.frameMul s) y)ᴴ *ᵥ F.frameUnit s)) x' := by rw [Matrix.mulVec_mulVec]
    _ = (rightMulM (F.frameMul s) ((rightMulM (F.frameMul s) y)ᴴ *ᵥ F.frameUnit s) *ᵥ
          fun z => if z = x then 1 else 0) x' := by rw [h2]
    _ = rightMulM (F.frameMul s) ((rightMulM (F.frameMul s) y)ᴴ *ᵥ F.frameUnit s) x' x := (e0 _ x' x).symm

end FrameRight

/-! ### The points carried from the right by the presentation -/

section RightCarried

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t)) (Wl : Word L)
  (Gm : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ)

/-- **The passage of the adjoined frame through the cell word of the new points and the extra word.** -/
def cellPassY : Matrix ((Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl) ×
    F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
    (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
      (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl)) ℂ :=
  F.framePassage ((Fine.wordCar Pcar (newCellWord F G M C lw)).tensor (Fine.wordCar Pcar Wl))
    (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))

/-- **The right action of a point of the adjoined frame through the passage of the frame through the cell word and
the extra word**: the point passes the words back and multiplies from the right. -/
def rightThrough (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
      (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl))
      (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
      (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl)) ℂ :=
  (cellPassY F G M C O Pcar lw Wl)ᴴ *
    ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl)
      (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl) ℂ) ⊗ₖ
      rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y) *
    cellPassY F G M C O Pcar lw Wl

/-- The right action through the words, on the coordinates of the lift. -/
def rightFull (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    Matrix ((F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) × Fine.wordTy Yl Wl)
      ((F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) × Fine.wordTy Yl Wl) ℂ :=
  (rightThrough F G M C O Pcar lw Wl y).submatrix (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _)

/-- The passage of the cell through the word `Wl` is unitary. -/
theorem cellPassY_unitary :
    cellPassY F G M C O Pcar lw Wl * (cellPassY F G M C O Pcar lw Wl)ᴴ = 1 ∧
      (cellPassY F G M C O Pcar lw Wl)ᴴ * cellPassY F G M C O Pcar lw Wl = 1 :=
  CodeFamily.cablePass_unitary _ fun i =>
    ((Fine.wordCar Pcar (newCellWord F G M C lw)).tensor (Fine.wordCar Pcar Wl)).magic
      (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) i)

/-- The right action through the passage is additive. -/
theorem rightThrough_add (y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    rightThrough F G M C O Pcar lw Wl (y + y') =
      rightThrough F G M C O Pcar lw Wl y + rightThrough F G M C O Pcar lw Wl y' := by
  simp only [rightThrough, rightMulM_add, kronecker_add, Matrix.mul_add, Matrix.add_mul]

/-- The right action through the passage is homogeneous. -/
theorem rightThrough_smul (c : ℂ) (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    rightThrough F G M C O Pcar lw Wl (c • y) = c • rightThrough F G M C O Pcar lw Wl y := by
  simp only [rightThrough, rightMulM_smul, kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The right actions through the words multiply in the opposite order.** -/
theorem rightThrough_frameProd (y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    rightThrough F G M C O Pcar lw Wl (F.frameProd (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) y y') =
      rightThrough F G M C O Pcar lw Wl y' * rightThrough F G M C O Pcar lw Wl y := by
  have hu := (cellPassY_unitary F G M C O Pcar lw Wl).1
  have e : (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl)
      (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl) ℂ) ⊗ₖ
      (rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y' *
        rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y) =
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl)
        (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl) ℂ) ⊗ₖ
        rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y') *
      ((1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl)
        (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl) ℂ) ⊗ₖ
        rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  simp only [rightThrough]
  rw [rightMulM_frameProd, e]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cellPassY F G M C O Pcar lw Wl) (cellPassY F G M C O Pcar lw Wl)ᴴ, hu, Matrix.one_mul]

/-- The right action of the unit through the passage is the identity. -/
theorem rightThrough_unit :
    rightThrough F G M C O Pcar lw Wl (F.frameUnit (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) = 1 := by
  simp only [rightThrough]
  rw [rightMulM_frameUnit, one_kronecker_one, Matrix.mul_one]
  exact (cellPassY_unitary F G M C O Pcar lw Wl).2

/-- The full right action reverses products: the action of `y y'` is that of `y'` followed by that of `y`. -/
theorem rightFull_frameProd (y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    rightFull F G M C O Pcar lw Wl (F.frameProd (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) y y') =
      rightFull F G M C O Pcar lw Wl y' * rightFull F G M C O Pcar lw Wl y := by
  simp only [rightFull]
  rw [rightThrough_frameProd, submatrix_mul_equiv]

/-- The full right action is additive. -/
theorem rightFull_add (y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    rightFull F G M C O Pcar lw Wl (y + y') = rightFull F G M C O Pcar lw Wl y + rightFull F G M C O Pcar lw Wl y' := by
  ext i j
  simp only [rightFull, rightThrough_add, Matrix.submatrix_apply, Matrix.add_apply]

/-- The full right action is homogeneous. -/
theorem rightFull_smul (c : ℂ) (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) :
    rightFull F G M C O Pcar lw Wl (c • y) = c • rightFull F G M C O Pcar lw Wl y := by
  ext i j
  simp only [rightFull, rightThrough_smul, Matrix.submatrix_apply, Matrix.smul_apply]

/-- **A point of the adjoined frame carried from the right by the presentation**: its right action through the words
is carried by the presentation beside the extra word to an operator fixed by the identity of the frame word and
commuting with `Gm`. -/
def RightCarried (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) : Prop :=
  ∃ X : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ,
    rightFull F G M C O Pcar lw Wl y *
        (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) =
      (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) * X ∧
    (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) * X = X ∧ X * Gm = Gm * X

variable {F G M C O Pcar emb lw eI Wl Gm}

/-- Points carried from the right are closed under addition. -/
theorem RightCarried.add {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (h : RightCarried F G M C O Pcar emb lw eI Wl Gm y) (h' : RightCarried F G M C O Pcar emb lw eI Wl Gm y') :
    RightCarried F G M C O Pcar emb lw eI Wl Gm (y + y') := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  refine ⟨X + X', ?_, ?_, ?_⟩
  · rw [rightFull_add, Matrix.add_mul, h1, h1', Matrix.mul_add]
  · rw [Matrix.mul_add, h2, h2']
  · rw [Matrix.add_mul, Matrix.mul_add, h3, h3']

/-- Points carried from the right are closed under scalar multiplication. -/
theorem RightCarried.smul {y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ} (c : ℂ)
    (h : RightCarried F G M C O Pcar emb lw eI Wl Gm y) : RightCarried F G M C O Pcar emb lw eI Wl Gm (c • y) := by
  obtain ⟨X, h1, h2, h3⟩ := h
  refine ⟨c • X, ?_, ?_, ?_⟩
  · rw [rightFull_smul, Matrix.smul_mul, h1, Matrix.mul_smul]
  · rw [Matrix.mul_smul, h2]
  · rw [Matrix.smul_mul, Matrix.mul_smul, h3]

/-- Points carried from the right are closed under the product of the frame. -/
theorem RightCarried.mul {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (h : RightCarried F G M C O Pcar emb lw eI Wl Gm y) (h' : RightCarried F G M C O Pcar emb lw eI Wl Gm y') :
    RightCarried F G M C O Pcar emb lw eI Wl Gm
      (F.frameProd (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) y y') := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  refine ⟨X' * X, ?_, ?_, ?_⟩
  · rw [rightFull_frameProd, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h1', Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h2']
  · rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h3', Matrix.mul_assoc]

variable {k' : ℕ} {R'' : C.FrameResolution k'}
  {c : Matrix (Fine.wordTy Yl Wl × C.frameCode.H) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ}
  {Jp : Matrix (Fin k' × Fine.wordTy Yl Wl) (Fin k' × Fine.wordTy Yl Wl) ℂ}

/-- The unit of the adjoined frame is carried from the right, given the full power representation `Gm`. -/
theorem rightCarried_unit (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    RightCarried F G M C O Pcar emb lw eI Wl Gm
      (F.frameUnit (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) := by
  have hPP : frameDiagMat C (𝟙 _) * frameDiagMat C (𝟙 _) = frameDiagMat C (𝟙 _) := by
    show mat (𝟙 _ ≫ 𝟙 _) = _
    rw [Category.id_comp]
  refine ⟨frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ), ?_, ?_, ?_⟩
  · simp only [rightFull]
    rw [rightThrough_unit, submatrix_one_equiv, Matrix.one_mul, ← mul_kronecker_mul, Matrix.mul_one]
    exact congrArg (fun T => T ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ))
      (adjoinedPresent_wordProj F G M C O Pcar emb lw eI).symm
  · rw [← mul_kronecker_mul, hPP, Matrix.mul_one]
  · exact frameProj_comm_rep F G M C R'' hG

end RightCarried


end FrameChain

end SymPlGH.Evaluation.Odd.Codes
