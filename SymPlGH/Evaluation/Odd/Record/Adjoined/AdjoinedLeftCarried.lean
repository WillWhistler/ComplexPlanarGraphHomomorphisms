module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Odd.Record.FrameSlotPoints

/-!
# The lift commutes with the left multiplications carried by the presentation (Section 15)

Lemma 15.17 and Section 13 (the frame of a
family of codes is the slotwise product of its old word, a special dagger Frobenius algebra).

Let `i` be the presentation of the frame code over the adjoined frame `K′` (`FrameChain.presentFrame`) and `Gm` a
full-power representative beside `Y`.

* `comm_of_intertwine`: an operator `L` with `L i = i Lx` and `Lᴴ i = i Lx'`, where `iᴴ i = P` fixes `Lx`, `Lx'` and
  `Lx ⊗ 1` commutes with `Gm`, commutes beside `Y` with the lift `(i ⊗ 1) Gm (i ⊗ 1)ᴴ`;
* `FrameChain.leftMulM_frameMul_adjoint`: the left multiplications of the frame of the outer codes are closed under
  adjoints (the frame is the slotwise product of the old word, `FrameChain.frameMul_eq_wordMul`);
* `FrameChain.PresentCarried`: an element of `K′` whose left multiplication beside the cell word is carried by `i` to
  an operator of the frame code fixed by its identity and commuting with `Gm`; carried elements are closed under sums,
  scalars and the frame product and contain the unit, so the points at single slots carrying is enough
  (`FrameChain.presentCarried_of_slotPoints`);
* `FrameChain.adjoinedLift_comm_of_carried`: when every element is carried, the lift commutes with every left
  multiplication of `K′` beside the cell word and `Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-! ### Commuting with a lift through an intertwining -/

section Intertwine

variable {A H Y : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Fintype Y] [DecidableEq Y]

/-- **A map intertwined with operators fixed by the support commutes with the lift of a map commuting with them.** If
`L` is carried by `i` to `Lx` and `Lᴴ` to `Lx'`, with `iᴴ i = P` fixing both, then `L ⊗ 1` commutes with
`(i ⊗ 1) G (i ⊗ 1)ᴴ` when `G` commutes with `Lx ⊗ 1`. -/
theorem comm_of_intertwine (i : Matrix A H ℂ) (P Lx Lx' : Matrix H H ℂ) (L : Matrix A A ℂ)
    (G : Matrix (H × Y) (H × Y) ℂ) (hiP : iᴴ * i = P) (hPx : P * Lx = Lx) (hPx' : P * Lx' = Lx')
    (h1 : L * i = i * Lx) (h2 : Lᴴ * i = i * Lx')
    (hG : (Lx ⊗ₖ (1 : Matrix Y Y ℂ)) * G = G * (Lx ⊗ₖ (1 : Matrix Y Y ℂ))) :
    (L ⊗ₖ (1 : Matrix Y Y ℂ)) * ((i ⊗ₖ (1 : Matrix Y Y ℂ)) * G * (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) =
      ((i ⊗ₖ (1 : Matrix Y Y ℂ)) * G * (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) * (L ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  have hc1 : iᴴ * L * i = Lx := by rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, hiP, hPx]
  have hc2 : iᴴ * Lᴴ * i = Lx' := by rw [Matrix.mul_assoc, h2, ← Matrix.mul_assoc, hiP, hPx']
  have hxx : Lx'ᴴ = Lx := by
    rw [← hc1, ← hc2, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_conjTranspose, Matrix.mul_assoc]
  have h3 : Lx * iᴴ = iᴴ * L := by
    have h := congrArg conjTranspose h2
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hxx] at h
    exact h.symm
  have k1 : (L ⊗ₖ (1 : Matrix Y Y ℂ)) * (i ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (i ⊗ₖ (1 : Matrix Y Y ℂ)) * (Lx ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, h1]
  have k3 : (Lx ⊗ₖ (1 : Matrix Y Y ℂ)) * (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ =
      (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ * (L ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, h3]
  calc (L ⊗ₖ (1 : Matrix Y Y ℂ)) * ((i ⊗ₖ (1 : Matrix Y Y ℂ)) * G * (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ)
      = (i ⊗ₖ (1 : Matrix Y Y ℂ)) * ((Lx ⊗ₖ (1 : Matrix Y Y ℂ)) * G) * (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, k1]; simp only [Matrix.mul_assoc]
    _ = (i ⊗ₖ (1 : Matrix Y Y ℂ)) * G * ((Lx ⊗ₖ (1 : Matrix Y Y ℂ)) * (i ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ) := by
        rw [hG]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [k3]; simp only [Matrix.mul_assoc]

end Intertwine

namespace FrameChain

/-! ### The frame of the outer codes as the slotwise product of the old word -/

section OldFrame

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-- **The frame product of the outer codes is the slotwise product of the old word**, read on the tuples. -/
theorem frameMul_eq_wordMul {N : ℕ} (s : Fin N → σ) :
    F.frameMul s = (wordPairMul (mat ((F.toFrob.sum G M).wordMul (oldWord τ s)))).submatrix
      (tupWord F G M s).symm (Prod.map (tupWord F G M s).symm (tupWord F G M s).symm) := by
  ext z ⟨x, y⟩
  rw [← mat_wordMul F G M s z x y]
  rfl

/-- **The left multiplication of the frame of the outer codes is the left action of the slotwise product of the old
word**, read on the tuples. -/
theorem leftMulM_frameMul {N : ℕ} (s : Fin N → σ) (y : F.Tup s → ℂ) :
    leftMulM (F.frameMul s) y = (frobeniusLeftAction (wordPairMul (mat ((F.toFrob.sum G M).wordMul (oldWord τ s))))
      (Matrix.of fun b (_ : Unit) => y (tupWord F G M s b))).submatrix
      (tupWord F G M s).symm (tupWord F G M s).symm := by
  ext z w
  rw [Matrix.submatrix_apply, frobeniusLeftAction_apply, frameMul_eq_wordMul F G M s]
  simp only [leftMulM, Matrix.of_apply, Matrix.submatrix_apply, Prod.map]
  rw [← (tupWord F G M s).symm.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.apply_symm_apply]

/-- The laws of the slotwise product of an old word, at the identity. -/
theorem oldWord_laws {N : ℕ} (s : Fin N → σ) :
    SpecialDaggerFrobeniusMatrix (wordPairMul (mat ((F.toFrob.sum G M).wordMul (oldWord τ s))))
      (mat ((F.toFrob.sum G M).wordUnit (oldWord τ s))) 1 := by
  have laws := ((F.toFrob.sum G M).fullFrob (oldWord τ s)).word_frob.toFrobCode.frob
  have hP : ((F.toFrob.sum G M).fullFrob (oldWord τ s)).word_frob.toFrobCode.P = 1 := wordProj_oldWord F G M s
  rw [hP] at laws
  exact laws

include G M in
/-- **The left multiplications of the frame of the outer codes are closed under adjoints.** -/
theorem leftMulM_frameMul_adjoint {N : ℕ} (s : Fin N → σ) (y : F.Tup s → ℂ) :
    ∃ y' : F.Tup s → ℂ, (leftMulM (F.frameMul s) y)ᴴ = leftMulM (F.frameMul s) y' := by
  set a : Matrix ((F.toFrob.sum G M).word (oldWord τ s)) Unit ℂ :=
    Matrix.of fun b (_ : Unit) => y (tupWord F G M s b) with ha
  refine ⟨fun z => ((frobeniusLeftAction (wordPairMul (mat ((F.toFrob.sum G M).wordMul (oldWord τ s)))) a)ᴴ *
    mat ((F.toFrob.sum G M).wordUnit (oldWord τ s))) ((tupWord F G M s).symm z) (), ?_⟩
  rw [leftMulM_frameMul F G M s, leftMulM_frameMul F G M s, conjTranspose_submatrix,
    ← leftAction_pointAdjoint (oldWord_laws F G M s) a]
  congr 2
  ext b u
  cases u
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  exact (congrFun (congrFun (leftAction_unit_right (oldWord_laws F G M s) _) b) ()).symm

end OldFrame

/-! ### The elements carried by the presentation -/

section Carried

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y] (Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ)

/-- **An element of the adjoined frame carried by the presentation**: its left multiplication beside the cell word is
carried by the presentation `i` to an operator of the frame code fixed by the identity of the frame word and
commuting with `Gm` beside `Y`. -/
def PresentCarried (y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ) : Prop :=
  ∃ X : Matrix C.frameCode.H C.frameCode.H ℂ,
    (leftMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) y ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        presentFrame F G M C O Pcar emb lw eI = presentFrame F G M C O Pcar emb lw eI * X ∧
      frameDiagMat C (𝟙 _) * X = X ∧ (X ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm = Gm * (X ⊗ₖ (1 : Matrix Y Y ℂ))

variable {F G M C O Pcar emb lw eI Gm}

/-- Carried points are closed under addition. -/
theorem PresentCarried.add {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (h : PresentCarried F G M C O Pcar emb lw eI Gm y) (h' : PresentCarried F G M C O Pcar emb lw eI Gm y') :
    PresentCarried F G M C O Pcar emb lw eI Gm (y + y') := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  refine ⟨X + X', ?_, ?_, ?_⟩
  · rw [leftMulM_add, add_kronecker, Matrix.add_mul, h1, h1', Matrix.mul_add]
  · rw [Matrix.mul_add, h2, h2']
  · rw [add_kronecker, Matrix.add_mul, Matrix.mul_add, h3, h3']

/-- Carried points are closed under scalar multiplication. -/
theorem PresentCarried.smul {y : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ} (c : ℂ)
    (h : PresentCarried F G M C O Pcar emb lw eI Gm y) : PresentCarried F G M C O Pcar emb lw eI Gm (c • y) := by
  obtain ⟨X, h1, h2, h3⟩ := h
  refine ⟨c • X, ?_, ?_, ?_⟩
  · rw [leftMulM_smul, smul_kronecker, Matrix.smul_mul, h1, Matrix.mul_smul]
  · rw [Matrix.mul_smul, h2]
  · rw [smul_kronecker, Matrix.smul_mul, Matrix.mul_smul, h3]

/-- Carried points are closed under the product of the frame. -/
theorem PresentCarried.mul {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (h : PresentCarried F G M C O Pcar emb lw eI Gm y) (h' : PresentCarried F G M C O Pcar emb lw eI Gm y') :
    PresentCarried F G M C O Pcar emb lw eI Gm
      (F.frameProd (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) y y') := by
  obtain ⟨X, h1, h2, h3⟩ := h
  obtain ⟨X', h1', h2', h3'⟩ := h'
  refine ⟨X * X', ?_, ?_, ?_⟩
  · rw [leftMulM_frameProd, ← Matrix.one_mul (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw))
        (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ), mul_kronecker_mul, Matrix.mul_assoc, h1', ← Matrix.mul_assoc,
      h1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, h2]
  · rw [← Matrix.one_mul (1 : Matrix Y Y ℂ), mul_kronecker_mul, Matrix.mul_assoc, h3', ← Matrix.mul_assoc, h3,
      Matrix.mul_assoc]

variable {k' : ℕ} {R'' : C.FrameResolution k'} {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ}
  {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ}

/-- The unit of the adjoined frame is carried by the presentation, given the full power representation `Gm`. -/
theorem presentCarried_unit (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) :
    PresentCarried F G M C O Pcar emb lw eI Gm
      (F.frameUnit (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) := by
  refine ⟨frameDiagMat C (𝟙 _), ?_, ?_, frameProj_comm_rep F G M C R'' hG⟩
  · rw [leftMulM_frameUnit, one_kronecker_one, Matrix.one_mul]
    exact (adjoinedPresent_wordProj F G M C O Pcar emb lw eI).symm
  · show mat (𝟙 _ ≫ 𝟙 _) = _
    rw [Category.id_comp]

end Carried

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
