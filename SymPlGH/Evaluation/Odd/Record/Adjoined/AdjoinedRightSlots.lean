module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightCarried
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightRelationsY
public import SymPlGH.Evaluation.Odd.Structure.DatumReaderHerm
public import SymPlGH.Evaluation.Odd.Structure.OpenedInverseLaws

/-!
# The points at the old slots of the adjoined frame, carried from the right (Section 15)

Lemma 15.17 (the right K′-action through the inverse passage of K′ through the cell word and the
word `Y`; the representative commutes with the right action of the frame through the passage of the frame through the
carrier of `Y`), Lemma 13.19 (the right action through a passage; a slot embedding passes the carrier).

* `rightActM_natural_col`: the right action through an inverse passage at a vector carried by a natural map is the sum
  of the right multiplications by the columns of the map beside the adjoint blocks of the passage of the strand;
* `FrobCodeFamily.Coords.framePass_conj_insert`: for the frame code, the right action through the passage of the frame
  at a vector inserted at one letter, in those terms;
* `FrameChain.rightFull_slotPoint`: the right action of a point at one slot of the adjoined frame through the cell word
  and the extra word, as the action through the cell word beside the blocks of the extra word;
* `FrameChain.rightCarried_old`: the points at the old slots are carried from the right, given that the old codes pass
  the carrier of the frame code as they pass the carrier of the extra word (`RelPassYOld`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

section Column

variable {G K Y : Type} [Fintype G] [DecidableEq G] [Fintype K] [DecidableEq K] [Fintype Y] [DecidableEq Y]

/-- **The right action through an inverse passage at a vector carried by a natural map**: if the inverse passage
`cᴴ` carries `g` to the inverse passage `πᴴ` of the strand, the action at `g ξ` is the sum over the points `e'` of the
right multiplications by the columns of `g` beside the blocks of `π` at `ξ`, adjoint. -/
theorem rightActM_natural_col (m : Matrix G (G × G) ℂ) (c : Matrix (Y × G) (G × Y) ℂ) (g : Matrix G K ℂ)
    (π : Matrix (Y × K) (K × Y) ℂ)
    (hnat : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ g) = (g ⊗ₖ (1 : Matrix Y Y ℂ)) * πᴴ) (ξ : K → ℂ) :
    rightActM m cᴴ (g *ᵥ ξ) =
      ∑ e', rightMulM m (fun s => g s e') ⊗ₖ ∑ e, ξ e • (passageBlock π e e')ᴴ := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  have hn : ∀ s e, ∑ b, star (c (q₂, b) (s, p₂)) * g b e = ∑ e', g s e' * star (π (q₂, e) (e', p₂)) := by
    intro s e
    have h := congrFun (congrFun hnat (s, p₂)) (q₂, e)
    rw [mul_one_kron_entry, kron_one_mul_entry] at h
    simpa only [conjTranspose_apply] using h
  have inner : ∀ s, ∑ b, star (c (q₂, b) (s, p₂)) * ∑ e, g b e * ξ e =
      ∑ e', g s e' * ∑ e, ξ e * star (π (q₂, e) (e', p₂)) := by
    intro s
    calc ∑ b, star (c (q₂, b) (s, p₂)) * ∑ e, g b e * ξ e
        = ∑ e, ξ e * ∑ b, star (c (q₂, b) (s, p₂)) * g b e := by
          simp only [Finset.mul_sum]
          refine Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun b _ => ?_)
          ring
      _ = ∑ e, ξ e * ∑ e', g s e' * star (π (q₂, e) (e', p₂)) := by simp only [hn]
      _ = ∑ e', g s e' * ∑ e, ξ e * star (π (q₂, e) (e', p₂)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_comm.trans (Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => ?_)
          ring
  simp only [rightActM, rightMulM, Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, conjTranspose_apply, passageBlock]
  simp only [inner]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun e' _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun s _ => ?_))
  ring

/-- A passage natural for a map, both passages unitary: the inverse passages are natural for it. -/
theorem inverse_natural_of_natural {c : Matrix (Y × G) (G × Y) ℂ} {π : Matrix (Y × K) (K × Y) ℂ} {g : Matrix G K ℂ}
    (h : MatrixPassNatural π c g) (hc : cᴴ * c = 1) (hπ : π * πᴴ = 1) :
    cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ g) = (g ⊗ₖ (1 : Matrix Y Y ℂ)) * πᴴ := by
  unfold MatrixPassNatural at h
  calc cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ g) = cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ g) * (π * πᴴ) := by rw [hπ, Matrix.mul_one]
    _ = cᴴ * (c * (g ⊗ₖ (1 : Matrix Y Y ℂ))) * πᴴ := by rw [h]; simp only [Matrix.mul_assoc]
    _ = (g ⊗ₖ (1 : Matrix Y Y ℂ)) * πᴴ := by rw [← Matrix.mul_assoc cᴴ, hc, Matrix.one_mul]

end Column

namespace FrobCodeFamily.Coords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} (C : F.Coords) {Y : Type} [Fintype Y]
  [DecidableEq Y] (V : F.Carrier Y)

/-- **The right multiplication of the frame code through the passage of the frame** is the right action through the
inverse passage. -/
theorem framePass_conj_fullMul (z : C.frameCode.H → ℂ) :
    (C.framePass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul z) * C.framePass V =
      rightActM C.fullMul (C.framePass V)ᴴ z := by
  have hu := V.cable_unitary C.frameWord
  exact (rightActM_eq_conj C.fullMul (C.framePass V) (C.framePass V)ᴴ hu.1
    (inverse_productLaw _ _ _ hu.1 hu.2
      (fun y' v x y'' y => passNatural_successive_apply (framePass_fullMul C V) y' v x y y'')) z).symm

/-- The insertion of a letter at a place of the frame word, on the points of the code of the letter. -/
def insertMat (p : Fin C.frameWord.length) (s : σ) (h : C.frameWord.get p = s) :
    Matrix C.frameCode.H (F.code s).H ℂ :=
  (mat (F.insertAt C.frameWord p s h)).submatrix id (wordOne (fun t => (F.code t).H) s).symm

/-- **The insertion at a place passes from the passage of its code to the passage of the frame.** -/
theorem framePass_insertMat (p : Fin C.frameWord.length) (s : σ) (h : C.frameWord.get p = s) :
    MatrixPassNatural (V.pass s) (C.framePass V) (C.insertMat p s h) := by
  have h' := MatrixPassNatural.submatrix_source (V.cable_natural (mat_isDiagram (F.insertAt C.frameWord p s h)))
    (wordOne (fun t => (F.code t).H) s).symm
  rw [← V.pass_eq_cable_single] at h'
  exact h'

/-- **The right action of the frame code through the passage of the frame at a vector placed at one letter**: the
right multiplications by the insertions of the points of the letter, beside the adjoint blocks of the passage of its
code. -/
theorem framePass_conj_insert (p : Fin C.frameWord.length) (s : σ) (h : C.frameWord.get p = s)
    (ξ : (F.code s).H → ℂ) :
    (C.framePass V)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM C.fullMul (C.insertMat p s h *ᵥ ξ)) * C.framePass V =
      ∑ e', rightMulM C.fullMul (fun b => C.insertMat p s h b e') ⊗ₖ
        ∑ e, ξ e • (passageBlock (V.pass s) e e')ᴴ := by
  rw [framePass_conj_fullMul]
  exact rightActM_natural_col _ _ _ _ (inverse_natural_of_natural (framePass_insertMat C V p s h)
    (V.cable_unitary C.frameWord).1 (V.laws s).coiso) ξ

end FrobCodeFamily.Coords

section Assoc

variable {ι κ A B D : Type} [Fintype ι] [Fintype κ] [Fintype A] [Fintype B] [Fintype D]

/-- A sum of Kronecker products with a sum of Kronecker products, reassociated. -/
theorem sum_kron_sum_assoc (R : ι → Matrix A A ℂ) (X : κ → ι → Matrix B B ℂ) (Z : κ → Matrix D D ℂ) :
    (∑ i, R i ⊗ₖ (∑ h, X h i ⊗ₖ Z h)ᴴ).submatrix (Equiv.prodAssoc A B D) (Equiv.prodAssoc A B D) =
      ∑ h, (∑ i, R i ⊗ₖ (X h i)ᴴ) ⊗ₖ (Z h)ᴴ := by
  ext ⟨⟨a, b⟩, d⟩ ⟨⟨a', b'⟩, d'⟩
  simp only [submatrix_apply, Equiv.prodAssoc_apply, Matrix.sum_apply, kroneckerMap_apply, conjTranspose_apply,
    star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun i _ => ?_)
  ring

end Assoc

namespace FrameChain

section RightOld

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t)) (Wl : Word L)

/-- **The right action of a point at one slot through the cell word and the extra word**, on the coordinates of the
lift: the action through the cell word at the points of the slot, beside the adjoint blocks of the code of the slot
passing the extra word. -/
theorem rightFull_slotPoint (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2))
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    rightFull F G M C O Pcar lw Wl (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) =
      ∑ h, (∑ a', rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
          (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a') ⊗ₖ
          (passageBlock ((Fine.wordCar Pcar (newCellWord F G M C lw)).pass
            (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) h a')ᴴ) ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar Wl).pass (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
          a h)ᴴ := by
  rw [rightFull, rightThrough, cellPassY, framePassage_conj_rightMulM, rightActM_slotPoint]
  rw [← sum_kron_sum_assoc]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [← passageBlock_successiveCarrierPassage]
  rfl

variable {k' : ℕ} {R'' : C.FrameResolution k'} {V : (F.toFrob.sum G M).Carrier (Fine.wordTy Yl Wl)}
  {Jp : Matrix (Fin k' × Fine.wordTy Yl Wl) (Fin k' × Fine.wordTy Yl Wl) ℂ}
  {Gm : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ}

/-- **The points at the old slots of the adjoined frame are carried from the right** (Lemma 15.17, right half, old
slots): through the cell word by the presentation (`presentFrame_rightMul_old`), through the extra word by the old
codes passing its carrier as in the cable of the adjoined frame; the carried operator is the right action of the frame
code through the passage of the frame at the point at the place of the slot, after the identity of the frame word. -/
theorem rightCarried_old (hm : RelMixOpened F G M Pcar emb lw eI)
    (hG : Record.FullPowerRep C.fullMul (C.framePass V) R''.ι Jp Gm) (hY : RelPassYOld F G M Pcar Wl V)
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : (k : ℕ) < O.n + 2)
    (hku : (k : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    RightCarried F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI Wl Gm
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) := by
  have hZ : (∑ h, (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
        (pointInd (oldPoint F G M _ h)) ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar Wl).pass (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
          a h)ᴴ : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ) =
      (C.framePass V)ᴴ * ((1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ) ⊗ₖ rightMulM C.fullMul
        (C.insertMat ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw *ᵥ pointInd (oldPoint F G M _ a))) *
        C.framePass V * (frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) := by
    rw [Coords.framePass_conj_insert, Matrix.sum_mul]
    refine Fintype.sum_equiv (oldPoint F G M _) _ _ fun h => ?_
    rw [← mul_kronecker_mul, Matrix.mul_one]
    have hv : (fun b => ∑ e, mat ((F.toFrob.sum G M).insertAt C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _
        hfw) b ((wordHeadEquiv _ _ []).symm (e, ())) * pointInd (oldPoint F G M _ h) e) =
        fun b => C.insertMat ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw b (oldPoint F G M _ h) := by
      funext b
      simp only [pointInd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    have hb : (∑ e, pointInd (oldPoint F G M _ a) e •
        (passageBlock (V.pass (Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))) e
          (oldPoint F G M _ h))ᴴ) =
        (passageBlock ((Fine.wordCar Pcar Wl).pass (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
          a h)ᴴ := by
      simp only [pointInd, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hY]
      rfl
    rw [(F.toFrob.sum G M).placeMulR_eq_rightMulM, hv, hb]
    rfl
  refine ⟨∑ h, (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
        (pointInd (oldPoint F G M _ h)) ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar Wl).pass (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
          a h)ᴴ, ?_, ?_, ?_⟩
  · rw [rightFull_slotPoint, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine ((mul_kronecker_mul _ _ _ _).symm.trans ?_).trans (mul_kronecker_mul _ _ _ _)
    rw [Matrix.mul_one, Matrix.one_mul]
    exact congrArg (fun T => T ⊗ₖ _) (presentFrame_rightMul_old F G M C O Pcar emb lw eI hm k hk hku hfw h)
  · rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    refine (mul_kronecker_mul _ _ _ _).symm.trans ?_
    rw [Matrix.one_mul]
    exact congrArg (fun T => T ⊗ₖ _) ((F.toFrob.sum G M).wordProj_mul_placeMulR _ _ _ _ _)
  · rw [hZ, Matrix.mul_assoc, frameProj_comm_rep F G M C R'' hG, ← Matrix.mul_assoc, hG.right,
      Matrix.mul_assoc]

end RightOld

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
