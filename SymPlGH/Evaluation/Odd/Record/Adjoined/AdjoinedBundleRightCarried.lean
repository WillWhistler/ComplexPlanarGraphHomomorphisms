module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightCarried
public import SymPlGH.Evaluation.Odd.Structure.OuterAdjoinedTailRight
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairs
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedTailInduction

/-!
# The lift commutes with the right actions of the elements independent of the pairs of the single copies
(Section 15)

See Section 15.

For `p = pB + pD` pairs and an element `adjoinedTailConst v` of the frame independent of the last `pD` pairs:

* `rightThrough_adjoinedTailConst`: its right action through the words is the right action of `v` through the
  passage of the frame with the first pairs through the carrier `Q` of the labels of the last pairs and the words
  (`rightActM_adjoinedTailConst`), for any carrier `Q` passed by the crossings with its codes;
* `rightThrough_adjoinedTailConst_adjoint`: **the adjoint of its right action through the words is the right action of
  another element independent of the last pairs**;
* `PairRightCarriedOn`, `rightCarried_pair_on`, `rightCarried_adjoinedTailConst`: with the functions of the pairs acting
  from the right through the presentation only at the codes satisfying `B` (the bundle codes), the elements
  independent of the other pairs are carried from the right (`adjoinedTail_induction`);
* `adjoinedLift_comm_rightThrough_bundle`: **the lift commutes with their right actions through the words**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
open scoped Matrix Kronecker

namespace FrameChain

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  (lw : τ → Word L) (Wl : Word L)

/-- **The right action through the words of an element independent of the last pairs** is the right action of the
element of the frame with the first pairs through the passage of that frame through `Q` and the words. -/
theorem rightThrough_adjoinedTailConst {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    {Z : Type} [Fintype Z] [DecidableEq Z] (Q : F.Carrier Z) (ε : Z ≃ F.Tup (pairSorts pD))
    (hQ : ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (pairSorts pD j) r) (ε C) (ε A) x' x)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O hp v) =
      ((F.framePassage (Q.tensor ((Fine.wordCar Pcar (newCellWord F G M C lw)).tensor (Fine.wordCar Pcar Wl)))
          (adjoinedSort F O pB))ᴴ *
        ((1 : Matrix (Z × (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl))
          (Z × (Fine.wordTy Yl (newCellWord F G M C lw) × Fine.wordTy Yl Wl)) ℂ) ⊗ₖ
          rightMulM (F.frameMul (adjoinedSort F O pB)) v) *
        F.framePassage (Q.tensor ((Fine.wordCar Pcar (newCellWord F G M C lw)).tensor (Fine.wordCar Pcar Wl)))
          (adjoinedSort F O pB)).submatrix
        (fun q => ((adjoinedSplit F O hp q.1).1, (ε.symm (adjoinedSplit F O hp q.1).2, q.2)))
        (fun q => ((adjoinedSplit F O hp q.1).1, (ε.symm (adjoinedSplit F O hp q.1).2, q.2))) := by
  unfold rightThrough cellPassY
  rw [framePassage_conj_rightMulM, framePassage_conj_rightMulM]
  exact rightActM_adjoinedTailConst F O hp _ Q ε hQ v

/-- **The adjoint of the right action through the words of an element independent of the last pairs is the right
action of an element independent of the last pairs**, for any carrier `Q` of the labels of the last pairs passed by
the crossings with its codes (the adjoint of a right multiplication of the frame with the first pairs is a right
multiplication, `rightMulM_frameMul_adjoint`). -/
theorem rightThrough_adjoinedTailConst_adjoint {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    {Z : Type} [Fintype Z] [DecidableEq Z] (Q : F.Carrier Z) (ε : Z ≃ F.Tup (pairSorts pD))
    (hQ : ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (pairSorts pD j) r) (ε C) (ε A) x' x)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    ∃ v' : F.Tup (adjoinedSort F O pB) → ℂ,
      (rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O hp v))ᴴ =
        rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O hp v') := by
  obtain ⟨v', hv'⟩ := rightMulM_frameMul_adjoint F G M (adjoinedSort F O pB) v
  refine ⟨v', ?_⟩
  rw [rightThrough_adjoinedTailConst F G M C O Pcar lw Wl hp Q ε hQ v,
    rightThrough_adjoinedTailConst F G M C O Pcar lw Wl hp Q ε hQ v', conjTranspose_submatrix]
  refine congrArg (fun N => Matrix.submatrix N _ _) ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_kronecker,
    conjTranspose_one, hv', Matrix.mul_assoc]

variable {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (Gm : Matrix (C.frameCode.H × Fine.wordTy Yl Wl) (C.frameCode.H × Fine.wordTy Yl Wl) ℂ)

/-- **The lift commutes with the right action of an element carried from the right whose adjoint action is that of
an element carried from the right.** -/
theorem adjoinedLift_comm_rightFull_of (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (hy' : (rightThrough F G M C O Pcar lw Wl y)ᴴ = rightThrough F G M C O Pcar lw Wl y')
    (hc : RightCarried F G M C O Pcar emb lw eI Wl Gm y) (hc' : RightCarried F G M C O Pcar emb lw eI Wl Gm y') :
    rightFull F G M C O Pcar lw Wl y * adjoinedLift F G M C O Pcar emb lw eI Gm =
      adjoinedLift F G M C O Pcar emb lw eI Gm * rightFull F G M C O Pcar lw Wl y := by
  obtain ⟨X, h1, hP, hG⟩ := hc
  obtain ⟨X', h1', hP', -⟩ := hc'
  have hIP : (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ))ᴴ *
      (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) =
      frameDiagMat C (𝟙 _) ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    exact congrArg (fun T => T ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ))
      (adjoinedPresent_iso F G M C O Pcar emb lw eI hemb)
  have h2 : (rightFull F G M C O Pcar lw Wl y)ᴴ *
      (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) =
      (presentFrame F G M C O Pcar emb lw eI ⊗ₖ (1 : Matrix (Fine.wordTy Yl Wl) (Fine.wordTy Yl Wl) ℂ)) * X' := by
    simp only [rightFull] at h1' ⊢
    rw [conjTranspose_submatrix, hy']
    exact h1'
  unfold adjoinedLift
  exact comm_of_intertwine_gen _ _ X X' _ Gm hIP hP hP' h1 h2 hG

/-- **The lift commutes with the right action through the words of an element carried from the right whose adjoint
action is that of an element carried from the right**, on the regrouped coordinates. -/
theorem adjoinedLift_comm_rightThrough_of (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    {y y' : F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) → ℂ}
    (hy' : (rightThrough F G M C O Pcar lw Wl y)ᴴ = rightThrough F G M C O Pcar lw Wl y')
    (hc : RightCarried F G M C O Pcar emb lw eI Wl Gm y) (hc' : RightCarried F G M C O Pcar emb lw eI Wl Gm y') :
    (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        rightThrough F G M C O Pcar lw Wl y =
      rightThrough F G M C O Pcar lw Wl y *
        (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm := by
  have e : (rightFull F G M C O Pcar lw Wl y).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm =
      rightThrough F G M C O Pcar lw Wl y := by
    rw [rightFull, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  calc (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        rightThrough F G M C O Pcar lw Wl y
      = (adjoinedLift F G M C O Pcar emb lw eI Gm * rightFull F G M C O Pcar lw Wl y).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
        rw [← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm _, e]
    _ = (rightFull F G M C O Pcar lw Wl y * adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix
          (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm := by
        rw [adjoinedLift_comm_rightFull_of F G M C O Pcar lw Wl emb eI Gm hemb hy' hc hc']
    _ = rightThrough F G M C O Pcar lw Wl y *
        (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm := by
        rw [← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm _, e]

/-- **The lift commutes with the right actions through the words of the elements independent of the last pairs**
when these are carried from the right (Lemma 15.17: the right `K′`-action is the inverse passage of `K′`). -/
theorem adjoinedLift_comm_rightThrough_tail (hemb : ∀ t, (emb t)ᴴ * emb t = 1) {pB pD : ℕ}
    (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    {Z : Type} [Fintype Z] [DecidableEq Z] (Q : F.Carrier Z) (ε : Z ≃ F.Tup (pairSorts pD))
    (hQ : ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (pairSorts pD j) r) (ε C) (ε A) x' x)
    (hcar : ∀ v : F.Tup (adjoinedSort F O pB) → ℂ,
      RightCarried F G M C O Pcar emb lw eI Wl Gm (adjoinedTailConst F O hp v))
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O hp v) =
      rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O hp v) *
        (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm := by
  obtain ⟨v', hv'⟩ := rightThrough_adjoinedTailConst_adjoint F G M C O Pcar lw Wl hp Q ε hQ v
  exact adjoinedLift_comm_rightThrough_of F G M C O Pcar lw Wl emb eI Gm hemb hv' (hcar v) (hcar v')

variable (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The functions of the pairs of the codes satisfying `B` act from the right through the presentation**
(`PairRightCarried` at those pairs only). -/
def PairRightCarriedOn (B : τ → Prop) : Prop :=
  ∀ (jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t)))) (ζ : F.X false × F.X true → ℂ)
    (hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1), B (newPoint F G M C jj).1 →
    rightActM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (F.framePassage (Fine.wordCar Pcar (newCellWord F G M C lw))
          (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))ᴴ
        (fun z => ζ ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj)) *
      adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI =
    adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI *
      (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩)
        (Sum.inr (newPoint F G M C jj).1) hfw
        (fun a => (rel (newPoint F G M C jj).1 *ᵥ ζ) ((newCodePt F G M (newPoint F G M C jj).1).symm a))

variable {k' : ℕ} {R'' : C.FrameResolution k'} {V : (F.toFrob.sum G M).Carrier (Fine.wordTy Yl Wl)}
  {Jp : Matrix (Fin k' × Fine.wordTy Yl Wl) (Fin k' × Fine.wordTy Yl Wl) ℂ}

/-- **The points at the slots of the pairs of the codes satisfying `B` are carried from the right.** -/
theorem rightCarried_pair_on {B : τ → Prop} (hPR : PairRightCarriedOn F G M C O Pcar lw emb eI rel B)
    (hG : Record.FullPowerRep C.fullMul (C.framePass V) R''.ι Jp Gm) (hY : RelPassY F G M Pcar rel Wl V)
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : ¬ (k : ℕ) < O.n + 2)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) = ((k : ℕ) - (O.n + 2)) / 2 →
      B (newPoint F G M C jj).1)
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    RightCarried F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI Wl Gm
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) := by
  obtain ⟨jj, b, hjj, hb, he⟩ := slot_pairHalf_index F O _ k hk
  have hslot : ∀ h, slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k h =
      fun z => halfInd F b h ((adjoinedTupEquiv F O (Fintype.card (Σ t, C.X (Sum.inr t))) z).2 jj) := by
    intro h
    funext z
    simp only [slotPoint, halfInd, he z, Sigma.mk.inj_iff, heq_iff_eq, true_and]
  have hjn : (jj : ℕ) < (newWord F G M C).length := by
    rw [List.length_ofFn]
    exact jj.isLt
  have hq : (jj : ℕ) + (oldWord τ O.sort).length < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]
    omega
  have hn : (newWord F G M C).get ⟨jj, hjn⟩ = Sum.inr (newPoint F G M C jj).1 := by
    rw [List.get_ofFn]
    rfl
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨jj + (oldWord τ O.sort).length, hq⟩) =
      Sum.inr (newPoint F G M C jj).1 :=
    (placesOld_symm_get F G M C O _).trans ((get_append_add _ _ _ hq hjn).trans hn)
  refine rightCarried_half F G M C O Pcar emb lw eI rel Wl hG hY k b hb _ _ hfw (fun h => ?_) a
  rw [hslot h]
  exact hPR jj (halfInd F b h) hq hfw (hB jj hjj)

/-- **The elements independent of the pairs outside the codes satisfying `B` are carried from the right**, with the
pairs carried from the right at the codes satisfying `B` only (Lemma 15.17: one old pair for every bundle factor). -/
theorem rightCarried_adjoinedTailConst (hm : RelMixOpened F G M Pcar emb lw eI) {B : τ → Prop}
    (hPR : PairRightCarriedOn F G M C O Pcar lw emb eI rel B)
    (hG : Record.FullPowerRep C.fullMul (C.framePass V) R''.ι Jp Gm) (hYo : RelPassYOld F G M Pcar Wl V)
    (hY : RelPassY F G M Pcar rel Wl V) {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    RightCarried F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI Wl Gm (adjoinedTailConst F O hp v) := by
  refine adjoinedTail_induction F O hp (RightCarried F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI Wl Gm)
    (fun k a => ?_) (rightCarried_unit hG) (fun _ _ => RightCarried.add) (fun c _ => RightCarried.smul c)
    (fun _ _ => RightCarried.mul) v
  rw [adjoinedTailConst_slotPoint]
  set k1 : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2) := ⟨k.val, by have := k.isLt; omega⟩ with hk1
  by_cases hk : (k : ℕ) < O.n + 2
  · have hu : (k1 : ℕ) < (oldWord τ O.sort).length := by
      rw [sortWord_length]
      exact hk
    have hku : (k1 : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length := by
      rw [List.length_append]
      omega
    have hc : (oldWord τ O.sort).get ⟨k1, hu⟩ =
        Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k1) :=
      (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) ⟨k1, hk⟩).trans
        (congrArg Sum.inl (adjoinedSort_old F O _ k1 hk k1.isLt).symm)
    have hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k1, hku⟩ =
        Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k1) := by
      rw [List.get_eq_getElem, List.getElem_append_left hu]
      exact hc
    exact rightCarried_old F G M C O Pcar emb lw eI Wl hm hG hYo k1 hk hku
      ((placesOld_symm_get F G M C O _).trans hcu) _
  · refine rightCarried_pair_on F G M C O Pcar lw Wl emb eI Gm rel hPR hG hY k1 hk (fun jj hjj => hB jj ?_) _
    have := k.isLt
    simp only [hk1] at hjj
    omega

/-- **The lift commutes with the right actions through the words of the elements independent of the pairs outside
the codes satisfying `B`** (Section 15), with the pairs carried from the right at the codes satisfying `B` only, for any
carrier `Q` of the labels of the last pairs passed by the crossings with its codes. -/
theorem adjoinedLift_comm_rightThrough_bundle (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (hm : RelMixOpened F G M Pcar emb lw eI) {B : τ → Prop}
    (hPR : PairRightCarriedOn F G M C O Pcar lw emb eI rel B)
    (hG : Record.FullPowerRep C.fullMul (C.framePass V) R''.ι Jp Gm) (hYo : RelPassYOld F G M Pcar Wl V)
    (hY : RelPassY F G M Pcar rel Wl V) {pB pD : ℕ} (hp : Fintype.card (Σ t, C.X (Sum.inr t)) = pB + pD)
    (hB : ∀ jj : Fin (Fintype.card (Σ t, C.X (Sum.inr t))), (jj : ℕ) < pB → B (newPoint F G M C jj).1)
    {Z : Type} [Fintype Z] [DecidableEq Z] (Q : F.Carrier Z) (ε : Z ≃ F.Tup (pairSorts pD))
    (hQ : ∀ r (x x' : F.X r) (A C : Z), star (Q.pass r (A, x) (x', C)) =
      cableBlocks (fun j => F.cross (pairSorts pD j) r) (ε C) (ε A) x' x)
    (v : F.Tup (adjoinedSort F O pB) → ℂ) :
    (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm *
        rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O hp v) =
      rightThrough F G M C O Pcar lw Wl (adjoinedTailConst F O hp v) *
        (adjoinedLift F G M C O Pcar emb lw eI Gm).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm := by
  have hpres : presentFrame F G M C O Pcar emb lw eI =
      presentFrame F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI := by
    show adjoinedPresent F G M C O Pcar emb lw eI = adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI
    unfold adjoinedPresent
    rw [adjoinedPresentProd_proj]
  have hcar : ∀ w : F.Tup (adjoinedSort F O pB) → ℂ,
      RightCarried F G M C O Pcar emb lw eI Wl Gm (adjoinedTailConst F O hp w) := by
    intro w
    have h := rightCarried_adjoinedTailConst F G M C O Pcar lw Wl emb eI Gm rel hm hPR hG hYo hY hp hB w
    unfold RightCarried at h ⊢
    rw [hpres]
    exact h
  exact adjoinedLift_comm_rightThrough_tail F G M C O Pcar lw Wl emb eI Gm hemb hp Q ε hQ hcar v

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
