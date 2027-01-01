module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedLeftCarried
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedFrameWord
public import SymPlGH.Evaluation.Odd.Codes.FrobPlaceMul

/-!
# The points at the old slots of the adjoined frame are carried by the presentation (Section 16)

See Section 16.

* `FrameChain.mat_insertAt_old`, `FrameChain.leftMulM_frameMul_slotPoint`: in the frame of the outer codes the left
  multiplication by the point at a slot is the left multiplication of the old word by the point at its place;
* `FrameChain.leftMulM_adjoined_old`: in the frame with pairs adjoined, at an old slot, it is that of the old word of
  the opening beside the identity of the pairs;
* `FrameChain.presentPre_old_comm`: the presentation before the permutation of the places carries a map of the old
  word of the opening beside the identity of the pairs and of the cell word to the same map beside the identity of the
  new word; `FrameChain.permDiag_old_comm`: the permutation of the places carries the left multiplication of the frame
  word by a vector of an old code at a place to that of the old word of the opening beside the identity of the new
  word;
* `FrameChain.presentCarried_old`: the points at the old slots are carried, by the left multiplications of the frame
  word by the points at the places of the slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_mul mul_ofEquiv)
open scoped Matrix Kronecker

namespace FrameChain

/-! ### Reindexing lemmas -/

/-- **The indicator of a point.** -/
def pointInd {X : Type} [DecidableEq X] (a : X) : X → ℂ := fun x => if x = a then 1 else 0

/-- The indicator of a point takes the value `1` at that point. -/
theorem pointInd_self {X : Type} [DecidableEq X] (a : X) : pointInd a a = 1 := by
  simp [pointInd]

/-- The indicator of a point vanishes away from that point. -/
theorem pointInd_of_ne {X : Type} [DecidableEq X] {a x : X} (h : x ≠ a) : pointInd a x = 0 := by
  simp [pointInd, h]

section Reindex

/-- Multiplying a reindexed matrix `P` by a reindexed `A ⊗ 1` is reindexing the product `(A ⊗ 1) P`. -/
theorem kron_submatrix_mul {Z Z' T H : Type} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] [Fintype T]
    [DecidableEq T] (A : Matrix Z' Z' ℂ) (e : Z ≃ Z') (P : Matrix (Z' × T) H ℂ) :
    (A.submatrix e e ⊗ₖ (1 : Matrix T T ℂ)) * P.submatrix (Prod.map e id) id =
      ((A ⊗ₖ (1 : Matrix T T ℂ)) * P).submatrix (Prod.map e id) id := by
  have h1 : (A.submatrix e e ⊗ₖ (1 : Matrix T T ℂ)) =
      (A ⊗ₖ (1 : Matrix T T ℂ)).submatrix (Prod.map e id) (e.prodCongr (Equiv.refl T)) := by
    ext ⟨_, _⟩ ⟨_, _⟩
    rfl
  rw [h1, show P.submatrix (Prod.map e id) id = P.submatrix (e.prodCongr (Equiv.refl T)) id from rfl,
    Matrix.submatrix_mul_equiv]

/-- Reindexing the rows of `P` commutes with right multiplication. -/
theorem submatrix_id_mul_right {A B D E : Type} [Fintype B] (P : Matrix A B ℂ) (f : D → A) (X : Matrix B E ℂ) :
    P.submatrix f id * X = (P * X).submatrix f id := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id]

/-- `(A ⊗ 1) ⊗ 1` commutes past the reassociating and reordering permutation, becoming `A ⊗ 1` on the other side. -/
theorem kron_one_reassoc_comm {O' B B' T : Type} [Fintype O'] [DecidableEq O'] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype T] [DecidableEq T] (A : Matrix O' O' ℂ) (f : B' ≃ B) :
    ((A ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
        ofEquiv (((Equiv.refl O').prodCongr (f.prodCongr (Equiv.refl T))).trans (Equiv.prodAssoc O' B T).symm) =
      ofEquiv (((Equiv.refl O').prodCongr (f.prodCongr (Equiv.refl T))).trans (Equiv.prodAssoc O' B T).symm) *
        (A ⊗ₖ (1 : Matrix (B' × T) (B' × T) ℂ)) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨⟨o, b⟩, t⟩ ⟨o', b', t'⟩
  simp only [submatrix_apply, id, kroneckerMap_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, Equiv.prodAssoc_symm_apply, Equiv.symm_trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.symm_symm, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : b = f b' <;> by_cases h2 : t = t' <;> simp [h1, h2, Equiv.symm_apply_eq]

/-- The form of `kron_one_reassoc_comm` followed by a matrix `X`. -/
theorem kron_one_reassoc_comm' {O' B B' T W : Type} [Fintype O'] [DecidableEq O'] [Fintype B] [DecidableEq B]
    [Fintype B'] [DecidableEq B'] [Fintype T] [DecidableEq T] (A : Matrix O' O' ℂ) (f : B' ≃ B)
    (X : Matrix (O' × (B' × T)) W ℂ) :
    ((A ⊗ₖ (1 : Matrix B B ℂ)) ⊗ₖ (1 : Matrix T T ℂ)) *
        (ofEquiv (((Equiv.refl O').prodCongr (f.prodCongr (Equiv.refl T))).trans (Equiv.prodAssoc O' B T).symm) *
          X) =
      ofEquiv (((Equiv.refl O').prodCongr (f.prodCongr (Equiv.refl T))).trans (Equiv.prodAssoc O' B T).symm) *
        ((A ⊗ₖ (1 : Matrix (B' × T) (B' × T) ℂ)) * X) := by
  rw [← Matrix.mul_assoc, kron_one_reassoc_comm, Matrix.mul_assoc]

/-- `A ⊗ 1` and `1 ⊗ R` commute. -/
theorem kron_one_comm_one_kron {O' X Z : Type} [Fintype O'] [DecidableEq O'] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (A : Matrix O' O' ℂ) (R : Matrix X Z ℂ) :
    (A ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix O' O' ℂ) ⊗ₖ R) =
      ((1 : Matrix O' O' ℂ) ⊗ₖ R) * (A ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

/-- The form of `kron_one_comm_one_kron` followed by a matrix `Q`. -/
theorem kron_one_comm_one_kron' {O' X Z W : Type} [Fintype O'] [DecidableEq O'] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (A : Matrix O' O' ℂ) (R : Matrix X Z ℂ) (Q : Matrix (O' × Z) W ℂ) :
    (A ⊗ₖ (1 : Matrix X X ℂ)) * (((1 : Matrix O' O' ℂ) ⊗ₖ R) * Q) =
      ((1 : Matrix O' O' ℂ) ⊗ₖ R) * ((A ⊗ₖ (1 : Matrix Z Z ℂ)) * Q) := by
  rw [← Matrix.mul_assoc, kron_one_comm_one_kron, Matrix.mul_assoc]

end Reindex

/-! ### The points at single slots of the frame of the outer codes -/

section OldPlaces

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-- The points of an old code as the points of its code in the family of both. -/
def oldPoint (b : σ) : F.X b ≃ ((F.toFrob.sum G M).code (Sum.inl b)).H := Equiv.refl _

/-- **The slot embedding of an old code into a place of an old word** is the indicator of the tuples with the point
at the place. -/
theorem mat_insertAt_old : ∀ {N : ℕ} (s : Fin N → σ) (k : Fin N) (hk : (k : ℕ) < (oldWord τ s).length)
    (h : (oldWord τ s).get ⟨k, hk⟩ = Sum.inl (s k)) (x : F.Tup s) (a : F.X (s k)),
    mat ((F.toFrob.sum G M).insertAt (oldWord τ s) ⟨k, hk⟩ (Sum.inl (s k)) h) ((tupWord F G M s).symm x)
        ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl (s k)) []).symm (a, ())) =
      if x k = a then 1 else 0
  | 0, _, k, _, _, _, _ => k.elim0
  | N + 1, s, ⟨0, h0⟩, _, _, x, a => by
    show (if x ⟨0, h0⟩ = a then (1 : ℂ) else 0) * 1 *
      mat ((F.toFrob.sum G M).wordUnit (oldWord τ fun i => s i.succ))
        ((tupWord F G M fun i => s i.succ).symm (Fin.tail x)) (ept F G M) = _
    rw [mat_wordUnit, mul_one, mul_one]
  | N + 1, s, ⟨q + 1, hq⟩, hk, h, x, a => by
    show mat ((F.toFrob.sum G M).unitFront (Sum.inl (s 0))
        ((F.toFrob.sum G M).insertAt (oldWord τ fun i => s i.succ) ⟨q, Nat.lt_of_succ_lt_succ hk⟩
          (Sum.inl (s ⟨q + 1, hq⟩)) h))
      (cpt F G M (s 0) (oldWord τ fun i => s i.succ) (x 0) ((tupWord F G M fun i => s i.succ).symm (Fin.tail x)))
      ((wordHeadEquiv (fun y => ((F.toFrob.sum G M).code y).H) (Sum.inl (s ⟨q + 1, hq⟩)) []).symm (a, ())) = _
    rw [mat_unitFront]
    exact mat_insertAt_old (fun i => s i.succ) ⟨q, Nat.lt_of_succ_lt_succ hq⟩ _ h (Fin.tail x) a

/-- **The left multiplication of the frame by the point at a slot** is the left multiplication of the old word by the
point at the place of the slot, read on the tuples. -/
theorem leftMulM_frameMul_slotPoint {N : ℕ} (s : Fin N → σ) (k : Fin N) (hk : (k : ℕ) < (oldWord τ s).length)
    (h : (oldWord τ s).get ⟨k, hk⟩ = Sum.inl (s k)) (a : F.X (s k)) :
    leftMulM (F.frameMul s) (slotPoint F s k a) =
      ((F.toFrob.sum G M).placeMul (oldWord τ s) ⟨k, hk⟩ (Sum.inl (s k)) h
        (pointInd (oldPoint F G M (s k) a))).submatrix (tupWord F G M s).symm (tupWord F G M s).symm := by
  rw [placeMul_eq_leftMulM, wordProj_oldWord, Matrix.mul_one]
  ext z w
  simp only [submatrix_apply, leftMulM, of_apply, slotPoint]
  rw [sum_tup F G M s]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mat_wordMul F G M s z y w]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Finset.sum_eq_single (oldPoint F G M (s k) a) (fun b _ hb => by rw [pointInd_of_ne hb, mul_zero])
    (fun h' => absurd (Finset.mem_univ _) h'), pointInd_self, mul_one]
  exact (mat_insertAt_old F G M s k hk h y a).symm

end OldPlaces

/-- The left multiplication by a vector at a place, along an equality of words. -/
theorem placeMul_congr_word {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) {l l' : List ρ}
    (hl : l = l') (p : ℕ) (hp : p < l.length) (hp' : p < l'.length) (c : ρ) (h : l.get ⟨p, hp⟩ = c)
    (h' : l'.get ⟨p, hp'⟩ = c) (ξ : (Φ.code c).H → ℂ) :
    Φ.placeMul l ⟨p, hp⟩ c h ξ = (Φ.placeMul l' ⟨p, hp'⟩ c h' ξ).submatrix (Equiv.cast (congrArg Φ.word hl))
      (Equiv.cast (congrArg Φ.word hl)) := by
  subst hl
  ext i j
  rfl

/-- The left multiplication by a vector at a place, along an equality of places. -/
theorem placeMul_congr_place {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) (l : List ρ)
    {p p' : Fin l.length} (hp : p = p') (c : ρ) (h : l.get p = c) (h' : l.get p' = c) (ξ : (Φ.code c).H → ℂ) :
    Φ.placeMul l p c h ξ = Φ.placeMul l p' c h' ξ := by
  subst hp
  rfl

/-! ### The old slots of the frame with pairs adjoined -/

section Adjoined

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)

/-- The sort of an old slot of the frame with pairs adjoined is its sort in the opening. -/
theorem adjoinedSort_old : ∀ (n k : ℕ) (hk : k < O.n + 2) (hk' : k < O.n + 2 * n + 2),
    adjoinedSort F O n ⟨k, hk'⟩ = O.sort ⟨k, hk⟩
  | 0, _, _, _ => rfl
  | n + 1, k, hk, _ => by
    rw [← adjoinedSort_old n k hk (by omega)]
    exact Fin.append_left (adjoinedSort F O n) ![false, true] ⟨k, by omega⟩

/-- **The left multiplication of the frame with pairs adjoined by the point at an old slot** is that of the old word of
the opening by the point at the place, beside the identity of the pairs. -/
theorem leftMulM_adjoined_old (J : Type) [Fintype J] [DecidableEq J] (eJ : J ≃ Fin (Fintype.card J)) (k : Fin (O.n + 2
    * Fintype.card J + 2))
    (hu : (k : ℕ) < (oldWord τ O.sort).length)
    (hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card J) k))
    (a : F.X (adjoinedSort F O (Fintype.card J) k)) :
    leftMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) (slotPoint F (adjoinedSort F O (Fintype.card J)) k a) =
      ((((F.toFrob.sum G M).placeMul (oldWord τ O.sort) ⟨k, hu⟩ _ hc
        (pointInd (oldPoint F G M (adjoinedSort F O (Fintype.card J) k) a))).submatrix
        (tupWord F G M O.sort).symm (tupWord F G M O.sort).symm) ⊗ₖ
        (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)).submatrix
        (adjoinedTupEquivOf F O J eJ) (adjoinedTupEquivOf F O J eJ) := by
  have hk' : (k : ℕ) < (oldWord τ (adjoinedSort F O (Fintype.card J))).length := by
    rw [sortWord_length]
    exact k.isLt
  have hk'' : (k : ℕ) < (oldWord τ O.sort ++ oldWord τ (pairSlotSorts (Fintype.card J))).length := by
    rw [List.length_append]
    omega
  have hc'' : (oldWord τ O.sort ++ oldWord τ (pairSlotSorts (Fintype.card J))).get ⟨k, hk''⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card J) k) := by
    rw [List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  rw [leftMulM_frameMul_slotPoint F G M _ k hk' (sortWord_get _ k) a,
    placeMul_congr_word _ (oldWord_adjoinedSort F O (Fintype.card J)) k hk' hk'' _ _ hc'',
    placeMul_append_left _ _ _ k hu hk'' _ hc hc'', wordProj_oldWord]
  ext z w
  have ez : (Equiv.cast (congrArg (F.toFrob.sum G M).word (oldWord_adjoinedSort F O (Fintype.card J))))
      ((tupWord F G M (adjoinedSort F O (Fintype.card J))).symm z) = _ :=
    adjoinedWordEquiv_eq F G M O (Fintype.card J) z
  have ew : (Equiv.cast (congrArg (F.toFrob.sum G M).word (oldWord_adjoinedSort F O (Fintype.card J))))
      ((tupWord F G M (adjoinedSort F O (Fintype.card J))).symm w) = _ :=
    adjoinedWordEquiv_eq F G M O (Fintype.card J) w
  simp only [submatrix_apply]
  rw [ez, ew]
  simp only [wordKron, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, Matrix.one_apply,
    Equiv.apply_eq_iff_eq, adjoinedTupEquivOf, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.refl_apply]

/-! ### The presentation carries the old slots -/

variable {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The presentation before the permutation of the places**: the tuples of the opening beside the isometries of the
new codes into their openings, and the regrouping of the pairs of the new points in front of their cell words. -/
def presentPre : Matrix ((F.Tup O.sort × ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)) ×
      Fine.wordTy Yl (newCellWord F G M C lw)) ((F.toFrob.sum G M).word (oldWord τ O.sort ++ newWord F G M C)) ℂ :=
  ofEquiv (((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
      (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
      (Equiv.prodAssoc _ _ _).symm) *
    ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
      (regroupMat Pcar I lw eI (newSorts F G M C) * listEmb emb (newSorts F G M C))) *
    ofEquiv (oldNewEquiv F G M C O)

/-- The product form of the adjoined presentation is the pre-presentation followed by the frame permutation. -/
theorem adjoinedPresentProd_eq_pre :
    adjoinedPresentProd F G M C O Pcar emb lw eI =
      presentPre F G M C O Pcar emb lw eI * mat (framePermDiag F G M C O) :=
  rfl

/-- **The tuples of the opening carry a map of the old word to the same map beside the identity of the new word.** -/
theorem kron_one_oldNewEquiv (Lu : Matrix ((F.toFrob.sum G M).word (oldWord τ O.sort))
    ((F.toFrob.sum G M).word (oldWord τ O.sort)) ℂ) :
    ((Lu.submatrix (tupWord F G M O.sort).symm (tupWord F G M O.sort).symm) ⊗ₖ
        (1 : Matrix (G.word (newSorts F G M C)) (G.word (newSorts F G M C)) ℂ)) * ofEquiv (oldNewEquiv F G M C O) =
      ofEquiv (oldNewEquiv F G M C O) * wordKron Lu
        (1 : Matrix ((F.toFrob.sum G M).word (newWord F G M C)) ((F.toFrob.sum G M).word (newWord F G M C)) ℂ) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨o, g⟩ x
  obtain ⟨x₁, x₂, rfl⟩ : ∃ a b, x = (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort)
      (newWord F G M C)).symm (a, b) := ⟨_, _, (Equiv.symm_apply_apply _ x).symm⟩
  simp only [submatrix_apply, id, kroneckerMap_apply, wordKron, oldNewEquiv, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.prodCongr_apply, Equiv.prodCongr_symm, Prod.map_apply, Prod.map_fst,
    Prod.map_snd, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  congr 1
  simp only [Matrix.one_apply, Equiv.symm_apply_eq]

/-- **The presentation before the permutation of the places carries a map of the old word of the opening**, beside the
identity of the pairs and of the cell word, to the same map beside the identity of the new word. -/
theorem presentPre_old_comm (Lu : Matrix ((F.toFrob.sum G M).word (oldWord τ O.sort))
    ((F.toFrob.sum G M).word (oldWord τ O.sort)) ℂ) :
    (((Lu.submatrix (tupWord F G M O.sort).symm (tupWord F G M O.sort).symm) ⊗ₖ
        (1 : Matrix ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true) ((Σ t, C.X (Sum.inr t)) → F.X false × F.X true)
          ℂ)) ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (newCellWord F G M C lw)) (Fine.wordTy Yl (newCellWord F G M C lw)) ℂ)) *
        presentPre F G M C O Pcar emb lw eI =
      presentPre F G M C O Pcar emb lw eI * wordKron Lu
        (1 : Matrix ((F.toFrob.sum G M).word (newWord F G M C)) ((F.toFrob.sum G M).word (newWord F G M C)) ℂ) := by
  unfold presentPre
  simp only [Matrix.mul_assoc]
  rw [kron_one_reassoc_comm', kron_one_comm_one_kron', kron_one_oldNewEquiv]

/-- **The permutation of the places carries the left multiplication of the frame word by a vector of an old code at a
place** to that of the old word of the opening beside the identity of the new word. -/
theorem permDiag_old_comm (k : ℕ) (hu : k < (oldWord τ O.sort).length)
    (hku : k < (oldWord τ O.sort ++ newWord F G M C).length) (b : Bool)
    (hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl b)
    (hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ = Sum.inl b)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) = Sum.inl b)
    (ξ : ((F.toFrob.sum G M).code (Sum.inl b)).H → ℂ) :
    mat (framePermDiag F G M C O) *
        (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) (Sum.inl b) hfw ξ =
      wordKron ((F.toFrob.sum G M).placeMul (oldWord τ O.sort) ⟨k, hu⟩ (Sum.inl b) hc ξ)
        (1 : Matrix ((F.toFrob.sum G M).word (newWord F G M C)) ((F.toFrob.sum G M).word (newWord F G M C)) ℂ) *
        mat (framePermDiag F G M C O) := by
  have hv : (oldWord τ O.sort ++ newWord F G M C).get ((placesOld F G M C O).symm.symm
      ((placesOld F G M C O).symm ⟨k, hku⟩)) = Sum.inl b := by
    rw [Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hcu
  have e : wordKron ((F.toFrob.sum G M).placeMul (oldWord τ O.sort) ⟨k, hu⟩ (Sum.inl b) hc ξ)
      ((F.toFrob.sum G M).wordProj (newWord F G M C)) =
      wordKron ((F.toFrob.sum G M).placeMul (oldWord τ O.sort) ⟨k, hu⟩ (Sum.inl b) hc ξ)
        (1 : Matrix ((F.toFrob.sum G M).word (newWord F G M C)) ((F.toFrob.sum G M).word (newWord F G M C)) ℂ) *
        (F.toFrob.sum G M).wordProj (oldWord τ O.sort ++ newWord F G M C) := by
    rw [(F.toFrob.sum G M).wordProj_append, wordProj_oldWord, wordKron_mul, Matrix.mul_one, Matrix.one_mul]
  rw [framePermDiag, (F.toFrob.sum G M).placeMul_permDiag _ _ _ _ _ _ hfw hv,
    show ((F.toFrob.sum G M).code (Sum.inl b)).P *ᵥ ξ = ξ from Matrix.one_mulVec ξ,
    placeMul_congr_place _ _ (show (placesOld F G M C O).symm.symm ((placesOld F G M C O).symm ⟨k, hku⟩) =
      ⟨k, hku⟩ by rw [Equiv.symm_symm, Equiv.apply_symm_apply]) _ hv hcu,
    placeMul_append_left _ _ _ k hu hku _ hc hcu, e, Matrix.mul_assoc,
    (F.toFrob.sum G M).wordProj_mul (mat_isDiagram _)]

variable {Y : Type} [Fintype Y] [DecidableEq Y] {k' : ℕ} (R'' : C.FrameResolution k')
  {c : Matrix (Y × C.frameCode.H) (C.frameCode.H × Y) ℂ} {Jp : Matrix (Fin k' × Y) (Fin k' × Y) ℂ}
  {Gm : Matrix (C.frameCode.H × Y) (C.frameCode.H × Y) ℂ}

/-- **A left multiplication of the frame code on the identity of the frame word commutes with a full-power
representative.** -/
theorem leftMulM_proj_comm_rep (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm) (x : C.frameCode.H → ℂ) :
    ((leftMulM C.fullMul x * frameDiagMat C (𝟙 _)) ⊗ₖ (1 : Matrix Y Y ℂ)) * Gm =
      Gm * ((leftMulM C.fullMul x * frameDiagMat C (𝟙 _)) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [← Matrix.one_mul (1 : Matrix Y Y ℂ), mul_kronecker_mul, Matrix.mul_assoc,
    frameProj_comm_rep F G M C R'' hG, ← Matrix.mul_assoc (leftMulM C.fullMul x ⊗ₖ (1 : Matrix Y Y ℂ)), hG.left x,
    Matrix.mul_assoc]

/-- **The points at the old slots of the adjoined frame are carried by the presentation**, by the left multiplications
of the frame word by the points at the places of the slots. -/
theorem presentCarried_old (hG : Record.FullPowerRep C.fullMul c R''.ι Jp Gm)
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : (k : ℕ) < O.n + 2)
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    PresentCarried F G M C O Pcar emb lw eI Gm
      (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a) := by
  have hu : (k : ℕ) < (oldWord τ O.sort).length := by
    rw [sortWord_length]
    exact hk
  have hku : (k : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length := by
    rw [List.length_append]
    omega
  have hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) ⟨k, hk⟩).trans
      (congrArg Sum.inl (adjoinedSort_old F O _ k hk k.isLt).symm)
  have hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  have hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (placesOld_symm_get F G M C O ⟨k, hku⟩).trans hcu
  obtain ⟨x, hX⟩ : ∃ x, (F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
      (pointInd (oldPoint F G M _ a)) = leftMulM C.fullMul x * frameDiagMat C (𝟙 _) :=
    ⟨_, (F.toFrob.sum G M).placeMul_eq_leftMulM _ _ _ _ _⟩
  refine ⟨(F.toFrob.sum G M).placeMul C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
    (pointInd (oldPoint F G M _ a)), ?_, (F.toFrob.sum G M).wordProj_mul_placeMul _ _ _ _ _, ?_⟩
  · rw [leftMulM_adjoined_old F G M O _ _ k hu hc a]
    unfold presentFrame adjoinedPresent
    refine (kron_submatrix_mul _ _ _).trans (Eq.trans ?_ (submatrix_id_mul_right _ _ _).symm)
    congr 1
    rw [adjoinedPresentProd_eq_pre, ← Matrix.mul_assoc, presentPre_old_comm]
    rw [Matrix.mul_assoc, ← permDiag_old_comm F G M C O k hu hku _ hc hcu hfw]
    exact (Matrix.mul_assoc _ _ _).symm
  · rw [hX]
    exact leftMulM_proj_comm_rep F G M C R'' hG x

end Adjoined

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
