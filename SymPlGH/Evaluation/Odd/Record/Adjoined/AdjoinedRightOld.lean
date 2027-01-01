module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPassage
public import SymPlGH.Evaluation.Odd.Codes.FrobRightAt

/-!
# The points at the old slots of the adjoined frame act from the right through the presentation (Section 15)

Lemma 15.17 and Section 13 (the factors are multiplied
slotwise, using the symmetries to interleave them; crossings extend to words by cabling).

* `FrobCodeFamily.crossBackPass_cast`: a code passing back through a word, along an equality of words;
* `FrameChain.crossBackPass_newWord`: an old code passing back through a word of new codes is, on the coordinates of
  the new codes, the old code passing back through the new codes letter by letter, on their ranges;
* `FrameChain.crossBackPass_oldWord`: an old code passing back through an old word is, on the tuples, the cable of
  the crossings of the slots with the code.
* `FrameChain.placeMulR_congr_word`, `FrameChain.rightMulM_frameMul_slotPoint`: in the frame of the outer codes the
  right multiplication by the point at a slot is the right multiplication of the old word by the point at its place;
* `FrameChain.crossBackPass_pairs`, `FrameChain.rightMulM_adjoined_old`: in the frame with pairs adjoined, at an old
  slot, the point passes back through the pairs (the passage of the code through the pairs), and its point there
  multiplies the old word of the opening at the place of the slot.
* `FrameChain.presMidEquiv_kron`, `FrameChain.listEmb_wordProj`, `FrameChain.presMid_wordProj`: the coordinates of the
  old word followed by a word of new codes carry Kronecker products of maps of the two words; the presentation on the
  pairs of a list absorbs the identity of the word, as the presentation with the isometries projected onto the codes;
* `FrameChain.kron_comm_step`, `FrameChain.presMid_placeMulR_old`: the presentation on the pairs of a list carries the
  right multiplication at an old place to the sum, over the point of the old code passed back through the new word,
  of the right multiplication of the old word by that point beside the old code passing back through the regrouped
  list (by the crossing relation for the old codes, `oldStrand_natural`).
* `slotPairsPass_cast`, `ofEquiv_mul_conj`, `FrameChain.placeMulR_congr_place`, `FrameChain.permDiag_old_commR`,
  `FrameChain.adjoinedPresentProd_proj`, `FrameChain.equivFin_newPlaces`: the renumbering of the pairs, permutations as
  conjugations, the permutation of the places carrying the right multiplication at an old place, and the presentation
  with the isometries projected onto the codes;
* `FrameChain.presentFrame_rightMul_old`: **the points at the old slots of the adjoined frame act from the right through
  the presentation**: the point at an old slot, passing back through the cell word of the new points and multiplying the
  adjoined frame from the right, is carried by the presentation to the right multiplication of the frame word by the
  point at the place of the slot.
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

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

end FrobCodeFamily

/-- The passage of `n` pairs, with the pairs renumbered along an equality of their numbers. -/
theorem slotPairsPass_cast {F : CodeFamily Bool} {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y)
    {m n : ℕ} (h : m = n) (y : Y) (f g : Fin n → F.X false × F.X true) (y' : Y) :
    slotPairsPass Pc m (y, fun i => f (Fin.cast h i)) (fun i => g (Fin.cast h i), y') =
      slotPairsPass Pc n (y, f) (g, y') := by
  subst h
  rfl

/-- A permutation applied after a square matrix, as a conjugation. -/
theorem ofEquiv_mul_conj {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ≃ B)
    (X : Matrix A A ℂ) : ofEquiv e * X = X.submatrix e.symm e.symm * ofEquiv e := by
  rw [ofEquiv_mul, mul_ofEquiv, submatrix_submatrix, Equiv.symm_comp_self, Function.comp_id]

namespace FrameChain

section Words

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)

/-- **An old code passing back through a word of new codes**, on the coordinates of the new codes: the old code
passes back through the new codes letter by letter, on their ranges. -/
theorem crossBackPass_newWord (s : Bool) : ∀ (ts : List τ) (a₂ : F.X s)
    (x z : (F.toFrob.sum G M).word (ts.map Sum.inr)) (a₃ : F.X s),
    (F.toFrob.sum G M).crossBackPass (Sum.inl s) (ts.map Sum.inr) (a₂, x) (z, a₃) =
      listSrc (mixBack F G M s) ts (a₂, wordMapInr F G M ts x) (wordMapInr F G M ts z, a₃)
  | [], a₂, x, z, a₃ => ((F.toFrob.sum G M).crossBackPass_nil (Sum.inl s) a₂ x z a₃).trans rfl
  | t :: ts, a₂, x, z, a₃ => by
    obtain ⟨b₁, x', rfl⟩ : ∃ (b₁ : (G.code t).H) (x' : (F.toFrob.sum G M).word (ts.map Sum.inr)),
        x = mapCons F G M t ts (b₁, x') := ⟨x.1, x.2, rfl⟩
    obtain ⟨b₀, z', rfl⟩ : ∃ (b₀ : (G.code t).H) (z' : (F.toFrob.sum G M).word (ts.map Sum.inr)),
        z = mapCons F G M t ts (b₀, z') := ⟨z.1, z.2, rfl⟩
    rw [wordMapInr_cons_apply, wordMapInr_cons_apply]
    have hc := congrFun (congrFun ((F.toFrob.sum G M).crossBackPass_cons (Sum.inl s) (Sum.inr t) (ts.map Sum.inr))
      (a₂, mapCons F G M t ts (b₁, x'))) (mapCons F G M t ts (b₀, z'), a₃)
    refine hc.trans ?_
    show ∑ i : F.X s, mixBack F G M s t (a₂, b₁) (b₀, i) *
        (F.toFrob.sum G M).crossBackPass (Sum.inl s) (ts.map Sum.inr) (i, x') (z', a₃) =
      ∑ i : F.X s, mixBack F G M s t (a₂, b₁) (b₀, i) *
        listSrc (mixBack F G M s) ts (i, wordMapInr F G M ts x') (wordMapInr F G M ts z', a₃)
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (mixBack F G M s t (a₂, b₁) (b₀, i) * ·) (crossBackPass_newWord s ts i x' z' a₃)

/-- **An old code passing back through an old word**, on the tuples: the cable of the crossings of the slots with the
code. -/
theorem crossBackPass_oldWord (s : Bool) : ∀ {N : ℕ} (s' : Fin N → Bool) (a₂ : F.X s) (x z : F.Tup s') (a₃ : F.X s),
    (F.toFrob.sum G M).crossBackPass (Sum.inl s) (oldWord τ s') (a₂, (tupWord F G M s').symm x)
        ((tupWord F G M s').symm z, a₃) = cableBlocks (fun i => F.cross (s' i) s) x z a₂ a₃
  | 0, s', a₂, x, z, a₃ => by
    refine ((F.toFrob.sum G M).crossBackPass_nil (Sum.inl s) a₂ _ _ a₃).trans ?_
    show (1 : Matrix (F.X s) (F.X s) ℂ) a₂ a₃ = cableBlocks (fun i => F.cross (s' i) s) x z a₂ a₃
    simp [cableBlocks]
  | N + 1, s', a₂, x, z, a₃ => by
    have hc := congrFun (congrFun ((F.toFrob.sum G M).crossBackPass_cons (Sum.inl s) (Sum.inl (s' 0))
      (oldWord τ fun i => s' i.succ)) (a₂, (tupWord F G M s').symm x)) ((tupWord F G M s').symm z, a₃)
    refine hc.trans ?_
    rw [cableBlocks_succ]
    show ∑ i : F.X s, (F.cross (s' 0) s * ((1 : Matrix (F.X (s' 0)) (F.X (s' 0)) ℂ) ⊗ₖ (1 : Matrix (F.X s) (F.X s) ℂ)))
        (a₂, x 0) (z 0, i) * (F.toFrob.sum G M).crossBackPass (Sum.inl s) (oldWord τ fun i => s' i.succ)
          (i, (tupWord F G M fun i => s' i.succ).symm (Fin.tail x))
          ((tupWord F G M fun i => s' i.succ).symm (Fin.tail z), a₃) =
      ∑ i, passageBlock (F.cross (s' 0) s) (x 0) (z 0) a₂ i *
        cableBlocks (fun i => F.cross (s' i.succ) s) (fun i => x i.succ) (fun i => z i.succ) i a₃
    rw [Matrix.one_kronecker_one, Matrix.mul_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [crossBackPass_oldWord s (fun i => s' i.succ) i (Fin.tail x) (Fin.tail z) a₃]
    rfl

end Words

/-- The right multiplication by a vector at a place, along an equality of words. -/
theorem placeMulR_congr_word {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) {l l' : List ρ}
    (hl : l = l') (p : ℕ) (hp : p < l.length) (hp' : p < l'.length) (c : ρ) (h : l.get ⟨p, hp⟩ = c)
    (h' : l'.get ⟨p, hp'⟩ = c) (ξ : (Φ.code c).H → ℂ) :
    Φ.placeMulR l ⟨p, hp⟩ c h ξ = (Φ.placeMulR l' ⟨p, hp'⟩ c h' ξ).submatrix (Equiv.cast (congrArg Φ.word hl))
      (Equiv.cast (congrArg Φ.word hl)) := by
  subst hl
  ext i j
  rfl

section OldPlaces

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G)

/-- **The right multiplication of the frame by the point at a slot** is the right multiplication of the old word by
the point at the place of the slot, read on the tuples. -/
theorem rightMulM_frameMul_slotPoint {N : ℕ} (s : Fin N → σ) (k : Fin N) (hk : (k : ℕ) < (oldWord τ s).length)
    (h : (oldWord τ s).get ⟨k, hk⟩ = Sum.inl (s k)) (a : F.X (s k)) :
    rightMulM (F.frameMul s) (slotPoint F s k a) =
      ((F.toFrob.sum G M).placeMulR (oldWord τ s) ⟨k, hk⟩ (Sum.inl (s k)) h
        (pointInd (oldPoint F G M (s k) a))).submatrix (tupWord F G M s).symm (tupWord F G M s).symm := by
  rw [placeMulR_eq_rightMulM, wordProj_oldWord, Matrix.mul_one]
  ext z w
  simp only [submatrix_apply, rightMulM, of_apply, slotPoint]
  rw [sum_tup F G M s]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mat_wordMul F G M s z w y]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Finset.sum_eq_single (oldPoint F G M (s k) a) (fun b _ hb => by rw [pointInd_of_ne hb, mul_zero])
    (fun h' => absurd (Finset.mem_univ _) h'), pointInd_self, mul_one]
  exact (mat_insertAt_old F G M s k hk h y a).symm

end OldPlaces

section Adjoined

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)

/-- **An old code passing back through the word of the pairs** is the passage of the code through the pairs, read on
the points of the pairs. -/
theorem crossBackPass_pairs (b : Bool) (n : ℕ) (a₂ : ((F.toFrob.sum G M).code (Sum.inl b)).H)
    (f g : Fin n → F.X false × F.X true) (a₃ : F.X b) :
    (F.toFrob.sum G M).crossBackPass (Sum.inl b) (oldWord τ (pairSlotSorts n))
        (a₂, (tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm f))
        ((tupWord F G M (pairSlotSorts n)).symm ((pairSlotTupEquiv F n).symm g), oldPoint F G M b a₃) =
      slotPairsPass (codeCarrier F b) n ((oldPoint F G M b).symm a₂, f) (g, a₃) := by
  refine (crossBackPass_oldWord F G M b (pairSlotSorts n) ((oldPoint F G M b).symm a₂)
    ((pairSlotTupEquiv F n).symm f) ((pairSlotTupEquiv F n).symm g) a₃).trans ?_
  have e := congrFun (congrFun (slotPairsPass_block_eq_cable (codeCarrier F b) n f g) ((oldPoint F G M b).symm a₂)) a₃
  exact e.symm

/-- **The right multiplication of the frame with pairs adjoined by the point at an old slot**, on the tuples: the
point passes back through the pairs, and its point there multiplies the old word at the place of the slot. -/
theorem rightMulM_adjoined_old (J : Type) [Fintype J] [DecidableEq J] (k : Fin (O.n + 2 * Fintype.card J + 2))
    (hu : (k : ℕ) < (oldWord τ O.sort).length)
    (hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl (adjoinedSort F O (Fintype.card J) k))
    (a' : F.X (adjoinedSort F O (Fintype.card J) k)) (z z' : F.Tup (adjoinedSort F O (Fintype.card J))) :
    rightMulM (F.frameMul (adjoinedSort F O (Fintype.card J))) (slotPoint F (adjoinedSort F O (Fintype.card J)) k a')
        z z' =
      ∑ a₃, (F.toFrob.sum G M).placeMulR (oldWord τ O.sort) ⟨k, hu⟩ _ hc (fun a => if a = a₃ then 1 else 0)
          ((tupWord F G M O.sort).symm (adjoinedTupEquiv F O (Fintype.card J) z).1)
          ((tupWord F G M O.sort).symm (adjoinedTupEquiv F O (Fintype.card J) z').1) *
        slotPairsPass (codeCarrier F (adjoinedSort F O (Fintype.card J) k)) (Fintype.card J)
          ((oldPoint F G M _).symm a₃, (adjoinedTupEquiv F O (Fintype.card J) z).2)
          ((adjoinedTupEquiv F O (Fintype.card J) z').2, a') := by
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
  rw [rightMulM_frameMul_slotPoint F G M _ k hk' (sortWord_get _ k) a',
    placeMulR_congr_word _ (oldWord_adjoinedSort F O (Fintype.card J)) k hk' hk'' _ _ hc'']
  have ez : (Equiv.cast (congrArg (F.toFrob.sum G M).word (oldWord_adjoinedSort F O (Fintype.card J))))
      ((tupWord F G M (adjoinedSort F O (Fintype.card J))).symm z) = _ :=
    adjoinedWordEquiv_eq F G M O (Fintype.card J) z
  have ez' : (Equiv.cast (congrArg (F.toFrob.sum G M).word (oldWord_adjoinedSort F O (Fintype.card J))))
      ((tupWord F G M (adjoinedSort F O (Fintype.card J))).symm z') = _ :=
    adjoinedWordEquiv_eq F G M O (Fintype.card J) z'
  simp only [submatrix_apply]
  rw [ez, ez', (F.toFrob.sum G M).placeMulR_append_left_apply _ _ k hu hk'' _ hc hc'']
  refine Finset.sum_congr rfl fun a₃ _ => congrArg₂ (· * ·) rfl ?_
  rw [(F.toFrob.sum G M).crossBackCol_eq_pass,
    Finset.sum_eq_single (oldPoint F G M _ a') (fun b _ hb => by rw [pointInd_of_ne hb, mul_zero])
      (fun h' => absurd (Finset.mem_univ _) h'), pointInd_self, mul_one]
  exact crossBackPass_pairs F G M _ (Fintype.card J) a₃ _ _ a'

end Adjoined

section PresMidRight

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The coordinates of the old word followed by a word of new codes carry a Kronecker product of maps of the two
words** to the Kronecker product of the maps on the tuples and on the coordinates of the new codes. -/
theorem presMidEquiv_kron (ts : List τ)
    (Lu : Matrix ((F.toFrob.sum G M).word (oldWord τ O.sort)) ((F.toFrob.sum G M).word (oldWord τ O.sort)) ℂ)
    (Rn : Matrix ((F.toFrob.sum G M).word (ts.map Sum.inr)) ((F.toFrob.sum G M).word (ts.map Sum.inr)) ℂ) :
    ofEquiv ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (ts.map Sum.inr)).trans
        ((tupWord F G M O.sort).prodCongr ((Equiv.cast (congrArg (F.toFrob.sum G M).word
          (rfl : ts.map Sum.inr = ts.map Sum.inr))).trans (wordMapInr F G M ts)))) * wordKron Lu Rn =
      ((Lu.submatrix (tupWord F G M O.sort).symm (tupWord F G M O.sort).symm) ⊗ₖ
        Rn.submatrix (wordMapInr F G M ts).symm (wordMapInr F G M ts).symm) *
      ofEquiv ((wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort) (ts.map Sum.inr)).trans
        ((tupWord F G M O.sort).prodCongr ((Equiv.cast (congrArg (F.toFrob.sum G M).word
          (rfl : ts.map Sum.inr = ts.map Sum.inr))).trans (wordMapInr F G M ts)))) := by
  rw [ofEquiv_mul, mul_ofEquiv]
  ext ⟨o, g⟩ x
  obtain ⟨x₁, x₂, rfl⟩ : ∃ a b, x = (wordAppend (fun y => ((F.toFrob.sum G M).code y).H) (oldWord τ O.sort)
      (ts.map Sum.inr)).symm (a, b) := ⟨_, _, (Equiv.symm_apply_apply _ x).symm⟩
  simp only [submatrix_apply, id, kroneckerMap_apply, wordKron, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_apply, Equiv.prodCongr_symm, Prod.map_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    Equiv.cast_refl, Equiv.refl_apply, Equiv.refl_symm]

/-- **The isometries of the new codes absorb the identity of the word**, as their projections onto the codes. -/
theorem listEmb_wordProj : ∀ ts : List τ,
    listEmb emb ts * ((F.toFrob.sum G M).wordProj (ts.map Sum.inr)).submatrix (wordMapInr F G M ts).symm
      (wordMapInr F G M ts).symm = listEmb (fun t => emb t * (G.code t).P) ts
  | [] => by
    have : Unique (G.word ([] : List τ)) := inferInstanceAs (Unique Unit)
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_unique]
    exact mul_one (1 : ℂ)
  | t :: ts => by
    have e : ((F.toFrob.sum G M).wordProj ((t :: ts).map Sum.inr)).submatrix (wordMapInr F G M (t :: ts)).symm
        (wordMapInr F G M (t :: ts)).symm = (G.code t).P ⊗ₖ ((F.toFrob.sum G M).wordProj (ts.map Sum.inr)).submatrix
          (wordMapInr F G M ts).symm (wordMapInr F G M ts).symm := by
      ext ⟨h', g'⟩ ⟨h, g⟩
      exact wordProj_mapCons_apply F G M t ts h' _ h _
    rw [e]
    show (emb t ⊗ₖ listEmb emb ts) * ((G.code t).P ⊗ₖ ((F.toFrob.sum G M).wordProj (ts.map Sum.inr)).submatrix
      (wordMapInr F G M ts).symm (wordMapInr F G M ts).symm) =
      (emb t * (G.code t).P) ⊗ₖ listEmb (fun t => emb t * (G.code t).P) ts
    rw [← mul_kronecker_mul, listEmb_wordProj ts]

/-- **The presentation on the pairs of a list absorbs the identity of the word**, as the presentation with the
isometries projected onto the codes. -/
theorem presMid_wordProj (ts : List τ) (nw : List (Bool ⊕ τ)) (hnw : nw = ts.map Sum.inr) :
    presMid F G M O Pcar emb lw eI ts nw hnw * (F.toFrob.sum G M).wordProj (oldWord τ O.sort ++ nw) =
      presMid F G M O Pcar (fun t => emb t * (G.code t).P) lw eI ts nw hnw := by
  subst hnw
  unfold presMid
  rw [Matrix.mul_assoc, (F.toFrob.sum G M).wordProj_append, presMidEquiv_kron, wordProj_oldWord,
    submatrix_one_equiv, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc,
    listEmb_wordProj]

/-- A map of the second factor intertwined by `N`, beside a map of the first factor, passes `1 ⊗ N`. -/
theorem kron_comm_step {A B C E : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
    (Lu : Matrix A A ℂ) (N : Matrix B C ℂ) (CB : Matrix C C ℂ) (S : Matrix B B ℂ) (Q : Matrix (A × C) E ℂ)
    (h : N * CB = S * N) :
    ((1 : Matrix A A ℂ) ⊗ₖ N) * ((Lu ⊗ₖ CB) * Q) = (Lu ⊗ₖ S) * (((1 : Matrix A A ℂ) ⊗ₖ N) * Q) :=
  calc ((1 : Matrix A A ℂ) ⊗ₖ N) * ((Lu ⊗ₖ CB) * Q) = (((1 : Matrix A A ℂ) ⊗ₖ N) * (Lu ⊗ₖ CB)) * Q :=
        (Matrix.mul_assoc _ _ _).symm
    _ = (((1 : Matrix A A ℂ) * Lu) ⊗ₖ (N * CB)) * Q := by rw [mul_kronecker_mul]
    _ = ((Lu * (1 : Matrix A A ℂ)) ⊗ₖ (S * N)) * Q := by rw [Matrix.one_mul, Matrix.mul_one, h]
    _ = ((Lu ⊗ₖ S) * ((1 : Matrix A A ℂ) ⊗ₖ N)) * Q := by rw [mul_kronecker_mul]
    _ = (Lu ⊗ₖ S) * (((1 : Matrix A A ℂ) ⊗ₖ N) * Q) := Matrix.mul_assoc _ _ _

/-- **The presentation on the pairs of a list carries the right multiplication at an old place** to the sum, over the
point of the old code passed back through the new word, of the right multiplication of the old word by that point
beside the old code passing back through the regrouped list. -/
theorem presMid_placeMulR_old (hm : RelMixOpened F G M Pcar emb lw eI) (ts : List τ) (nw : List (Bool ⊕ τ))
    (hnw : nw = ts.map Sum.inr) (k : ℕ) (hu : k < (oldWord τ O.sort).length)
    (hku : k < (oldWord τ O.sort ++ nw).length) (b : Bool) (hc : (oldWord τ O.sort).get ⟨k, hu⟩ = Sum.inl b)
    (hcu : (oldWord τ O.sort ++ nw).get ⟨k, hku⟩ = Sum.inl b) (a : F.X b) :
    presMid F G M O Pcar (fun t => emb t * (G.code t).P) lw eI ts nw hnw *
        (F.toFrob.sum G M).placeMulR (oldWord τ O.sort ++ nw) ⟨k, hku⟩ (Sum.inl b) hcu
          (pointInd (oldPoint F G M b a)) =
      (∑ a₃, ((F.toFrob.sum G M).placeMulR (oldWord τ O.sort) ⟨k, hu⟩ (Sum.inl b) hc
          (fun x => if x = a₃ then 1 else 0)).submatrix (tupWord F G M O.sort).symm (tupWord F G M O.sort).symm ⊗ₖ
        strandBlock (regroupPassV lw (codeCarrier F b) (oldCellPass F Pcar b) ts) ((oldPoint F G M b).symm a₃) a) *
      presMid F G M O Pcar (fun t => emb t * (G.code t).P) lw eI ts nw hnw := by
  subst hnw
  have hCB : ∀ a₃, (Matrix.of fun x₂ z₂ => (F.toFrob.sum G M).crossBackCol (Sum.inl b) (ts.map Sum.inr)
      (pointInd (oldPoint F G M b a)) ((wordHeadEquiv _ (Sum.inl b) (ts.map Sum.inr)).symm (a₃, x₂)) z₂).submatrix
      (wordMapInr F G M ts).symm (wordMapInr F G M ts).symm =
      strandBlock (listSrc (mixBack F G M b) ts) ((oldPoint F G M b).symm a₃) a := by
    intro a₃
    ext x z
    simp only [submatrix_apply, of_apply]
    rw [(F.toFrob.sum G M).crossBackCol_eq_pass, Finset.sum_eq_single (oldPoint F G M b a)
      (fun b' _ hb => by rw [pointInd_of_ne hb, mul_zero]) (fun h' => absurd (Finset.mem_univ _) h'), pointInd_self,
      mul_one]
    refine (crossBackPass_newWord F G M b ts ((oldPoint F G M b).symm a₃) _ _ a).trans ?_
    simp only [Equiv.apply_symm_apply]
    rfl
  have hK : ∀ a₃, strandBlock (regroupPassV lw (codeCarrier F b) (oldCellPass F Pcar b) ts)
      ((oldPoint F G M b).symm a₃) a * (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts) =
      (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts) *
        strandBlock (listSrc (mixBack F G M b) ts) ((oldPoint F G M b).symm a₃) a :=
    fun a₃ => (matrixPassNatural_iff_strand _ _ _).mp (oldStrand_natural F G M Pcar emb lw eI hm b ts) _ a
  rw [(F.toFrob.sum G M).placeMulR_append_left _ _ k hu hku _ hc hcu, Matrix.mul_sum]
  refine Eq.trans ?_ (Matrix.sum_mul _ _ _).symm
  refine Finset.sum_congr rfl fun a₃ _ => ?_
  refine (Matrix.mul_assoc _ _ _).trans ?_
  refine (congrArg (((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
    (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts)) * ·)
    (presMidEquiv_kron F G M O ts _ _)).trans ?_
  refine (congrArg (fun X => ((1 : Matrix (F.Tup O.sort) (F.Tup O.sort) ℂ) ⊗ₖ
    (regroupMat Pcar I lw eI ts * listEmb (fun t => emb t * (G.code t).P) ts)) * ((_ ⊗ₖ X) * _))
    (hCB a₃)).trans ?_
  exact kron_comm_step _ _ _ _ _ (hK a₃).symm

end PresMidRight

/-- The right multiplication by a vector at a place, along an equality of places. -/
theorem placeMulR_congr_place {ρ : Type} [Fintype ρ] [DecidableEq ρ] (Φ : FrobCodeFamily ρ) (l : List ρ)
    {p p' : Fin l.length} (hp : p = p') (c : ρ) (h : l.get p = c) (h' : l.get p' = c) (ξ : (Φ.code c).H → ℂ) :
    Φ.placeMulR l p c h ξ = Φ.placeMulR l p' c h' ξ := by
  subst hp
  rfl

section RightOldCarried

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- **The permutation of the places carries the right multiplication of the frame word by a vector of an old code at
a place** to that of the word with the old points first, at the image place. -/
theorem permDiag_old_commR (k : ℕ) (hku : k < (oldWord τ O.sort ++ newWord F G M C).length) (b : Bool)
    (hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ = Sum.inl b)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) = Sum.inl b)
    (ξ : ((F.toFrob.sum G M).code (Sum.inl b)).H → ℂ) :
    mat (framePermDiag F G M C O) *
        (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) (Sum.inl b) hfw ξ =
      (F.toFrob.sum G M).placeMulR (oldWord τ O.sort ++ newWord F G M C) ⟨k, hku⟩ (Sum.inl b) hcu ξ *
        mat (framePermDiag F G M C O) := by
  have hv : (oldWord τ O.sort ++ newWord F G M C).get ((placesOld F G M C O).symm.symm
      ((placesOld F G M C O).symm ⟨k, hku⟩)) = Sum.inl b := by
    rw [Equiv.symm_symm, Equiv.apply_symm_apply]
    exact hcu
  rw [framePermDiag, (F.toFrob.sum G M).placeMulR_permDiag _ _ _ _ _ _ hfw hv,
    show ((F.toFrob.sum G M).code (Sum.inl b)).P *ᵥ ξ = ξ from Matrix.one_mulVec ξ,
    placeMulR_congr_place _ _ (show (placesOld F G M C O).symm.symm ((placesOld F G M C O).symm ⟨k, hku⟩) =
      ⟨k, hku⟩ by rw [Equiv.symm_symm, Equiv.apply_symm_apply]) _ hv hcu]

/-- **The presentation absorbs the identity of the frame word**, as the presentation with the isometries projected
onto the codes. -/
theorem adjoinedPresentProd_proj :
    adjoinedPresentProd F G M C O Pcar emb lw eI =
      adjoinedPresentProd F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI := by
  have h1 : presMid F G M O Pcar emb lw eI (newSorts F G M C) (newWord F G M C) (newWord_eq_map F G M C) *
      mat (framePermDiag F G M C O) =
      presMid F G M O Pcar (fun t => emb t * (G.code t).P) lw eI (newSorts F G M C) (newWord F G M C)
        (newWord_eq_map F G M C) * mat (framePermDiag F G M C O) := by
    conv_lhs => rw [← (F.toFrob.sum G M).wordProj_mul (mat_isDiagram (framePermDiag F G M C O))]
    rw [← Matrix.mul_assoc, presMid_wordProj]
  rw [adjoinedPresentProd_eq_pre, adjoinedPresentProd_eq_pre, presentPre_eq_presMid, presentPre_eq_presMid,
    Matrix.mul_assoc, Matrix.mul_assoc, h1]

/-- The places of the new word, on the numbering of the new points. -/
theorem equivFin_newPlaces (i : Fin (newSorts F G M C).length) :
    C.newEnum (newPlaces F G M C i) = Fin.cast List.length_ofFn i := by
  show C.newEnum (C.newEnum.symm (finCongr List.length_ofFn i)) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- **The points at the old slots of the adjoined frame act from the right through the presentation** (Lemma 15.17:
the right K′-action is the inverse passage of K′): the point at an old slot, passing back through the cell word of
the new points and multiplying the adjoined frame from the right, is carried by the presentation to the right
multiplication of the frame word by the point at the place of the slot. -/
theorem presentFrame_rightMul_old (hm : RelMixOpened F G M Pcar emb lw eI)
    (k : Fin (O.n + 2 * Fintype.card (Σ t, C.X (Sum.inr t)) + 2)) (hk : (k : ℕ) < O.n + 2)
    (hku : (k : ℕ) < (oldWord τ O.sort ++ newWord F G M C).length)
    (hfw : C.frameWord.get ((placesOld F G M C O).symm ⟨k, hku⟩) =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
    (a : F.X (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) :
    (∑ a', rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a') ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar (newCellWord F G M C lw)).pass
          (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) a a')ᴴ) *
      adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI =
    adjoinedPresent F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI *
      (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
        (pointInd (oldPoint F G M _ a)) := by
  have hu : (k : ℕ) < (oldWord τ O.sort).length := by
    rw [sortWord_length]
    exact hk
  have hc : (oldWord τ O.sort).get ⟨k, hu⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) :=
    (sortWord_get (fun j => (Sum.inl (O.sort j) : Bool ⊕ τ)) ⟨k, hk⟩).trans
      (congrArg Sum.inl (adjoinedSort_old F O _ k hk k.isLt).symm)
  have hcu : (oldWord τ O.sort ++ newWord F G M C).get ⟨k, hku⟩ =
      Sum.inl (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k) := by
    rw [List.get_eq_getElem, List.getElem_append_left hu]
    exact hc
  set Z := ∑ a₃, ((F.toFrob.sum G M).placeMulR (oldWord τ O.sort) ⟨k, hu⟩ _ hc
          (fun x => if x = a₃ then 1 else 0)).submatrix (tupWord F G M O.sort).symm (tupWord F G M O.sort).symm ⊗ₖ
        strandBlock (regroupPassV lw (codeCarrier F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k))
          (oldCellPass F Pcar (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) (newSorts F G M C))
          ((oldPoint F G M _).symm a₃) a with hZ
  set e1 := ((Equiv.refl (F.Tup O.sort)).prodCongr (((newPlaces F G M C).arrowCongr
        (Equiv.refl (F.X false × F.X true))).prodCongr (Equiv.refl (Fine.wordTy Yl (newCellWord F G M C lw))))).trans
        (Equiv.prodAssoc _ _ _).symm with he1
  have hB : presentPre F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI *
      (F.toFrob.sum G M).placeMulR (oldWord τ O.sort ++ newWord F G M C) ⟨k, hku⟩ _ hcu
        (pointInd (oldPoint F G M _ a)) =
      Z.submatrix e1.symm e1.symm * presentPre F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI := by
    rw [presentPre_eq_presMid, Matrix.mul_assoc,
      presMid_placeMulR_old F G M O Pcar emb lw eI hm (newSorts F G M C) (newWord F G M C) (newWord_eq_map F G M C)
        k hu hku _ hc hcu a, ← Matrix.mul_assoc, ofEquiv_mul_conj, Matrix.mul_assoc]
  have hD : (∑ a', rightMulM (F.frameMul (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
        (slotPoint F (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) k a') ⊗ₖ
        (passageBlock ((Fine.wordCar Pcar (newCellWord F G M C lw)).pass
          (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))) k)) a a')ᴴ) =
      (Z.submatrix e1.symm e1.symm).submatrix (Prod.map (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id)
        (Prod.map (adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum) id) := by
    ext ⟨z, w⟩ ⟨z', w'⟩
    rw [hZ, he1]
    simp only [Matrix.sum_apply, kroneckerMap_apply, submatrix_apply, Prod.map_apply, id, Equiv.symm_trans_apply,
      Equiv.prodAssoc_apply, Prod.map_fst, Prod.map_snd, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Function.comp_apply,
      Equiv.symm_symm, adjoinedTupEquivOf, Equiv.trans_apply, equivFin_newPlaces,
      rightMulM_adjoined_old F G M O (Σ t, C.X (Sum.inr t)) k hu hc, Matrix.conjTranspose_apply, strandBlock,
      regroupPassV, successiveCablePassage, passageBlock, Matrix.mul_apply, slotPairsPass_cast]
    have hg : ∀ f : Fin (Fintype.card (Σ t, C.X (Sum.inr t))) → F.X false × F.X true,
        ((newPlaces F G M C).symm.arrowCongr (Equiv.refl (F.X false × F.X true)))
          ((C.newEnum.symm.arrowCongr (Equiv.refl (F.X false × F.X true))) f) =
        fun i => f (Fin.cast List.length_ofFn i) := by
      intro f
      funext i
      show f (C.newEnum (newPlaces F G M C i)) = _
      rw [equivFin_newPlaces]
    simp only [hg, slotPairsPass_cast]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hD]
  show (Z.submatrix e1.symm e1.symm).submatrix
      ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _))
      ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) *
      (adjoinedPresentProd F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI).submatrix
        ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) id =
    (adjoinedPresentProd F G M C O Pcar (fun t => emb t * (G.code t).P) lw eI).submatrix
        ⇑((adjoinedTupEquivOf F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl _)) id *
      (F.toFrob.sum G M).placeMulR C.frameWord ((placesOld F G M C O).symm ⟨k, hku⟩) _ hfw
        (pointInd (oldPoint F G M _ a))
  rw [submatrix_mul_equiv]
  conv_rhs => rw [submatrix_id_mul_right, adjoinedPresentProd_eq_pre, Matrix.mul_assoc,
    permDiag_old_commR F G M C O k hku _ hcu hfw, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  rw [adjoinedPresentProd_eq_pre]

end RightOldCarried

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
