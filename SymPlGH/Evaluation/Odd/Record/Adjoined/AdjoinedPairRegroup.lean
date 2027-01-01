module

public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPairDefs
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentLaws
public import SymPlGH.Evaluation.Odd.Codes.PassageAnnihilator

/-!
# The regrouping of the opened new codes, letter by letter, and the relations of the images of the pairs in the opened
coordinates (Section 15)

Lemmas 13.19 and 15.17.

* `regroupHead`, `regroupMat_cons_apply`: the regrouping of a list with a first code is its head (the later pairs
  passing back through the cell word of the first code) after the opened first code beside the regrouping of the rest;
* `FrameChain.regPres`: the regrouping of the opened codes of a word in the new codes, on the coordinates of the word
  in the codes of both families, cut to the codes; `FrameChain.regPres_cons_apply`, `FrameChain.regPres_wordProj`;
* `FrameChain.relLeft_opened`, `FrameChain.relCross_opened`: the relations `RelLeft` and `RelCross` in the opened
  coordinates of the codes, cut to the codes;
* `FrameChain.openedPassPair_adj_apply`, `FrameChain.slotPairsMerge_lhs_apply`, `FrameChain.slotPairsMerge_rhs_apply`:
  the passages of the pairs on the points.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame
open SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply ofEquiv_mul mul_ofEquiv ofEquiv_adj ofEquiv_trans
  ofEquiv_refl)
open scoped Matrix Kronecker

section RegroupEntries

variable {F : CodeFamily Bool} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pcar : ∀ a, F.Carrier (Yl a)) {τ : Type} (I : τ → Type) [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- The points of the pairs of a list with a first code. -/
def pairsCons (t : τ) (ts : List τ) :
    (Fin (ts.length + 1) → F.X false × F.X true) ≃ (Fin (t :: ts).length → F.X false × F.X true) :=
  Equiv.refl _

/-- The points of the cell word of a list with a first code. -/
def regWordCons (t : τ) (ts : List τ) :
    Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts) ≃ Fine.wordTy Yl (regroupWord lw (t :: ts)) :=
  Equiv.refl _

/-- **The head of the regrouping of a list with a first code**: the pairs of the later codes pass back through the
cell word of the first code. -/
def regroupHead (t : τ) (ts : List τ) :
    Matrix ((Fin (ts.length + 1) → F.X false × F.X true) × (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts)))
      (((F.X false × F.X true) × Fine.wordTy Yl (lw t)) ×
        ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))) ℂ :=
  ofEquiv (((Equiv.refl (F.X false × F.X true)).prodCongr
      (Equiv.prodAssoc (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (lw t))
        (Fine.wordTy Yl (regroupWord lw ts)))).trans
      ((Equiv.prodAssoc (F.X false × F.X true) (Fin ts.length → F.X false × F.X true)
        (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts))).symm.trans
        ((Fin.consEquiv fun _ : Fin (ts.length + 1) => F.X false × F.X true).prodCongr
          (Equiv.refl (Fine.wordTy Yl (lw t) × Fine.wordTy Yl (regroupWord lw ts)))))) *
    ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ
      ((slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length)ᴴ ⊗ₖ
        (1 : Matrix (Fine.wordTy Yl (regroupWord lw ts)) (Fine.wordTy Yl (regroupWord lw ts)) ℂ))) *
    ofEquiv ((Equiv.prodAssoc (F.X false × F.X true) (Fine.wordTy Yl (lw t))
        ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))).trans
      ((Equiv.refl (F.X false × F.X true)).prodCongr (Equiv.prodAssoc (Fine.wordTy Yl (lw t))
        (Fin ts.length → F.X false × F.X true) (Fine.wordTy Yl (regroupWord lw ts))).symm))

/-- Entrywise formula for the regrouping of the head code. -/
theorem regroupHead_apply (t : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true)
    (w₁ : Fine.wordTy Yl (lw t)) (w' : Fine.wordTy Yl (regroupWord lw ts)) (q : F.X false × F.X true)
    (w₂ : Fine.wordTy Yl (lw t)) (g₂ : Fin ts.length → F.X false × F.X true) (w₃ : Fine.wordTy Yl (regroupWord lw ts)) :
    regroupHead Pcar lw t ts (f, (w₁, w')) ((q, w₂), (g₂, w₃)) =
      (if f 0 = q then 1 else 0) * star (slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length (w₂, g₂) (Fin.tail f, w₁)) *
        (if w' = w₃ then 1 else 0) := by
  rw [regroupHead, Matrix.mul_assoc, ofEquiv_mul, Matrix.submatrix_apply, mul_ofEquiv, Matrix.submatrix_apply]
  simp only [kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply,
    Equiv.refl_symm, Equiv.refl_apply, Fin.consEquiv_symm_apply, Equiv.trans_apply, Prod.map_apply, id]
  ring

/-- **The regrouping of a list with a first code**, on the points: the later pairs pass back through the cell word of
the first code. -/
theorem regroupMat_cons_apply (t : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true)
    (w₁ : Fine.wordTy Yl (lw t)) (w' : Fine.wordTy Yl (regroupWord lw ts)) (i₁ : I t) (i' : wordOf I ts) :
    regroupMat Pcar I lw eI (t :: ts) (pairsCons t ts f, regWordCons lw t ts (w₁, w'))
        ((wordHeadEquiv I t ts).symm (i₁, i')) =
      ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length (w₂, g₂) (Fin.tail f, w₁)) *
        (ofEquiv (eI t) (f 0, w₂) i₁ * regroupMat Pcar I lw eI ts (g₂, w') i') := by
  show (regroupHead Pcar lw t ts * (ofEquiv (eI t) ⊗ₖ regroupMat Pcar I lw eI ts)) (f, (w₁, w')) (i₁, i') = _
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, regroupHead_apply, kroneckerMap_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

end RegroupEntries

namespace FrameChain

section RegPres

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))

/-- The points of a word of new letters with a first letter. -/
def mapCons (t : τ) (ts : List τ) :
    (G.code t).H × (F.toFrob.sum G M).word (ts.map Sum.inr) ≃ (F.toFrob.sum G M).word ((t :: ts).map Sum.inr) :=
  Equiv.refl _

/-- The embedding of a list of codes headed by `t` is the product of the embedding of `t` and that of the tail,
entrywise. -/
theorem listEmb_cons_apply (t : τ) (ts : List τ) (i₁ : I t) (i' : wordOf I ts) (h : (G.code t).H)
    (g : G.word ts) :
    listEmb emb (t :: ts) ((wordHeadEquiv I t ts).symm (i₁, i'))
        ((wordHeadEquiv (fun t => (G.code t).H) t ts).symm (h, g)) = emb t i₁ h * listEmb emb ts i' g :=
  rfl

/-- The point of the new-code word of `t :: ts` is the head point followed by the point of the tail. -/
theorem wordMapInr_cons_apply (t : τ) (ts : List τ) (h : (G.code t).H) (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    wordMapInr F G M (t :: ts) (mapCons F G M t ts (h, v)) =
      (wordHeadEquiv (fun t => (G.code t).H) t ts).symm (h, wordMapInr F G M ts v) :=
  rfl

/-- Entrywise formula for the word projection of a new-code word with a head code. -/
theorem wordProj_mapCons_apply (t : τ) (ts : List τ) (h' : (G.code t).H)
    (v' : (F.toFrob.sum G M).word (ts.map Sum.inr)) (h : (G.code t).H) (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    (F.toFrob.sum G M).wordProj ((t :: ts).map Sum.inr) (mapCons F G M t ts (h', v')) (mapCons F G M t ts (h, v)) =
      (G.code t).P h' h * (F.toFrob.sum G M).wordProj (ts.map Sum.inr) v' v :=
  rfl

/-- **The regrouping of the opened codes of a list with a first code, on the codes**, on the points. -/
theorem regroupList_cons_apply (t : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true)
    (w₁ : Fine.wordTy Yl (lw t)) (w' : Fine.wordTy Yl (regroupWord lw ts)) (h₁ : (G.code t).H) (g : G.word ts) :
    (regroupMat Pcar I lw eI (t :: ts) * listEmb emb (t :: ts)) (pairsCons t ts f, regWordCons lw t ts (w₁, w'))
        ((wordHeadEquiv (fun t => (G.code t).H) t ts).symm (h₁, g)) =
      ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length (w₂, g₂) (Fin.tail f, w₁)) *
        ((ofEquiv (eI t) * emb t) (f 0, w₂) h₁ * (regroupMat Pcar I lw eI ts * listEmb emb ts) (g₂, w') g) := by
  rw [Matrix.mul_apply, sum_wordOf_cons]
  simp only [regroupMat_cons_apply, listEmb_cons_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine (sum_swap22 _).trans (Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun g₂ _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i₁ _ => ?_))
  ring

/-- **The regrouping of the opened codes of a word in the new codes**, on the coordinates of the word in the codes of
both families, cut to the codes. -/
def regPres (ts : List τ) :
    Matrix ((Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))
      ((F.toFrob.sum G M).word (ts.map Sum.inr)) ℂ :=
  regroupMat Pcar I lw eI ts * listEmb emb ts * ofEquiv (wordMapInr F G M ts) *
    (F.toFrob.sum G M).wordProj (ts.map Sum.inr)

/-- Entrywise formula for the regrouped presentation of a list of new codes. -/
theorem regPres_apply (ts : List τ) (r : (Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))
    (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    regPres F G M Pcar emb lw eI ts r v =
      ∑ v₁, (regroupMat Pcar I lw eI ts * listEmb emb ts) r (wordMapInr F G M ts v₁) *
        (F.toFrob.sum G M).wordProj (ts.map Sum.inr) v₁ v := by
  rw [regPres, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v₁ _ => ?_
  rw [mul_ofEquiv, Matrix.submatrix_apply, id]

/-- **The regrouping of the opened codes of a list with a first code**, on the points: the later pairs pass back
through the cell word of the first code. -/
theorem regPres_cons_apply (t : τ) (ts : List τ) (f : Fin (ts.length + 1) → F.X false × F.X true)
    (w₁ : Fine.wordTy Yl (lw t)) (w' : Fine.wordTy Yl (regroupWord lw ts)) (h : (G.code t).H)
    (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    regPres F G M Pcar emb lw eI (t :: ts) (pairsCons t ts f, regWordCons lw t ts (w₁, w'))
        (mapCons F G M t ts (h, v)) =
      ∑ w₂, ∑ g₂, star (slotPairsPass (Fine.wordCar Pcar (lw t)) ts.length (w₂, g₂) (Fin.tail f, w₁)) *
        ((ofEquiv (eI t) * emb t * (G.code t).P) (f 0, w₂) h * regPres F G M Pcar emb lw eI ts (g₂, w') v) := by
  rw [regPres_apply, ← (mapCons F G M t ts).sum_comp, Fintype.sum_prod_type]
  simp only [wordMapInr_cons_apply, regroupList_cons_apply, wordProj_mapCons_apply, regPres_apply,
    Matrix.mul_apply (M := ofEquiv (eI t) * emb t), Finset.sum_mul, Finset.mul_sum]
  refine (sum_swap22 _).trans (Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun g₂ _ =>
    Finset.sum_comm.trans (Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun h₁ _ => ?_))
  ring

/-- **The regrouping on the codes absorbs the identity of the word.** -/
theorem regPres_wordProj (ts : List τ)
    (r : (Fin ts.length → F.X false × F.X true) × Fine.wordTy Yl (regroupWord lw ts))
    (v : (F.toFrob.sum G M).word (ts.map Sum.inr)) :
    ∑ v₁, regPres F G M Pcar emb lw eI ts r v₁ * (F.toFrob.sum G M).wordProj (ts.map Sum.inr) v₁ v =
      regPres F G M Pcar emb lw eI ts r v := by
  have e := congrFun (congrFun (show regPres F G M Pcar emb lw eI ts * (F.toFrob.sum G M).wordProj (ts.map Sum.inr) =
    regPres F G M Pcar emb lw eI ts by
      rw [regPres, Matrix.mul_assoc, (F.toFrob.sum G M).wordProj_mul ((F.toFrob.sum G M).isDiagram_wordProj _)]) r) v
  rw [Matrix.mul_apply] at e
  exact e

end RegPres

end FrameChain

section Perm

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]

/-- The permutation matrix of `e` tensored with an identity is the permutation matrix of `e × id`. -/
theorem ofEquiv_kron_one (e : A ≃ B) :
    ofEquiv e ⊗ₖ (1 : Matrix C C ℂ) = ofEquiv (e.prodCongr (Equiv.refl C)) := by
  ext ⟨b, c⟩ ⟨a, c'⟩
  simp only [kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, Prod.mk.injEq]
  by_cases h1 : b = e a <;> by_cases h2 : c = c' <;> simp [h1, h2]

/-- An identity tensored with the permutation matrix of `e` is the permutation matrix of `id × e`. -/
theorem one_kron_ofEquiv (e : A ≃ B) :
    (1 : Matrix C C ℂ) ⊗ₖ ofEquiv e = ofEquiv ((Equiv.refl C).prodCongr e) := by
  ext ⟨c, b⟩ ⟨c', a⟩
  simp only [kroneckerMap_apply, ofEquiv_apply, Matrix.one_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
    Prod.map_apply, Prod.mk.injEq]
  by_cases h1 : b = e a <;> by_cases h2 : c = c' <;> simp [h1, h2]

/-- A permutation matrix times its adjoint is the identity. -/
theorem ofEquiv_mul_adj (e : A ≃ B) : ofEquiv e * (ofEquiv e)ᴴ = 1 := by
  rw [ofEquiv_adj, ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl]

end Perm

/-- A projection beside the identity, through the unit in front. -/
theorem one_kron_mul_insertLeftUnit {X : Type} [Fintype X] [DecidableEq X] (P : Matrix X X ℂ) (a : Matrix X Unit ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ P) * insertLeftUnit a = insertLeftUnit a * P := by
  ext ⟨x₁, x₂⟩ y
  simp only [insertLeftUnit, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type, id,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
  ring

namespace FrameChain

section Rel

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  (rel : ∀ t, Matrix (G.code t).H (F.X false × F.X true) ℂ)

/-- **The product of a code with the image of a point in front**, on the code. -/
theorem mulGen_rel_eq (hP : ∀ t, (G.code t).P * rel t = rel t) (t : τ) (p : F.X false × F.X true) :
    (G.code t).P * (G.code t).m * ((G.code t).P ⊗ₖ (G.code t).P) *
        insertLeftUnit (Matrix.of fun h (_ : Unit) => rel t h p) =
      (G.code t).P * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) * (G.code t).P := by
  set c : Matrix (G.code t).H Unit ℂ := Matrix.of fun h (_ : Unit) => rel t h p with hc
  have ecol : c = (G.code t).P * c := by
    rw [hc]
    ext h u
    have := congrFun (congrFun (hP t) h) p
    simp only [Matrix.mul_apply, Matrix.of_apply] at this ⊢
    exact this.symm
  have split : (G.code t).P ⊗ₖ (G.code t).P =
      ((G.code t).P ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
        ((1 : Matrix (G.code t).H (G.code t).H ℂ) ⊗ₖ (G.code t).P) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  calc (G.code t).P * (G.code t).m * ((G.code t).P ⊗ₖ (G.code t).P) * insertLeftUnit c
      = (G.code t).P * ((G.code t).m * (((G.code t).P ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
          (((1 : Matrix (G.code t).H (G.code t).H ℂ) ⊗ₖ (G.code t).P) * insertLeftUnit c))) := by
        rw [split]
        simp only [Matrix.mul_assoc]
    _ = (G.code t).P * ((G.code t).m * (((G.code t).P ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
          (insertLeftUnit c * (G.code t).P))) := by
        rw [one_kron_mul_insertLeftUnit]
    _ = (G.code t).P * ((G.code t).m * (insertLeftUnit ((G.code t).P * c) * (G.code t).P)) := by
        rw [← Matrix.mul_assoc ((G.code t).P ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)), ← insertLeftUnit_proj]
    _ = (G.code t).P * frobeniusLeftAction (G.code t).m c * (G.code t).P := by
        rw [← ecol, frobeniusLeftAction]
        simp only [Matrix.mul_assoc]

/-- **The left multiplication by the image of a point, in the opened coordinates** (from `RelLeftOn`, at a code
satisfying `B`). -/
theorem relLeft_opened {B : τ → Prop} (hRL : RelLeftOn F G emb lw eI rel B) (t : τ) (hB : B t)
    (p : F.X false × F.X true) :
    ofEquiv (eI t) * emb t * (G.code t).P *
        ((G.code t).P * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) * (G.code t).P) =
      (pairLeftMul F p ⊗ₖ (1 : Matrix (Fine.wordTy Yl (lw t)) (Fine.wordTy Yl (lw t)) ℂ)) *
        (ofEquiv (eI t) * emb t * (G.code t).P) := by
  have hPL : (G.code t).P * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) =
      frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) := by
    rw [frobeniusLeftAction, ← Matrix.mul_assoc, (G.code t).supp.output]
  calc ofEquiv (eI t) * emb t * (G.code t).P *
        ((G.code t).P * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p) * (G.code t).P)
      = ofEquiv (eI t) * (emb t * (((G.code t).P * (G.code t).P) *
          frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p))) * (G.code t).P := by
        simp only [Matrix.mul_assoc]
    _ = ofEquiv (eI t) * (emb t * frobeniusLeftAction (G.code t).m (Matrix.of fun h (_ : Unit) => rel t h p)) *
          (G.code t).P := by
        rw [(G.code t).idem, hPL]
    _ = (ofEquiv (eI t) * (ofEquiv (eI t))ᴴ) * (pairLeftMul F p ⊗ₖ
          (1 : Matrix (Fine.wordTy Yl (lw t)) (Fine.wordTy Yl (lw t)) ℂ)) *
          (ofEquiv (eI t) * emb t * ((G.code t).P * (G.code t).P)) := by
        rw [hRL t hB p]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [ofEquiv_mul_adj, Matrix.one_mul, (G.code t).idem]

/-- **The image of a pair passing an opened new code, in the opened coordinates** (from `RelCross`). -/
theorem relCross_opened (hRC : RelCross F G Pcar emb lw eI rel) (hP : ∀ t, (G.code t).P * rel t = rel t)
    (t₀ t : τ) :
    ((ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
        (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) * (rel t ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) =
      ((1 : Matrix ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀))
          ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) ℂ) ⊗ₖ rel t) *
        (openedPassPair F Pcar (lw t₀))ᴴ *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ
          (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P)) := by
  have hsupp := FrobCodeFamily.T_support G t t₀
  have k1 : (ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ) =
      (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
        (emb t₀ ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
        ((G.code t₀).P ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have k2 : ((G.code t₀).P ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
      (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) = G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P) := by
    rw [hsupp, ← Matrix.mul_assoc, ← mul_kronecker_mul, (G.code t₀).idem, Matrix.one_mul]
  have k3 : G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P) * (rel t ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) =
      G.T t t₀ * (rel t ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (G.code t₀).P) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul, hP t]
    simp only [Matrix.mul_one, Matrix.one_mul]
  have k4 : (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
      ((1 : Matrix (I t₀) (I t₀) ℂ) ⊗ₖ rel t) =
      ((1 : Matrix ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀))
          ((F.X false × F.X true) × Fine.wordTy Yl (lw t₀)) ℂ) ⊗ₖ rel t) *
        (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have k5 : (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)) *
      ((openedPassPair F Pcar (lw t₀)).submatrix (Prod.map id (eI t₀)) (Prod.map (eI t₀) id))ᴴ =
      (openedPassPair F Pcar (lw t₀))ᴴ *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ ofEquiv (eI t₀)) := by
    rw [ofEquiv_kron_one, one_kron_ofEquiv, ofEquiv_mul, mul_ofEquiv, conjTranspose_submatrix,
      Matrix.submatrix_submatrix]
    ext ⟨x, p₁⟩ ⟨p, i⟩
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
      Equiv.refl_symm, Equiv.refl_apply, Prod.map_apply, id, Equiv.apply_symm_apply]
  have k6 : ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ emb t₀) *
      ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (G.code t₀).P) =
      (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (emb t₀ * (G.code t₀).P) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  have kA : ((ofEquiv (eI t₀) * emb t₀ * (G.code t₀).P) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
        (G.T t t₀ * ((G.code t).P ⊗ₖ (G.code t₀).P)) * (rel t ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) =
      (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) *
        ((emb t₀ ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ)) * G.T t t₀ *
          (rel t ⊗ₖ (1 : Matrix (G.code t₀).H (G.code t₀).H ℂ)) *
          ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (G.code t₀).P)) := by
    rw [k1, Matrix.mul_assoc (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ) *
      (emb t₀ ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ))), k2, Matrix.mul_assoc, k3]
    simp only [Matrix.mul_assoc]
  rw [kA, hRC t₀ t]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (G.code t).H (G.code t).H ℂ))
    ((1 : Matrix (I t₀) (I t₀) ℂ) ⊗ₖ rel t), k4]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ofEquiv (eI t₀) ⊗ₖ (1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ)), k5]
  simp only [Matrix.mul_assoc]
  rw [k6, ← mul_kronecker_mul, Matrix.one_mul]

end Rel

section Passages

variable (F : CodeFamily Bool) {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
  (Pcar : ∀ a, F.Carrier (Yl a))

/-- The adjoint of the passage of an opened word through a pair, on the points. -/
theorem openedPassPair_adj_apply (u : Word L) (q : F.X false × F.X true) (w : Fine.wordTy Yl u)
    (p₁ p q' : F.X false × F.X true) (w' : Fine.wordTy Yl u) :
    (openedPassPair F Pcar u)ᴴ ((q, w), p₁) (p, (q', w')) =
      ∑ y₁, (pairPassPair F)ᴴ (q, y₁) (p, q') * slotPairPass (Fine.wordCar Pcar u) (w, p₁) (y₁, w') := by
  rw [Matrix.conjTranspose_apply]
  show star (∑ y₁, pairPassPair F (p, q') (q, y₁) * (slotPairPass (Fine.wordCar Pcar u))ᴴ (y₁, w') (w, p₁)) = _
  rw [star_sum]
  refine Finset.sum_congr rfl fun y₁ _ => ?_
  simp only [star_mul', Matrix.conjTranspose_apply, star_star]

variable {Y : Type} [Fintype Y] [DecidableEq Y] (Pc : F.Carrier Y) (n : ℕ) (j : Fin n)

/-- Entrywise formula for the left side of the merge of the slot pairs. -/
theorem slotPairsMerge_lhs_apply (g : Fin n → F.X false × F.X true) (w : Y) (y₁ : F.X false × F.X true) (w'' : Y)
    (f₄ : Fin n → F.X false × F.X true) :
    ((slotPairsPass Pc n)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ pairMerge F n j) *
        (slotPairPass Pc ⊗ₖ (1 : Matrix (Fin n → F.X false × F.X true) (Fin n → F.X false × F.X true) ℂ)).submatrix
          (Equiv.prodAssoc Y (F.X false × F.X true) (Fin n → F.X false × F.X true)).symm
          (Equiv.prodAssoc (F.X false × F.X true) Y (Fin n → F.X false × F.X true)).symm) (g, w) (y₁, (w'', f₄)) =
      ∑ w₂, ∑ g₂, ∑ p₁, star (slotPairsPass Pc n (w₂, g₂) (g, w)) * pairMerge F n j g₂ (p₁, f₄) *
        slotPairPass Pc (w₂, p₁) (y₁, w'') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.prodAssoc_symm_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w₂ _ => (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

/-- Entrywise formula for the right side of the merge of the slot pairs. -/
theorem slotPairsMerge_rhs_apply (g : Fin n → F.X false × F.X true) (w : Y) (y₁ : F.X false × F.X true) (w'' : Y)
    (f₄ : Fin n → F.X false × F.X true) :
    ((pairMerge F n j ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix (F.X false × F.X true) (F.X false × F.X true) ℂ) ⊗ₖ (slotPairsPass Pc n)ᴴ).submatrix
          (Equiv.prodAssoc (F.X false × F.X true) (Fin n → F.X false × F.X true) Y) id) (g, w) (y₁, (w'', f₄)) =
      ∑ g₂, pairMerge F n j g (y₁, g₂) * star (slotPairsPass Pc n (w'', f₄) (g₂, w)) := by
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.submatrix_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, Equiv.prodAssoc_apply, id, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

end Passages

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
