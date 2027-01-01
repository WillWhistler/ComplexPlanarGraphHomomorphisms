module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedTensorIso
public import SymPlGH.Evaluation.Odd.Chains.BalancedCoherence

/-!
# The opened tensor product is coherent with the balanced product (Lemma 13.25 and Section 43)

Lemma 13.19 (successive passages through a word), Section 43.

* `relW u u' v v'`: the relative tensor product of a vector of `F(u)` and one of `F(u')`, on the
  coordinates of `F(u u')`; it is `wordJt u u'` on product vectors (`wordJt_mulVec_pairVec`), and it is
  associative across the reassociation of the coordinates (`relW_assoc`): the passage of a joined word is
  the cabled passage (`passRightAct_append`), and the relative tensor product is associative across a
  cable (`relTensorP_assoc`).
* `wordJt_assoc`: `wordJt (u u') u'' (wordJt u u' ⊗ 1) = A wordJt u (u' u'') (1 ⊗ wordJt u' u'') σ` with the
  reassociations `A` of the coordinates of the joined word and `σ` of the three factors.
* `openedTensorIso_assoc`: **the opened tensor product is coherent with the associator of `BimCat`**, up to
  the identification `F((u u') u'') = F(u (u' u''))`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix CategoryTheory MonoidalCategory OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The relative tensor product of vectors of two opened words, on the coordinates of the joined word. -/
def relW (u u' : List (Fin R.letters)) (v : R.Reg × WordIdx R.letterDim u → L.K)
    (v' : R.Reg × WordIdx R.letterDim u' → L.K) : R.Reg × WordIdx R.letterDim (u ++ u') → L.K :=
  fun q => relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) v v'
    (q.1, appendEquiv R.letterDim u u' q.2)

/-- The word tensorator applied to a pair vector is the relative word vector. -/
theorem wordJt_mulVec_pairVec (u u' : List (Fin R.letters)) (v : R.Reg × WordIdx R.letterDim u → L.K)
    (v' : R.Reg × WordIdx R.letterDim u' → L.K) :
    wordJt laws u u' *ᵥ pairVec v v' = R.relW laws u u' v v' := by
  rw [wordJt, show (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) id =
      (jt (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')) (Equiv.refl _) from rfl,
    submatrix_mulVec_equiv, Equiv.refl_symm, Equiv.coe_refl, Function.comp_id, jt_mulVec_pairVec]
  rfl

/-- **The relative tensor product of words is associative.** -/
theorem relW_assoc (u u' u'' : List (Fin R.letters)) (v : R.Reg × WordIdx R.letterDim u → L.K)
    (v' : R.Reg × WordIdx R.letterDim u' → L.K) (v'' : R.Reg × WordIdx R.letterDim u'' → L.K)
    (q : R.Reg × WordIdx R.letterDim ((u ++ u') ++ u'')) :
    R.relW laws (u ++ u') u'' (R.relW laws u u' v v') v'' q =
      R.relW laws u (u' ++ u'') v (R.relW laws u' u'' v' v'') (q.1, assocIdx R.letterDim u u' u'' q.2) := by
  obtain ⟨p, x⟩ := q
  set w := appendEquiv R.letterDim (u ++ u') u'' x with hw
  set y := appendEquiv R.letterDim u u' w.1 with hy
  -- the left side through the cabled passage
  have hL : R.relW laws (u ++ u') u'' (R.relW laws u u' v v') v'' (p, x) =
      relTensorP (R.regAlgebra laws) ((wordPassage (R.refPassage laws) u).cable (wordPassage (R.refPassage laws) u'))
        (relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) v v') v'' (p, (y, w.2)) := by
    have hcomp : R.relW laws u u' v v' ∘ (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim u u')).symm =
        relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) v v' := by
      funext r
      simp [relW]
    change relTensorP (R.regAlgebra laws) (wordPassage (R.refPassage laws) (u ++ u')) (R.relW laws u u' v v') v''
      (p, w) = _
    unfold relTensorP
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [R.passRightAct_append laws, submatrix_mulVec_equiv, hcomp]
    rfl
  rw [hL, relTensorP_assoc (R.regAlgebra laws) (R.regAlgebra_assoc laws) _ _ (R.passLeft_wordPassage laws u')]
  simp only [relW, relTensorP]
  rw [appendEquiv_assocIdx]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [← hw, ← hy]

omit laws in
/-- The reassociation of the coordinates of a joined word, as a matrix. -/
def wordAssocMat (u u' u'' : List (Fin R.letters)) :
    Matrix (R.Reg × WordIdx R.letterDim ((u ++ u') ++ u'')) (R.Reg × WordIdx R.letterDim (u ++ (u' ++ u''))) L.K :=
  Matrix.of fun q b => if b = (q.1, assocIdx R.letterDim u u' u'' q.2) then 1 else 0

omit laws in
/-- The word associator applied to `g` reads `g` at the associated index. -/
theorem wordAssocMat_mulVec (u u' u'' : List (Fin R.letters)) (g : R.Reg × WordIdx R.letterDim (u ++ (u' ++ u'')) → L.K)
    (q : R.Reg × WordIdx R.letterDim ((u ++ u') ++ u'')) :
    (wordAssocMat u u' u'' *ᵥ g) q = g (q.1, assocIdx R.letterDim u u' u'' q.2) := by
  simp only [Matrix.mulVec, dotProduct, wordAssocMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp

/-- The reassociation of three factors, as a matrix over `L`. -/
def prodAssocMat {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z] :
    Matrix (X × (Y × Z)) ((X × Y) × Z) L.K :=
  Matrix.of fun a b => if a = Equiv.prodAssoc X Y Z b then 1 else 0

/-- The product associator sends `(v ⊗ v') ⊗ v''` to `v ⊗ (v' ⊗ v'')`. -/
theorem prodAssocMat_mulVec_pairVec {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] (v : X → L.K) (v' : Y → L.K) (v'' : Z → L.K) :
    (prodAssocMat (L := L) : Matrix (X × (Y × Z)) ((X × Y) × Z) L.K) *ᵥ pairVec (pairVec v v') v'' =
      pairVec v (pairVec v' v'') := by
  funext ⟨x, y, z⟩
  simp only [Matrix.mulVec, dotProduct, prodAssocMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ((x, y), z)]
  · simp [pairVec, mul_assoc]
  · intro b _ hb
    simp only [Equiv.prodAssoc_apply, Prod.mk.injEq]
    split_ifs with h
    · exfalso
      obtain ⟨h1, h2, h3⟩ := h
      exact hb (by obtain ⟨⟨b1, b2⟩, b3⟩ := b; simp_all)
    · rfl
  · simp

/-- **The multiplication maps of words are associative**, across the reassociation of the coordinates. -/
theorem wordJt_assoc (u u' u'' : List (Fin R.letters)) :
    wordJt laws (u ++ u') u'' * (wordJt laws u u' ⊗ₖ
      (1 : Matrix (R.Reg × WordIdx R.letterDim u'') (R.Reg × WordIdx R.letterDim u'') L.K)) =
    wordAssocMat u u' u'' * wordJt laws u (u' ++ u'') *
      ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) ⊗ₖ wordJt laws u' u'') *
      (prodAssocMat : Matrix ((R.Reg × WordIdx R.letterDim u) × ((R.Reg × WordIdx R.letterDim u') ×
        (R.Reg × WordIdx R.letterDim u''))) (((R.Reg × WordIdx R.letterDim u) × (R.Reg × WordIdx R.letterDim u')) ×
        (R.Reg × WordIdx R.letterDim u'')) L.K) := by
  apply matrix_ext_pairVec
  rintro ⟨a₁, a₂⟩ b
  rw [← pairVec_single a₁ a₂]
  funext q
  rw [← Matrix.mulVec_mulVec, kron_mulVec_pairVec, Matrix.one_mulVec, wordJt_mulVec_pairVec,
    wordJt_mulVec_pairVec]
  simp only [← Matrix.mulVec_mulVec]
  rw [prodAssocMat_mulVec_pairVec, kron_mulVec_pairVec, Matrix.one_mulVec, wordJt_mulVec_pairVec,
    wordJt_mulVec_pairVec, wordAssocMat_mulVec, relW_assoc]

omit laws in
/-- The reassociation of the coordinates of a joined word, as an equivalence. -/
def assocEquiv (u u' u'' : List (Fin R.letters)) :
    R.Reg × WordIdx R.letterDim ((u ++ u') ++ u'') ≃ R.Reg × WordIdx R.letterDim (u ++ (u' ++ u'')) :=
  Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) (List.append_assoc u u' u'')))

omit laws in
/-- The complex image of the word associator is the permutation matrix of the inverse associator. -/
theorem wordAssocMat_map (u u' u'' : List (Fin R.letters)) :
    (wordAssocMat u u' u'').map L.complexEmbedding = ofEquiv (assocEquiv u u' u'').symm := by
  ext q b
  simp only [Matrix.map_apply, wordAssocMat, Matrix.of_apply, ofEquiv_apply]
  have hc : Equiv.cast (congrArg (WordIdx R.letterDim) (List.append_assoc u u' u'')) q.2 =
      assocIdx R.letterDim u u' u'' q.2 := by
    rw [Equiv.cast_apply]; exact cast_assoc_eq R.letterDim u u' u'' (List.append_assoc u u' u'') q.2
  have e : (q = (assocEquiv u u' u'').symm b) ↔ (b = (q.1, assocIdx R.letterDim u u' u'' q.2)) := by
    rw [Equiv.eq_symm_apply]
    change (q.1, Equiv.cast (congrArg (WordIdx R.letterDim) (List.append_assoc u u' u'')) q.2) = b ↔ _
    rw [hc]; exact eq_comm
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (e.2 h1) h2
  · exact absurd (e.1 h2) h1
  · simp

/-- The complex image of the product associator is the permutation matrix of the associator. -/
theorem prodAssocMat_map {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] :
    (prodAssocMat (L := L) : Matrix (X × (Y × Z)) ((X × Y) × Z) L.K).map L.complexEmbedding =
      ofEquiv (Equiv.prodAssoc X Y Z) := by
  ext a b
  simp only [Matrix.map_apply, prodAssocMat, Matrix.of_apply, ofEquiv_apply]
  split_ifs <;> simp

/-- The matrix of the transport between the opened objects of equal words is a reindexed identity.
-/
theorem mat_eqToHom_openedObj {w w' : List (Fin R.letters)} (h : w = w') :
    Chains.BimCat.mat (eqToHom (congrArg (R.openedObj laws) h)) =
      ofEquiv (Equiv.prodCongr (Equiv.refl R.Reg) (Equiv.cast (congrArg (WordIdx R.letterDim) h))) := by
  subst h
  rw [eqToHom_refl, Chains.BimCat.mat_id]
  change (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) ℂ) = _
  rw [← ofEquiv_refl]
  rfl

/-- The forward map of the opened tensor isomorphism of `u` and `u'` is the bimodule map given by
    the complex word tensorator. -/
theorem openedTensorIso_hom (u u' : List (Fin R.letters)) :
    (R.openedTensorIso laws u u').hom = Chains.BimCat.homOfBalanced _ _ _ (R.jtB laws u u')
      (fun a => R.wordJtC_balanced laws u u' a.2) (fun a => R.wordJtC_left laws u u' a.2)
      (fun b => R.wordJtC_right laws u u' (MulOpposite.unop b).2) := rfl

/-- **(d4) The opened tensor product is coherent with the associator.** -/
theorem openedTensorIso_assoc (u u' u'' : List (Fin R.letters)) :
    ((R.openedTensorIso laws u u').hom ▷ R.openedObj laws u'') ≫ (R.openedTensorIso laws (u ++ u') u'').hom ≫
        eqToHom (congrArg (R.openedObj laws) (List.append_assoc u u' u'')) =
      (α_ (R.openedObj laws u) (R.openedObj laws u') (R.openedObj laws u'')).hom ≫
        (R.openedObj laws u ◁ (R.openedTensorIso laws u' u'').hom) ≫ (R.openedTensorIso laws u (u' ++ u'')).hom := by
  have hK := congrArg (fun M => M.map L.complexEmbedding) (R.wordJt_assoc laws u u' u'')
  simp only [Matrix.map_mul, kron_map, one_map, wordAssocMat_map, prodAssocMat_map] at hK
  rw [openedTensorIso_hom, openedTensorIso_hom, openedTensorIso_hom, openedTensorIso_hom]
  refine Chains.BimCat.assoc_homOfBalanced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (eqToHom (congrArg (R.openedObj laws) (List.append_assoc u u' u''))) ?_
  rw [mat_eqToHom_openedObj laws (List.append_assoc u u' u'')]
  have hK' : ofEquiv (assocEquiv u u' u'') * R.wordJtC laws (u ++ u') u'' *
      (R.wordJtC laws u u' ⊗ₖ (1 : Matrix (R.Reg × WordIdx R.letterDim u'') (R.Reg × WordIdx R.letterDim u'') ℂ)) =
      R.wordJtC laws u (u' ++ u'') *
        ((1 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) ℂ) ⊗ₖ R.wordJtC laws u' u'') *
        ofEquiv (Equiv.prodAssoc (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u')
          (R.Reg × WordIdx R.letterDim u'')) := by
    rw [Matrix.mul_assoc, hK]
    simp only [← Matrix.mul_assoc]
    rw [ofEquiv_trans, Equiv.symm_trans_self, ofEquiv_refl, Matrix.one_mul]
  exact hK'

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
