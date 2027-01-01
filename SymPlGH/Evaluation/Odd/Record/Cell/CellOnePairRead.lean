module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellReadTensor
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizedCoherence
public import SymPlGH.Evaluation.Odd.Structure.GradeMates
public import SymPlGH.Evaluation.Odd.Structure.OuterCarrier
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Evaluation.Frames.FrameCutMaps
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCast
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The reading of the words of the letters `W`, `Wᵛ` of the cell at its pair of slots (Section 15)

Lemma 15.17 (in its proof, the base change: the realisation of a lift `X` at the first pair of slots of `K`
is `X^1 := F_B(U X)`; for (b), the same with an original word `T` gives `U_A(X (x)_A F_A(T)) = X_ (x) T` and
`U_A(F_A(T) (x)_A X) = T (x) X_`, the ordinary passage of `X_` through `T`), Lemma 15.16 (`Q` is realised
inside an independent word on `W` and `W^v` by an actual isometric inclusion), Lemma 13.19 (the
frame of one slot of each sort; for a word the passages are taken successively, and successive tensorators agree).

At the cell of a support pair (`RNatCell`) the words over the alphabet of its two vacuum lifts whose letters are all
`W` or `Wᵛ` (`cellWireWords`) form a full monoidal subcategory. On it the reading at the pair of slots of the cell
(`pairReadAll`) is a functor on the actual maps with the two tensor rules, and the coherence maps read as the
reindexings of the coordinates of the base words:

* the identity of a word of the letters `W`, `Wᵛ` reads as `1`: the word is realized by a unitary
  (`Realized.rproj_eq_id`), and the identity of its realization word reads as `1` (`pairReadAll_id_wire`);
* the reading takes composites of actual maps to products (`pairReadAll_comp`); a map whiskered on the right by a
  word of the letters reads by the right tensor rule, on the left by the left tensor rule through the passage of the
  pair past the base word of the word (`pairReadAll_whiskerRight`, `pairReadAll_whiskerLeft`);
* the associator, its inverse, the right unitor and the inverse left unitor read as the matrices of the reindexings of
  the coordinates (`pairReadAll_associator_hom`, `pairReadAll_associator_inv`, `pairReadAll_rightUnitor_hom`,
  `pairReadAll_leftUnitor_inv`), from the realizations of the coherence maps (`Realized.realize_associator_hom`, …)
  and the readings of the append isomorphisms;
* the passage of the pair of points past the base word of a word is the passage of the one-slot algebra through the
  carrier of the base word (`cellPairPassMat_eq_pairPassage`); it is successive on tensor products
  (`cellPairPassMat_tensor`), literal past the empty word (`cellPairPassMat_unit`), and past the letter `W` (`Wᵛ`) the
  passage through the carrier of the left grade `1` (`N − 1`) (`cellPairPassMat_letter`).

The lemmas `cellWire_*` state these facts on the full monoidal subcategory of the words of the letters `W`, `Wᵛ`, in
the form of the reading of the lifted words of a cell at its pair of slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-! ### Successive passages and the passage of the one-slot algebra -/

section Successive

variable {U X Y Z : Type} [Fintype U] [DecidableEq U] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

/-- **The successive passage is associative** up to the reassociation of the carriers. -/
theorem successiveCarrierPassage_assocReindex (a : Matrix (X × U) (U × X) ℂ) (b : Matrix (Y × U) (U × Y) ℂ)
    (c : Matrix (Z × U) (U × Z) ℂ) :
    successiveCarrierPassage (successiveCarrierPassage a b) c =
      (successiveCarrierPassage a (successiveCarrierPassage b c)).submatrix
        (Prod.map (Equiv.prodAssoc X Y Z) id) (Prod.map id (Equiv.prodAssoc X Y Z)) := by
  ext ⟨⟨⟨x, y⟩, z⟩, u⟩ ⟨u', ⟨⟨x', y'⟩, z'⟩⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Equiv.prodAssoc_apply, successiveCarrierPassage_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- The successive passage is natural for a reindexing of the second carrier. -/
theorem successiveCarrierPassage_reindexRight {Y' : Type} [Fintype Y'] [DecidableEq Y']
    (a : Matrix (X × U) (U × X) ℂ) (b : Matrix (Y × U) (U × Y) ℂ) (f : Y' ≃ Y) :
    successiveCarrierPassage a (b.submatrix (Prod.map f id) (Prod.map id f)) =
      (successiveCarrierPassage a b).submatrix (Prod.map (Prod.map id f) id) (Prod.map id (Prod.map id f)) := by
  ext ⟨⟨x, y⟩, u⟩ ⟨u', ⟨x', y'⟩⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, successiveCarrierPassage_apply]

/-- **The successive passage after the literal passage through the unit** is the passage, on the coordinates
`((), y)`. -/
theorem successiveCarrierPassage_literal_left (c : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage (coordinateCodeExchange (D := U) (X := Unit)) c =
      c.submatrix (Prod.map (Equiv.punitProd Y) id) (Prod.map id (Equiv.punitProd Y)) := by
  ext ⟨⟨⟨⟩, y⟩, u⟩ ⟨u', ⟨⟨⟩, y'⟩⟩
  rw [successiveCarrierPassage_apply, Finset.sum_eq_single u']
  · simp [coordinateCodeExchange, Matrix.one_apply]
  · intro h _ hh
    simp [coordinateCodeExchange, hh]
  · simp

/-- **The successive passage followed by the literal passage through the unit** is the passage, on the coordinates
`(y, ())`. -/
theorem successiveCarrierPassage_literal_right (c : Matrix (Y × U) (U × Y) ℂ) :
    successiveCarrierPassage c (coordinateCodeExchange (D := U) (X := Unit)) =
      c.submatrix (Prod.map (Equiv.prodPUnit Y) id) (Prod.map id (Equiv.prodPUnit Y)) := by
  ext ⟨⟨y, ⟨⟩⟩, u⟩ ⟨u', ⟨y', ⟨⟩⟩⟩
  rw [successiveCarrierPassage_apply, Finset.sum_eq_single u]
  · simp [coordinateCodeExchange, Matrix.one_apply]
  · intro h _ hh
    simp [coordinateCodeExchange, Ne.symm hh]
  · simp

/-- The passage read back on the coordinates `((), y)` of the successive passage after the literal passage through
the unit. -/
theorem successiveCarrierPassage_literal_left_submatrix (c : Matrix (Y × U) (U × Y) ℂ) :
    (successiveCarrierPassage (coordinateCodeExchange (D := U) (X := Unit)) c).submatrix
        (Prod.map (Equiv.punitProd Y).symm id) (Prod.map id (Equiv.punitProd Y).symm) = c := by
  rw [successiveCarrierPassage_literal_left, Matrix.submatrix_submatrix]
  ext ⟨y, u⟩ ⟨u', y'⟩
  rfl

/-- **The successive passage through a carrier and a reindexed successive passage** is the successive passage through
the first two carriers and the third, reassociated (Lemma 13.19: successive passages through a word). -/
theorem successiveCarrierPassage_cons_reindex {W : Type} [Fintype W] [DecidableEq W]
    (a : Matrix (X × U) (U × X) ℂ) (b : Matrix (Y × U) (U × Y) ℂ) (c : Matrix (Z × U) (U × Z) ℂ) (e : W ≃ Y × Z) :
    successiveCarrierPassage a ((successiveCarrierPassage b c).submatrix (Prod.map e id) (Prod.map id e)) =
      (successiveCarrierPassage (successiveCarrierPassage a b) c).submatrix
        (Prod.map (((Equiv.refl X).prodCongr e).trans (Equiv.prodAssoc X Y Z).symm) id)
        (Prod.map id (((Equiv.refl X).prodCongr e).trans (Equiv.prodAssoc X Y Z).symm)) := by
  rw [successiveCarrierPassage_assocReindex, Matrix.submatrix_submatrix]
  ext ⟨⟨x, w⟩, u⟩ ⟨u', ⟨x', w'⟩⟩
  simp only [Matrix.submatrix_apply, Function.comp_apply, Prod.map_apply, id, Equiv.trans_apply,
    Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.apply_symm_apply, successiveCarrierPassage_apply]

end Successive

section PairPassages

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- **The passage of the frame of two slots of the sorts `false`, `true` through a carrier is the passage of the
one-slot algebra** (Lemma 13.19: the frame of one slot of each outer code is `O_L ⊗ O_R`), on the pairs of outer
points. -/
theorem framePassage_pairTupEquivAt {t : Fin 2 → Bool} (ht : t = ![false, true]) (Pc : S.outer.Carrier Z) :
    (S.outer.framePassage Pc t).submatrix ((Equiv.refl Z).prodCongr (pairTupEquivAt ht))
        ((pairTupEquivAt ht).prodCongr (Equiv.refl Z)) = pairPassage Pc := by
  subst ht
  ext ⟨z, a, b⟩ ⟨⟨a', b'⟩, z'⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id,
    SymPlGH.Evaluation.Odd.Opened.cablePass, SymPlGH.Evaluation.Odd.Opened.cableBlocks, List.ofFn_succ,
    List.ofFn_zero, List.prod_cons, List.prod_nil, Matrix.mul_one, pairPassage, successiveCablePassage]
  rfl

/-- **The passage of the one-slot algebra through a tensor product of carriers is the successive passage**
(Lemma 13.19). -/
theorem pairPassage_carrierTensor (P₁ : S.outer.Carrier Y) (P₂ : S.outer.Carrier Z) :
    pairPassage (P₁.tensor P₂) = successiveCarrierPassage (pairPassage P₁) (pairPassage P₂) :=
  (successiveCarrierPassage_successiveCablePassage (P₁.pass false) (P₁.pass true) (P₂.pass false)
    (P₂.pass true)).symm

/-- **The passage of the one-slot algebra through the unit carrier is literal.** -/
theorem pairPassage_unitCarrier :
    pairPassage (CodeFamily.Carrier.unitC S.outer) = coordinateCodeExchange (D := oneSlotPt S) (X := Unit) := by
  ext ⟨u, a, b⟩ ⟨⟨a', b'⟩, u'⟩
  simp only [pairPassage, successiveCablePassage, CodeFamily.Carrier.unitC, coordinateCodeExchange_block,
    Matrix.mul_apply, Fintype.univ_punit, Finset.sum_singleton]
  by_cases ha : a = a' <;> by_cases hb : b = b' <;>
    simp [ha, hb, coordinateCodeExchange, Matrix.one_apply, Prod.ext_iff]

end PairPassages

/-! ### Products of permutation matrices beside the frame -/

section Chains

open SymPlGH.OrderedCoordinateMatrix

variable {X A B C AB BC ABC₁ ABC₂ : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A] [Fintype B]
  [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype AB] [DecidableEq AB] [Fintype BC] [DecidableEq BC]
  [Fintype ABC₁] [DecidableEq ABC₁] [Fintype ABC₂] [DecidableEq ABC₂]

/-- The adjoint of the reassociation matrix is the matrix of the reassociation of the coordinates. -/
theorem assocMat_conjTranspose_eq_ofEquiv :
    (CodeFamily.Carrier.assocMat A B C)ᴴ = ofEquiv (Equiv.prodAssoc A B C) :=
  SymPlGH.Evaluation.Frames.CodeOpeningCoordinates.assocMat_adj_eq ..

/-- The adjoint of the right unitor matrix is the matrix of the bijection `y ↦ (y, ())`. -/
theorem rightUnitorMat_conjTranspose_eq_ofEquiv :
    (CodeFamily.Carrier.rightUnitorMat A)ᴴ = ofEquiv (Equiv.prodPUnit A).symm := by
  ext ⟨a, ⟨⟩⟩ a'
  simp only [Matrix.conjTranspose_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.of_apply, ofEquiv_apply,
    Equiv.prodPUnit_symm_apply, Prod.mk.injEq, and_true]
  by_cases h : a = a' <;> simp [h]

/-- **The product read for the associator**: the inverse comparison of the first word with the rest, the inverse
comparison of the last two words carried past the first, the reassociation and the comparisons of the first two words
and of all three, each beside the frame, are the matrix of one bijection beside the frame. -/
theorem one_kronecker_ofEquiv_chain_assoc (c : Matrix (A × X) (X × A) ℂ) (hc : cᴴ * c = 1) (e₁ : ABC₁ ≃ AB × C)
    (e₂ : AB ≃ A × B) (e₄ : BC ≃ B × C) (e₅ : ABC₂ ≃ A × BC) :
    (1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₅.symm * ltensorMat c ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₄.symm) *
        ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A B C)ᴴ) *
        rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₂) C * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₁) =
      (1 : Matrix X X ℂ) ⊗ₖ ofEquiv (e₁.trans ((e₂.prodCongr (Equiv.refl C)).trans
        ((Equiv.prodAssoc A B C).trans (((Equiv.refl A).prodCongr e₄.symm).trans e₅.symm)))) := by
  rw [Frames.ltensorMat_one_kron c hc, Frames.rtensorMat_one_kron, assocMat_conjTranspose_eq_ofEquiv,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, ← ofEquiv_refl (X := A), ofEquiv_prod,
    ← ofEquiv_refl (X := C), ofEquiv_prod, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]

/-- **The product read for the inverse associator**, the mirror chain of `one_kronecker_ofEquiv_chain_assoc`. -/
theorem one_kronecker_ofEquiv_chain_assoc_inv (c : Matrix (A × X) (X × A) ℂ) (hc : cᴴ * c = 1)
    (e₁ : ABC₁ ≃ AB × C) (e₂ : AB ≃ A × B) (e₄ : BC ≃ B × C) (e₅ : ABC₂ ≃ A × BC) :
    (1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₁.symm * rtensorMat ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₂.symm) C *
        ((1 : Matrix X X ℂ) ⊗ₖ (CodeFamily.Carrier.assocMat A B C)ᴴ)ᴴ *
        ltensorMat c ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₄) * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e₅) =
      (1 : Matrix X X ℂ) ⊗ₖ ofEquiv (e₅.trans (((Equiv.refl A).prodCongr e₄).trans
        ((Equiv.prodAssoc A B C).symm.trans ((e₂.symm.prodCongr (Equiv.refl C)).trans e₁.symm)))) := by
  rw [Frames.ltensorMat_one_kron c hc, Frames.rtensorMat_one_kron, assocMat_conjTranspose_eq_ofEquiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ofEquiv_adj,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, Matrix.one_mul, ← ofEquiv_refl (X := A), ofEquiv_prod,
    ← ofEquiv_refl (X := C), ofEquiv_prod, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans, ofEquiv_trans]

/-- The identity beside a matrix, reindexed by a bijection of the first factor on both sides, is the identity beside
the matrix. -/
theorem one_kronecker_submatrix_prodCongr {X' : Type} [Fintype X'] [DecidableEq X'] (σ : X' ≃ X)
    (M : Matrix A B ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ M).submatrix (σ.prodCongr (Equiv.refl A)) (σ.prodCongr (Equiv.refl B)) =
      (1 : Matrix X' X' ℂ) ⊗ₖ M := by
  ext ⟨x, a⟩ ⟨x', b⟩
  simp only [Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply, σ.injective.eq_iff]

/-- **The identity beside the matrix of a bijection is a reindexing of the identity**, along maps of the two sides
into common coordinates that the bijection intertwines. -/
theorem one_kronecker_ofEquiv_eq_submatrix {Q : Type} [DecidableEq Q] (E : B ≃ A) (f : A → Q) (g : B → Q)
    (hf : Function.Injective f) (h : ∀ y, f (E y) = g y) :
    (1 : Matrix X X ℂ) ⊗ₖ ofEquiv E = (1 : Matrix (X × Q) (X × Q) ℂ).submatrix (Prod.map id f) (Prod.map id g) := by
  ext ⟨x, a⟩ ⟨x', b⟩
  simp only [Matrix.kroneckerMap_apply, ofEquiv_apply, Matrix.submatrix_apply, Prod.map_apply, id,
    Matrix.one_apply, Prod.mk.injEq, ← h b, hf.eq_iff]
  by_cases hx : x = x' <;> by_cases ha : a = E b <;> simp [hx, ha]

/-- **The bijection read for the associator as a reindexing of the identity** on the triples of coordinates. -/
theorem one_kronecker_ofEquiv_assoc_eq_submatrix (e₁ : ABC₁ ≃ AB × C) (e₂ : AB ≃ A × B) (e₄ : BC ≃ B × C)
    (e₅ : ABC₂ ≃ A × BC) :
    (1 : Matrix X X ℂ) ⊗ₖ ofEquiv (e₁.trans ((e₂.prodCongr (Equiv.refl C)).trans
        ((Equiv.prodAssoc A B C).trans (((Equiv.refl A).prodCongr e₄.symm).trans e₅.symm)))) =
      (1 : Matrix (X × (A × (B × C))) (X × (A × (B × C))) ℂ).submatrix
        (Prod.map id fun x => ((e₅ x).1, e₄ (e₅ x).2))
        (Prod.map id fun y => ((e₂ (e₁ y).1).1, ((e₂ (e₁ y).1).2, (e₁ y).2))) :=
  one_kronecker_ofEquiv_eq_submatrix _ _ _ (((Equiv.refl A).prodCongr e₄).injective.comp e₅.injective)
    fun y => by
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id,
        Equiv.prodAssoc_apply, Equiv.apply_symm_apply]
      rfl

/-- **The bijection read for the inverse associator as a reindexing of the identity** on the triples of
coordinates. -/
theorem one_kronecker_ofEquiv_assoc_inv_eq_submatrix (e₁ : ABC₁ ≃ AB × C) (e₂ : AB ≃ A × B) (e₄ : BC ≃ B × C)
    (e₅ : ABC₂ ≃ A × BC) :
    (1 : Matrix X X ℂ) ⊗ₖ ofEquiv (e₅.trans (((Equiv.refl A).prodCongr e₄).trans
        ((Equiv.prodAssoc A B C).symm.trans ((e₂.symm.prodCongr (Equiv.refl C)).trans e₁.symm)))) =
      (1 : Matrix (X × (A × (B × C))) (X × (A × (B × C))) ℂ).submatrix
        (Prod.map id fun y => ((e₂ (e₁ y).1).1, ((e₂ (e₁ y).1).2, (e₁ y).2)))
        (Prod.map id fun x => ((e₅ x).1, e₄ (e₅ x).2)) :=
  one_kronecker_ofEquiv_eq_submatrix _ _ _
    ((Equiv.prodAssoc A B C).injective.comp ((e₂.prodCongr (Equiv.refl C)).injective.comp e₁.injective))
    fun x => by
      simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id,
        Equiv.prodAssoc_symm_apply, Equiv.apply_symm_apply]
      rfl

/-- A matrix whose product with the adjoint of a coisometry is `1` is the coisometry. -/
theorem eq_of_one_eq_mul_conjTranspose (M N : Matrix A B ℂ) (h : (1 : Matrix A A ℂ) = M * Nᴴ) (hN : Nᴴ * N = 1) :
    M = N := by
  calc M = M * (Nᴴ * N) := by rw [hN, Matrix.mul_one]
    _ = M * Nᴴ * N := (Matrix.mul_assoc _ _ _).symm
    _ = N := by rw [← h, Matrix.one_mul]

/-- The right unitor matrix is the matrix of the bijection `(y, ()) ↦ y`. -/
theorem rightUnitorMat_eq_ofEquiv : CodeFamily.Carrier.rightUnitorMat A = ofEquiv (Equiv.prodPUnit A) := by
  rw [← Matrix.conjTranspose_conjTranspose (CodeFamily.Carrier.rightUnitorMat A),
    rightUnitorMat_conjTranspose_eq_ofEquiv, ofEquiv_adj, Equiv.symm_symm]

/-- The right unitor matrix beside the frame is unitary. -/
theorem one_kronecker_rightUnitorMat_conj_mul :
    ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat A)ᴴ *
      ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat A) = 1 := by
  rw [rightUnitorMat_eq_ofEquiv, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ofEquiv_adj,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl,
    Matrix.one_kronecker_one]

/-- The right unitor matrix beside the frame after the matrix of a bijection beside the frame. -/
theorem one_kronecker_rightUnitorMat_mul_ofEquiv (e : AB ≃ A × Unit) :
    (1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat A * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) =
      (1 : Matrix X X ℂ) ⊗ₖ ofEquiv (e.trans (Equiv.prodPUnit A)) := by
  rw [rightUnitorMat_eq_ofEquiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, ofEquiv_trans]

/-- **The bijection read for the right unitor, reindexed on the first factor, as a reindexing of the identity**: the
first coordinate of a pair with the empty word. -/
theorem one_kronecker_ofEquiv_rightUnitor_eq_submatrix {X' : Type} [Fintype X'] [DecidableEq X'] (σ : X' ≃ X)
    (e : AB ≃ A × Unit) :
    ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv (e.trans (Equiv.prodPUnit A))).submatrix
        (σ.prodCongr (Equiv.refl A)) (σ.prodCongr (Equiv.refl AB)) =
      (1 : Matrix (X' × A) (X' × A) ℂ).submatrix id (Prod.map id fun x => (e x).1) := by
  rw [one_kronecker_submatrix_prodCongr,
    one_kronecker_ofEquiv_eq_submatrix _ id (fun x => (e x).1) Function.injective_id fun y => ?_, Prod.map_id]
  simp only [Equiv.trans_apply, Equiv.prodPUnit_apply, id]

/-- **The product read for the right unitor, reindexed on the first factor, as a reindexing of the identity.** -/
theorem one_kronecker_rightUnitorMat_mul_ofEquiv_eq_submatrix {X' : Type} [Fintype X'] [DecidableEq X']
    (σ : X' ≃ X) (e : AB ≃ A × Unit) :
    ((1 : Matrix X X ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat A * ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e)).submatrix
        (σ.prodCongr (Equiv.refl A)) (σ.prodCongr (Equiv.refl AB)) =
      (1 : Matrix (X' × A) (X' × A) ℂ).submatrix id (Prod.map id fun x => (e x).1) := by
  rw [one_kronecker_rightUnitorMat_mul_ofEquiv, one_kronecker_ofEquiv_rightUnitor_eq_submatrix]

end Chains

/-! ### The carriers of the letters of charge `±1` of the left shore -/

section Letters

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

private theorem zmod_val_neg_one_eq (N : ℕ) [NeZero N] : ((-1 : ZMod N)).val = N - 1 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  subst hm
  simp [ZMod.val_neg_one]

/-- **The left charged carrier of a grade depends on the grade modulo the period** (Theorem 15.11: the charged powers
of `P_L` and `Q_L` repeat with the period). -/
theorem ChargedSupportInputs.W_mod (S : ChargedSupportInputs D period pair) (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (n : ℕ) : S.W n = S.W (n % period) := by
  obtain ⟨-, lawsQL, lawsPL, -⟩ := pair.outerChargedPassage_dualLaws C finite S.charts
  refine CodeFamily.Carrier.ext_pass (funext fun s => ?_)
  cases s
  · rw [(S.passW n).2, (S.passW (n % period)).2]
    exact carrierPowerPassage_modEq lawsQL (Nat.ModEq.mul_left _ (Nat.mod_modEq n period).symm)
  · rw [(S.passW n).1, (S.passW (n % period)).1]
    exact carrierPowerPassage_modEq lawsPL (Nat.mod_modEq n period).symm

/-- **The carrier of the letter `l(L, 1)` is the left carrier of grade one.** -/
theorem chargedDCarrier_dletter_false_one (S : ChargedSupportInputs D period pair)
    (C : FramedCyclicPresentation D period) (finite : C.HasFiniteRawType) :
    chargedDCarrier period S.V S.W (Charged.dletter period false Degree.one) = S.W 1 := by
  rw [chargedDCarrier_dletter]
  unfold chargedCarrier
  rw [Charged.letterEquiv_letter]
  simp only [Bool.false_eq_true, ite_false, Degree.charge_one]
  rw [S.W_mod C finite 1, ← ZMod.val_natCast period 1, Nat.cast_one]

/-- **The carrier of the letter `l(L, −1)` is the left carrier of grade `N − 1`.** -/
theorem chargedDCarrier_dletter_false_negOne (S : ChargedSupportInputs D period pair) :
    chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne) = S.W (period - 1) := by
  rw [chargedDCarrier_dletter]
  unfold chargedCarrier
  rw [Charged.letterEquiv_letter]
  simp only [Bool.false_eq_true, ite_false, Degree.charge_negOne]
  rw [zmod_val_neg_one_eq]

end Letters

/-! ### The words of the letters `W`, `Wᵛ` at the cell of a support pair -/

namespace RNatCell

open SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PBY Notation.LObjY Notation.EActY Notation.EDagY Notation.CBaseY Notation.CRY
  Notation.CRc Notation.ExtCY_2 Notation.RngY Notation.AlphY Notation.BWY Notation.WAY

/-- **The words of the letters `W`, `Wᵛ`** among the words over the alphabet of the two vacuum lifts of the cell
(Lemma 15.16): the words all of whose letters are the letters `inl b` of the alphabet. -/
abbrev cellWireWords : ObjectProperty (Detectors.Alpha.AWords (LObjY)) :=
  Detectors.Alpha.lettersProp (fun l : Bool ⊕ (Bool ⊕ Bool) => l.isLeft = true) (LObjY)

/-- **The words of the letters `W`, `Wᵛ` are realized by unitaries**: their range projections are the identities of
their realization words. -/
theorem rproj_wire {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) : (AlphY).rproj U = 𝟙 _ :=
  (AlphY).rproj_eq_id (Detectors.Alpha.liftAlphabet_ι_coiso_of_isLeft _ _ _ _ _) U hU

/-- **The identity of a word of the letters `W`, `Wᵛ` reads as `1`** at the pair of slots of the cell: the word is
realized by a unitary, and the identity of the realization word reads as `1`. -/
theorem pairReadAll_id_wire {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) :
    pairReadAll Y (𝟙 U) = 1 := by
  have e₁ : (AlphY).realize (𝟙 (Detectors.Alpha.aread (AlphY).obj U)) = 𝟙 _ :=
    ((AlphY).realize_id U).trans (rproj_wire Y hU)
  have e : (CRY) (𝟙 U) = (CRc) (𝟙 ((ExtCY).wordObj ((AlphY).rword U))) :=
    congrArg (fun φ => (CRc) φ) e₁
  have h1 := cellRead_id_of_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (cell_wordObj_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw ((AlphY).rword U))
  unfold pairReadAll
  simp only [e, h1]
  exact Matrix.submatrix_one_equiv _

/-- **The reading at the pair of slots of the cell takes composites of actual maps to products** (Lemma 15.17 of the
base change). -/
theorem pairReadAll_comp {U V W : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom ∈ (EActY).actual) (hg : g.hom ∈ (EActY).actual) :
    pairReadAll Y (f ≫ g) = pairReadAll Y g * pairReadAll Y f := by
  have h := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one]) hf hg
  unfold pairReadAll
  simp only [h, Matrix.submatrix_mul_equiv]

/-- **A map whiskered on the right by a word of the letters `W`, `Wᵛ` reads by the right tensor rule** (Lemma 13.25),
on the pairs of coordinates of the two base words. -/
theorem pairReadAll_whiskerRight {U V : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} (hf : f.hom ∈ (EActY).actual)
    {Z : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z) :
    pairReadAll Y (f ▷ Z) =
      (Fine.rtensorMat (pairReadAll Y f) (Fine.wordTy (YB) ((CBaseY) Z))).submatrix
        (Prod.map id (cellAppendEquiv Y V Z)) (Prod.map id (cellAppendEquiv Y U Z)) := by
  have h := pairReadAll_tensorHom Y (h := 𝟙 Z) hf ((EActY).id_mem (Detectors.Alpha.aread (LObjY) Z))
  simp only [pairReadAll_id_wire Y hZ, Fine.ltensorMat_one _ (cellPairPassMat_unitary' Y V), Matrix.one_mul,
    tensorHom_id] at h
  rw [← h, Matrix.submatrix_submatrix]
  ext ⟨a, x⟩ ⟨a', y⟩
  simp

/-- **A map whiskered on the left by a word of the letters `W`, `Wᵛ` reads by the left tensor rule** (Lemma 13.25):
the map carried past the base word of the word by the passage of the pair of points, on the pairs of coordinates of
the two base words. -/
theorem pairReadAll_whiskerLeft {Z : Detectors.Alpha.AWords (LObjY)} (hZ : cellWireWords Y Z)
    {U V : Detectors.Alpha.AWords (LObjY)} {f : U ⟶ V} (hf : f.hom ∈ (EActY).actual) :
    pairReadAll Y (Z ◁ f) =
      (Fine.ltensorMat (cellPairPassMat Y Z) (pairReadAll Y f)).submatrix
        (Prod.map id (cellAppendEquiv Y Z V)) (Prod.map id (cellAppendEquiv Y Z U)) := by
  have h := pairReadAll_tensorHom Y (g := 𝟙 Z) ((EActY).id_mem (Detectors.Alpha.aread (LObjY) Z)) hf
  simp only [pairReadAll_id_wire Y hZ, Fine.rtensorMat_one, Matrix.mul_one, id_tensorHom] at h
  rw [← h, Matrix.submatrix_submatrix]
  ext ⟨a, x⟩ ⟨a', y⟩
  simp

/-! ### The passage of the pair of points past a base word -/

/-- **The passage of the pair of points of the cell past the base word of a word is the passage of the one-slot
algebra through the carrier of the base word.** -/
theorem cellPairPassMat_eq_pairPassage (U : Detectors.Alpha.AWords (LObjY)) :
    cellPairPassMat Y U = pairPassage (wordCar (PBY) ((CBaseY) U)) :=
  framePassage_pairTupEquivAt (cell_last_two Y) _

/-- **The passage of the one-slot algebra through the base word of a concatenation of words in the wire is the
successive passage through the base words of the two words** (Lemma 13.19), on
the pairs of their coordinates. -/
theorem pairPassage_wireAppend (T' T : List Bool) :
    pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj (T ++ T')))) =
      (successiveCarrierPassage (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj T))))
        (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj T'))))).submatrix
        (Prod.map ((WAY) T T') id) (Prod.map id ((WAY) T T')) := by
  induction T with
  | nil =>
    have h0 : pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj []))) =
        coordinateCodeExchange (D := oneSlotPt S) (X := Unit) := pairPassage_unitCarrier
    simp only [h0]
    exact (successiveCarrierPassage_literal_left_submatrix _).symm
  | cons b T ih =>
    have hT : pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj ((b :: T) ++ T')))) =
        successiveCarrierPassage (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).letter b))))
          (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj (T ++ T'))))) :=
      pairPassage_carrierTensor (wordCar (PBY) ((BWY) ((ExtCY).letter b)))
        (wordCar (PBY) ((BWY) ((ExtCY).wordObj (T ++ T'))))
    have hT' : pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj (b :: T)))) =
        successiveCarrierPassage (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).letter b))))
          (pairPassage (wordCar (PBY) ((BWY) ((ExtCY).wordObj T)))) :=
      pairPassage_carrierTensor (wordCar (PBY) ((BWY) ((ExtCY).letter b)))
        (wordCar (PBY) ((BWY) ((ExtCY).wordObj T)))
    simp only [hT, hT', ih]
    exact successiveCarrierPassage_cons_reindex _ _ _ _

/-- **The passage of the pair of points past the base word of a tensor product of words is the successive passage
past the base words of the two words** (Lemma 13.19), on the pairs of their coordinates. -/
theorem cellPairPassMat_tensor (U V : Detectors.Alpha.AWords (LObjY)) :
    cellPairPassMat Y (U ⊗ V) =
      (successiveCarrierPassage (cellPairPassMat Y U) (cellPairPassMat Y V)).submatrix
        (Prod.map (cellAppendEquiv Y U V) id) (Prod.map id (cellAppendEquiv Y U V)) := by
  rw [cellPairPassMat_eq_pairPassage, cellPairPassMat_eq_pairPassage, cellPairPassMat_eq_pairPassage]
  exact pairPassage_wireAppend Y ((AlphY).rword V) ((AlphY).rword U)

/-- **The passage of the pair of points past the base word of the empty word is literal.** -/
theorem cellPairPassMat_unit :
    cellPairPassMat Y (𝟙_ (Detectors.Alpha.AWords (LObjY))) =
      coordinateCodeExchange (D := oneSlotPt S) (X := Unit) := by
  rw [cellPairPassMat_eq_pairPassage]
  exact pairPassage_unitCarrier

/-! ### The coherence maps of the words of the letters `W`, `Wᵛ` -/

open scoped Notation.EWY Notation.crComp Notation.crId_crAppHom_etc Notation.crWord

/-- The reading at the cell of a map whiskered on the right by a word in the wire: the right tensor rule. -/
theorem cellRead_whiskerRight_wordObj (T : List Bool) {u v : EWY} {φ : u ⟶ v} (hφ : φ ∈ (EActY).actual) :
    (CRc) (φ ▷ (ExtCY).wordObj T) = Fine.rtensorMat ((CRc) φ) (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) := by
  have h := crTensor hφ ((EActY).id_mem ((ExtCY).wordObj T))
  simp only [tensorHom_id, crId (crWord T), Fine.ltensorMat_one _ (crUnitary _), Matrix.one_mul] at h
  exact h

/-- The associator of three words in the wire reads at the cell as the reassociation of the coordinates. -/
theorem cellRead_associator_wordObj (T₁ T₂ T₃ : List Bool) :
    (CRc) (α_ ((ExtCY).wordObj T₁) ((ExtCY).wordObj T₂) ((ExtCY).wordObj T₃)).hom =
      (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        (CodeFamily.Carrier.assocMat (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T₁)))
          (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T₂))) (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T₃))))ᴴ := by
  have h := crAssocComp ((EActY).id_mem
    ((ExtCY).wordObj T₁ ⊗ ((ExtCY).wordObj T₂ ⊗ (ExtCY).wordObj T₃)))
  have h1 := cellRead_id_of_coiso Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (by rw [Matrix.conjTranspose_one, Matrix.mul_one])
    (u := (ExtCY).wordObj T₁ ⊗ ((ExtCY).wordObj T₂ ⊗ (ExtCY).wordObj T₃))
    ((crWord T₁).tensor _ ((crWord T₂).tensor _ (crWord T₃)))
  simp only [Category.comp_id, h1, Matrix.one_mul] at h
  exact h

/-- **The realization of the associator of words of the letters `W`, `Wᵛ`** is the associator of their realization
words between the append isomorphisms (Lemma 15.16: the words are realized by unitaries). -/
theorem realize_associator_hom_wire {U V W : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (hV : cellWireWords Y V) (hW : cellWireWords Y W) :
    (AlphY).realize (U := (U.tensor V).tensor W) (V := U.tensor (V.tensor W))
        (α_ (Detectors.Alpha.aread (AlphY).obj U) (Detectors.Alpha.aread (AlphY).obj V)
          (Detectors.Alpha.aread (AlphY).obj W)).hom =
      ((ExtCY).appendIso ((AlphY).rword U ++ (AlphY).rword V) ((AlphY).rword W)).hom ≫
        (((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V)).hom ▷ (ExtCY).wordObj ((AlphY).rword W)) ≫
        (α_ _ _ _).hom ≫
        ((ExtCY).wordObj ((AlphY).rword U) ◁ ((ExtCY).appendIso ((AlphY).rword V) ((AlphY).rword W)).inv) ≫
        ((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V ++ (AlphY).rword W)).inv := by
  have h := (AlphY).realize_associator_hom U V W
  simp only [rproj_wire Y hU, rproj_wire Y hV, rproj_wire Y hW, id_tensorHom_id, Category.id_comp] at h
  exact h

/-- **The chain of the associator reads at the cell as the matrix of one bijection beside the frame**: the
comparisons of three words in the wire with their concatenations and the associator. -/
theorem cellRead_associatorChain (T₁ T₂ T₃ : List Bool) :
    (CRc) (((ExtCY).appendIso (T₁ ++ T₂) T₃).hom ≫ (((ExtCY).appendIso T₁ T₂).hom ▷ (ExtCY).wordObj T₃) ≫
        (α_ _ _ _).hom ≫ ((ExtCY).wordObj T₁ ◁ ((ExtCY).appendIso T₂ T₃).inv) ≫
        ((ExtCY).appendIso T₁ (T₂ ++ T₃)).inv) =
      (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        OrderedCoordinateMatrix.ofEquiv (((WAY) (T₁ ++ T₂) T₃).trans ((((WAY) T₁ T₂).prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr ((WAY) T₂ T₃).symm).trans
            ((WAY) T₁ (T₂ ++ T₃)).symm)))) := by
  have h₁ := (ExtCY).appendIso_hom_actual (T₁ ++ T₂) T₃
  have h₂ := (EActY).whiskerRight_mem ((ExtCY).wordObj T₃) ((ExtCY).appendIso_hom_actual T₁ T₂)
  have h₃ := (EActY).associator_mem ((ExtCY).wordObj T₁) ((ExtCY).wordObj T₂) ((ExtCY).wordObj T₃)
  have h₄ := (EActY).whiskerLeft_mem ((ExtCY).wordObj T₁) ((ExtCY).appendIso_inv_actual T₂ T₃)
  have h₅ := (ExtCY).appendIso_inv_actual T₁ (T₂ ++ T₃)
  have c₄ := crComp h₄ h₅
  have c₃ := crComp h₃ ((EActY).comp_mem h₄ h₅)
  have c₂ := crComp h₂ ((EActY).comp_mem h₃ ((EActY).comp_mem h₄ h₅))
  have c₁ := crComp h₁ ((EActY).comp_mem h₂ ((EActY).comp_mem h₃ ((EActY).comp_mem h₄ h₅)))
  have r₂ := cellRead_whiskerRight_wordObj Y T₃ ((ExtCY).appendIso_hom_actual T₁ T₂)
  have r₄ := crWhiskerLeft (crWord T₁) ((ExtCY).appendIso_inv_actual T₂ T₃)
  simp only [c₁, c₂, c₃, c₄, crAppHom (T₁ ++ T₂) T₃, r₂, crAppHom T₁ T₂, cellRead_associator_wordObj Y T₁ T₂ T₃, r₄,
    crAppInv T₂ T₃, crAppInv T₁ (T₂ ++ T₃)]
  exact one_kronecker_ofEquiv_chain_assoc _ (crUnitary ((BWY) ((ExtCY).wordObj T₁))) _ _ _ _

/-- **The associator of words of the letters `W`, `Wᵛ` reads as the reindexing of the coordinates** of their base
words (Lemma 13.19: successive tensorators agree; Lemma 15.16): the realization of the associator is the associator of
the realization words between the append isomorphisms, read as matrices of bijections. -/
theorem pairReadAll_associator_hom {U V W : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (hV : cellWireWords Y V) (hW : cellWireWords Y W) :
    pairReadAll Y (α_ U V W).hom =
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) × (Fine.wordTy (YB) ((CBaseY) V) ×
          Fine.wordTy (YB) ((CBaseY) W)))) (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) ×
          (Fine.wordTy (YB) ((CBaseY) V) × Fine.wordTy (YB) ((CBaseY) W)))) ℂ).submatrix
        (Prod.map id fun x => ((cellAppendEquiv Y U (V ⊗ W) x).1,
          cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) x).2))
        (Prod.map id fun x => ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).1,
          ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).2, (cellAppendEquiv Y (U ⊗ V) W x).2))) := by
  have e : (CRY) (α_ U V W).hom = (CRc) (((ExtCY).appendIso ((AlphY).rword U ++ (AlphY).rword V)
      ((AlphY).rword W)).hom ≫ (((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V)).hom ▷
        (ExtCY).wordObj ((AlphY).rword W)) ≫ (α_ _ _ _).hom ≫
        ((ExtCY).wordObj ((AlphY).rword U) ◁ ((ExtCY).appendIso ((AlphY).rword V) ((AlphY).rword W)).inv) ≫
        ((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V ++ (AlphY).rword W)).inv) :=
    congrArg (fun φ => (CRc) φ) (realize_associator_hom_wire Y hU hV hW)
  have e' := cellRead_associatorChain Y ((AlphY).rword U) ((AlphY).rword V) ((AlphY).rword W)
  unfold pairReadAll
  simp only [e, e']
  exact (one_kronecker_submatrix_prodCongr (cellPairEquiv Y) _).trans
    (one_kronecker_ofEquiv_assoc_eq_submatrix (cellAppendEquiv Y (U ⊗ V) W) (cellAppendEquiv Y U V)
      (cellAppendEquiv Y V W) (cellAppendEquiv Y U (V ⊗ W)))

/-- **The realization of the inverse associator of words of the letters `W`, `Wᵛ`** is the inverse associator of
their realization words between the append isomorphisms. -/
theorem realize_associator_inv_wire {U V W : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (hV : cellWireWords Y V) (hW : cellWireWords Y W) :
    (AlphY).realize (U := U.tensor (V.tensor W)) (V := (U.tensor V).tensor W)
        (α_ (Detectors.Alpha.aread (AlphY).obj U) (Detectors.Alpha.aread (AlphY).obj V)
          (Detectors.Alpha.aread (AlphY).obj W)).inv =
      ((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V ++ (AlphY).rword W)).hom ≫
        ((ExtCY).wordObj ((AlphY).rword U) ◁ ((ExtCY).appendIso ((AlphY).rword V) ((AlphY).rword W)).hom) ≫
        (α_ _ _ _).inv ≫
        (((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V)).inv ▷ (ExtCY).wordObj ((AlphY).rword W)) ≫
        ((ExtCY).appendIso ((AlphY).rword U ++ (AlphY).rword V) ((AlphY).rword W)).inv := by
  have h := (AlphY).realize_associator_inv U V W
  simp only [rproj_wire Y hU, rproj_wire Y hV, rproj_wire Y hW, id_tensorHom_id, Category.id_comp] at h
  exact h

/-- **The chain of the inverse associator reads at the cell as the matrix of one bijection beside the frame.** -/
theorem cellRead_associatorInvChain (T₁ T₂ T₃ : List Bool) :
    (CRc) (((ExtCY).appendIso T₁ (T₂ ++ T₃)).hom ≫ ((ExtCY).wordObj T₁ ◁ ((ExtCY).appendIso T₂ T₃).hom) ≫
        (α_ _ _ _).inv ≫ (((ExtCY).appendIso T₁ T₂).inv ▷ (ExtCY).wordObj T₃) ≫
        ((ExtCY).appendIso (T₁ ++ T₂) T₃).inv) =
      (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        OrderedCoordinateMatrix.ofEquiv (((WAY) T₁ (T₂ ++ T₃)).trans (((Equiv.refl _).prodCongr ((WAY) T₂ T₃)).trans
          ((Equiv.prodAssoc _ _ _).symm.trans ((((WAY) T₁ T₂).symm.prodCongr (Equiv.refl _)).trans
            ((WAY) (T₁ ++ T₂) T₃).symm)))) := by
  have h₁ := (ExtCY).appendIso_hom_actual T₁ (T₂ ++ T₃)
  have h₂ := (EActY).whiskerLeft_mem ((ExtCY).wordObj T₁) ((ExtCY).appendIso_hom_actual T₂ T₃)
  have h₃ := ChainData.associator_inv_actual (act := EActY) ((ExtCY).wordObj T₁) ((ExtCY).wordObj T₂)
    ((ExtCY).wordObj T₃)
  have h₄ := (EActY).whiskerRight_mem ((ExtCY).wordObj T₃) ((ExtCY).appendIso_inv_actual T₁ T₂)
  have h₅ := (ExtCY).appendIso_inv_actual (T₁ ++ T₂) T₃
  have c₄ := crComp h₄ h₅
  have c₃ := crComp h₃ ((EActY).comp_mem h₄ h₅)
  have c₂ := crComp h₂ ((EActY).comp_mem h₃ ((EActY).comp_mem h₄ h₅))
  have c₁ := crComp h₁ ((EActY).comp_mem h₂ ((EActY).comp_mem h₃ ((EActY).comp_mem h₄ h₅)))
  have r₂ := crWhiskerLeft (crWord T₁) ((ExtCY).appendIso_hom_actual T₂ T₃)
  have r₃ := crAssocInv (crWord T₁) (crWord T₂) (crWord T₃)
  have r₄ := cellRead_whiskerRight_wordObj Y T₃ ((ExtCY).appendIso_inv_actual T₁ T₂)
  simp only [c₁, c₂, c₃, c₄, crAppHom T₁ (T₂ ++ T₃), r₂, crAppHom T₂ T₃, r₃, r₄, crAppInv T₁ T₂,
    crAppInv (T₁ ++ T₂) T₃]
  exact one_kronecker_ofEquiv_chain_assoc_inv _ (crUnitary ((BWY) ((ExtCY).wordObj T₁))) _ _ _ _

/-- **The inverse associator of words of the letters `W`, `Wᵛ` reads as the reindexing of the coordinates** of their
base words (Lemmas 13.19 and 15.16). -/
theorem pairReadAll_associator_inv {U V W : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U)
    (hV : cellWireWords Y V) (hW : cellWireWords Y W) :
    pairReadAll Y (α_ U V W).inv =
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) × (Fine.wordTy (YB) ((CBaseY) V) ×
          Fine.wordTy (YB) ((CBaseY) W)))) (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U) ×
          (Fine.wordTy (YB) ((CBaseY) V) × Fine.wordTy (YB) ((CBaseY) W)))) ℂ).submatrix
        (Prod.map id fun x => ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).1,
          ((cellAppendEquiv Y U V (cellAppendEquiv Y (U ⊗ V) W x).1).2, (cellAppendEquiv Y (U ⊗ V) W x).2)))
        (Prod.map id fun x => ((cellAppendEquiv Y U (V ⊗ W) x).1,
          cellAppendEquiv Y V W (cellAppendEquiv Y U (V ⊗ W) x).2)) := by
  have e : (CRY) (α_ U V W).inv = (CRc) (((ExtCY).appendIso ((AlphY).rword U)
      ((AlphY).rword V ++ (AlphY).rword W)).hom ≫
        ((ExtCY).wordObj ((AlphY).rword U) ◁ ((ExtCY).appendIso ((AlphY).rword V) ((AlphY).rword W)).hom) ≫
        (α_ _ _ _).inv ≫
        (((ExtCY).appendIso ((AlphY).rword U) ((AlphY).rword V)).inv ▷ (ExtCY).wordObj ((AlphY).rword W)) ≫
        ((ExtCY).appendIso ((AlphY).rword U ++ (AlphY).rword V) ((AlphY).rword W)).inv) :=
    congrArg (fun φ => (CRc) φ) (realize_associator_inv_wire Y hU hV hW)
  have e' := cellRead_associatorInvChain Y ((AlphY).rword U) ((AlphY).rword V) ((AlphY).rword W)
  unfold pairReadAll
  simp only [e, e']
  exact (one_kronecker_submatrix_prodCongr (cellPairEquiv Y) _).trans
    (one_kronecker_ofEquiv_assoc_inv_eq_submatrix (cellAppendEquiv Y (U ⊗ V) W) (cellAppendEquiv Y U V)
      (cellAppendEquiv Y V W) (cellAppendEquiv Y U (V ⊗ W)))

/-- **The inverse left unitor of a word of the letters `W`, `Wᵛ` reads as `1`**: its realization is the range
projection of the word, the identity. -/
theorem pairReadAll_leftUnitor_inv {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) :
    pairReadAll Y (λ_ U).inv =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) ℂ) := by
  have e₁ : (AlphY).realize (U := U) (V := FreeMonoidalCategory.unit.tensor U)
      (λ_ (Detectors.Alpha.aread (AlphY).obj U)).inv = 𝟙 _ :=
    ((AlphY).realize_leftUnitor_inv U).trans (rproj_wire Y hU)
  have e : (CRY) (λ_ U).inv = (CRc) (𝟙 ((ExtCY).wordObj ((AlphY).rword U))) :=
    congrArg (fun φ => (CRc) φ) e₁
  have h1 := crId (crWord ((AlphY).rword U))
  unfold pairReadAll
  simp only [e, h1]
  exact Matrix.submatrix_one_equiv _

/-- **The right unitor of a word in the wire reads at the cell as the right unitor matrix beside the frame.** -/
theorem cellRead_rightUnitor_wordObj (T : List Bool) :
    (CRc) (ρ_ ((ExtCY).wordObj T)).hom =
      (1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
        CodeFamily.Carrier.rightUnitorMat (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) := by
  have h := crRUnitComp ((EActY).rightUnitor_mem ((ExtCY).wordObj T))
  simp only [Iso.inv_hom_id, crId (crWord T)] at h
  exact eq_of_one_eq_mul_conjTranspose _ _ h one_kronecker_rightUnitorMat_conj_mul

/-- The comparison of a word in the wire with its concatenation with the empty word, followed by the right unitor,
reads at the cell as the right unitor matrix after the matrix of the bijection, beside the frame. -/
theorem cellRead_appendNil_rightUnitor (T : List Bool) :
    (CRc) (((ExtCY).appendIso T []).hom ≫ (ρ_ ((ExtCY).wordObj T)).hom) =
      ((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
          CodeFamily.Carrier.rightUnitorMat (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T))) :
          Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort) × Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T)))
            (S.outer.Tup (Fine.lastTwo Y.O.sort) × (Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj T)) ×
              Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj [])))) ℂ) *
        ((1 : Matrix (S.outer.Tup (Fine.lastTwo Y.O.sort)) (S.outer.Tup (Fine.lastTwo Y.O.sort)) ℂ) ⊗ₖ
          OrderedCoordinateMatrix.ofEquiv ((WAY) T [])) := by
  exact (crComp ((ExtCY).appendIso_hom_actual T []) ((EActY).rightUnitor_mem ((ExtCY).wordObj T))).trans
    (congrArg₂ (· * ·) (cellRead_rightUnitor_wordObj Y T) (crAppHom T []))

/-- **The realization of the right unitor of a word of the letters `W`, `Wᵛ`** is the append isomorphism with the
empty word followed by the right unitor. -/
theorem realize_rightUnitor_hom_wire {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) :
    (AlphY).realize (U := U.tensor FreeMonoidalCategory.unit) (V := U)
        (ρ_ (Detectors.Alpha.aread (AlphY).obj U)).hom =
      ((ExtCY).appendIso ((AlphY).rword U) []).hom ≫ (ρ_ ((ExtCY).wordObj ((AlphY).rword U))).hom := by
  have h := (AlphY).realize_rightUnitor_hom U
  simp only [rproj_wire Y hU, Category.comp_id] at h
  exact h

/-- **The right unitor of a word of the letters `W`, `Wᵛ` reads as the reindexing of the coordinates**: the first
coordinate of a pair with the empty word. -/
theorem pairReadAll_rightUnitor_hom {U : Detectors.Alpha.AWords (LObjY)} (hU : cellWireWords Y U) :
    pairReadAll Y (ρ_ U).hom =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U)) ℂ).submatrix
        id (Prod.map id fun x => (cellAppendEquiv Y U (𝟙_ _) x).1) := by
  have e : (CRY) (ρ_ U).hom = (CRc) (((ExtCY).appendIso ((AlphY).rword U) []).hom ≫
      (ρ_ ((ExtCY).wordObj ((AlphY).rword U))).hom) :=
    congrArg (fun φ => (CRc) φ) (realize_rightUnitor_hom_wire Y hU)
  unfold pairReadAll
  simp only [e, cellRead_appendNil_rightUnitor Y ((AlphY).rword U)]
  exact one_kronecker_rightUnitorMat_mul_ofEquiv_eq_submatrix (cellPairEquiv Y) (cellAppendEquiv Y U (𝟙_ _))

/-! ### The letters `W`, `Wᵛ` -/

/-- **The coordinates of the base word of a letter `W`, `Wᵛ`** are those of its carrier `V = W_1`, `Vᵛ = W_{N−1}`:
the base word is the base letter beside the empty word. -/
def cellWireLetterEquiv : ∀ b : Bool, Fine.wordTy (YB) ((CBaseY) (FreeMonoidalCategory.of (Sum.inl b))) ≃ Fin q
  | false => Equiv.prodPUnit (Fin q)
  | true => Equiv.prodPUnit (Fin q)

/-- **The passage of the pair of points past the letter `W` is the passage of the one-slot algebra through the left
carrier of grade one** (`V = W_1`, Lemma 15.17), on the coordinates of the carrier. -/
theorem cellPairPassMat_letter_false :
    cellPairPassMat Y (FreeMonoidalCategory.of (Sum.inl false)) =
      (pairPassage (S.W 1)).submatrix (Prod.map (cellWireLetterEquiv Y false) id)
        (Prod.map id (cellWireLetterEquiv Y false)) := by
  have h : pairPassage (wordCar (PBY) ((CBaseY) (FreeMonoidalCategory.of (Sum.inl false)))) =
      successiveCarrierPassage (pairPassage Y.M.L1) (pairPassage (CodeFamily.Carrier.unitC S.outer)) :=
    pairPassage_carrierTensor Y.M.L1 (CodeFamily.Carrier.unitC S.outer)
  have h₂ : pairPassage Y.M.L1 = pairPassage (S.W 1) := congrArg pairPassage (leftL1_eq Y.M)
  calc cellPairPassMat Y (FreeMonoidalCategory.of (Sum.inl false))
      = successiveCarrierPassage (pairPassage Y.M.L1) (pairPassage (CodeFamily.Carrier.unitC S.outer)) :=
        (cellPairPassMat_eq_pairPassage Y _).trans h
    _ = successiveCarrierPassage (pairPassage (S.W 1)) (coordinateCodeExchange (D := oneSlotPt S) (X := Unit)) := by
        rw [h₂, pairPassage_unitCarrier]
    _ = (pairPassage (S.W 1)).submatrix (Prod.map (Equiv.prodPUnit (Fin q)) id)
          (Prod.map id (Equiv.prodPUnit (Fin q))) := successiveCarrierPassage_literal_right _

/-- **The passage of the pair of points past the letter `Wᵛ` is the passage of the one-slot algebra through the left
carrier of grade `N − 1`** (`Vᵛ = W_{N−1}`, Lemma 15.17), on the coordinates of the carrier. -/
theorem cellPairPassMat_letter_true :
    cellPairPassMat Y (FreeMonoidalCategory.of (Sum.inl true)) =
      (pairPassage (S.W (period - 1))).submatrix (Prod.map (cellWireLetterEquiv Y true) id)
        (Prod.map id (cellWireLetterEquiv Y true)) := by
  have h : pairPassage (wordCar (PBY) ((CBaseY) (FreeMonoidalCategory.of (Sum.inl true)))) =
      successiveCarrierPassage (pairPassage Y.M.Lv) (pairPassage (CodeFamily.Carrier.unitC S.outer)) :=
    pairPassage_carrierTensor Y.M.Lv (CodeFamily.Carrier.unitC S.outer)
  have h₂ : pairPassage Y.M.Lv = pairPassage (S.W (period - 1)) := congrArg pairPassage (leftLv_eq Y.M)
  calc cellPairPassMat Y (FreeMonoidalCategory.of (Sum.inl true))
      = successiveCarrierPassage (pairPassage Y.M.Lv) (pairPassage (CodeFamily.Carrier.unitC S.outer)) :=
        (cellPairPassMat_eq_pairPassage Y _).trans h
    _ = successiveCarrierPassage (pairPassage (S.W (period - 1)))
          (coordinateCodeExchange (D := oneSlotPt S) (X := Unit)) := by
        rw [h₂, pairPassage_unitCarrier]
    _ = (pairPassage (S.W (period - 1))).submatrix (Prod.map (Equiv.prodPUnit (Fin q)) id)
          (Prod.map id (Equiv.prodPUnit (Fin q))) := successiveCarrierPassage_literal_right _

/-- **The passage of the pair of points past a letter `W`, `Wᵛ` is the passage of the one-slot algebra through the
carrier of its letter of charge `±1`**, `l(L, 1)` for `W` and `l(L, −1)` for `Wᵛ`, on the coordinates of the carrier. -/
theorem cellPairPassMat_letter (b : Bool) :
    cellPairPassMat Y (FreeMonoidalCategory.of (Sum.inl b)) =
      (pairPassage (chargedDCarrier period S.V S.W
          (Charged.dletter period false (if b then Degree.negOne else Degree.one)))).submatrix
        (Prod.map (cellWireLetterEquiv Y b) id) (Prod.map id (cellWireLetterEquiv Y b)) := by
  cases b
  · show _ = (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.one))).submatrix _ _
    rw [chargedDCarrier_dletter_false_one S C finite]
    exact cellPairPassMat_letter_false Y
  · show _ = (pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne))).submatrix _ _
    rw [chargedDCarrier_dletter_false_negOne S]
    exact cellPairPassMat_letter_true Y

/-! ### The reading of the words of the letters `W`, `Wᵛ` at the pair of slots of the cell

The lemmas `cellWire_*` are the fields of the reading of the lifted words of a cell at its pair of slots, for the full
monoidal subcategory of the words of the letters `W`, `Wᵛ`: the actual maps `g` with `g.hom.hom` actual, the
coordinates `Fine.wordTy YB (cellLastBase U.obj)` of the base words, the passages `cellPairPassMat`, and the reading
`pairReadAll` of `g.hom`. -/

/-- **The letter `W` (`false`) or `Wᵛ` (`true`)** in the words of the letters `W`, `Wᵛ`. -/
def cellWireLetter (b : Bool) : (cellWireWords Y).FullSubcategory :=
  ⟨FreeMonoidalCategory.of (Sum.inl b), rfl⟩

/-- The coordinates of the base word of a tensor product are the pairs of coordinates of the base words. -/
def cellWireTensorEquiv (U V : (cellWireWords Y).FullSubcategory) :
    Fine.wordTy (YB) ((CBaseY) (U ⊗ V).obj) ≃ Fine.wordTy (YB) ((CBaseY) U.obj) × Fine.wordTy (YB) ((CBaseY) V.obj) :=
  cellAppendEquiv Y U.obj V.obj

/-- The coordinates of the base word of the empty word: the empty word is its own base word. -/
def cellWireUnitEquiv : Fine.wordTy (YB) ((CBaseY) (𝟙_ (cellWireWords Y).FullSubcategory).obj) ≃ Unit :=
  Equiv.refl Unit

/-- The actual maps are closed under composition. -/
theorem cellWire_act_comp {U V W : (cellWireWords Y).FullSubcategory} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom.hom ∈ (EActY).actual) (hg : g.hom.hom ∈ (EActY).actual) : (f ≫ g).hom.hom ∈ (EActY).actual :=
  (EActY).comp_mem hf hg

/-- The actual maps are closed under left whiskering. -/
theorem cellWire_act_whiskerLeft (Z : (cellWireWords Y).FullSubcategory) {U V : (cellWireWords Y).FullSubcategory}
    {f : U ⟶ V} (hf : f.hom.hom ∈ (EActY).actual) : (Z ◁ f).hom.hom ∈ (EActY).actual :=
  (EActY).whiskerLeft_mem _ hf

/-- The actual maps are closed under right whiskering. -/
theorem cellWire_act_whiskerRight {U V : (cellWireWords Y).FullSubcategory} {f : U ⟶ V}
    (hf : f.hom.hom ∈ (EActY).actual) (Z : (cellWireWords Y).FullSubcategory) : (f ▷ Z).hom.hom ∈ (EActY).actual :=
  (EActY).whiskerRight_mem _ hf

/-- The associator is actual. -/
theorem cellWire_act_assoc (U V W : (cellWireWords Y).FullSubcategory) : (α_ U V W).hom.hom.hom ∈ (EActY).actual :=
  (EActY).associator_mem _ _ _

/-- The inverse associator is actual. -/
theorem cellWire_act_assoc_inv (U V W : (cellWireWords Y).FullSubcategory) :
    (α_ U V W).inv.hom.hom ∈ (EActY).actual :=
  ChainData.associator_inv_actual (act := EActY) _ _ _

/-- The right unitor is actual. -/
theorem cellWire_act_rightUnitor (U : (cellWireWords Y).FullSubcategory) : (ρ_ U).hom.hom.hom ∈ (EActY).actual :=
  (EActY).rightUnitor_mem _

/-- The inverse left unitor is actual. -/
theorem cellWire_act_leftUnitor_inv (U : (cellWireWords Y).FullSubcategory) :
    (λ_ U).inv.hom.hom ∈ (EActY).actual :=
  ChainData.leftUnitor_inv_actual (act := EActY) _

/-- **The passage of the pair of points past a tensor product is the successive passage.** -/
theorem cellWire_pass_tensor (U V : (cellWireWords Y).FullSubcategory) :
    cellPairPassMat Y (U ⊗ V).obj =
      (successiveCarrierPassage (cellPairPassMat Y U.obj) (cellPairPassMat Y V.obj)).submatrix
        (Prod.map (cellWireTensorEquiv Y U V) id) (Prod.map id (cellWireTensorEquiv Y U V)) :=
  cellPairPassMat_tensor Y U.obj V.obj

/-- **The passage of the pair of points past the empty word is literal.** -/
theorem cellWire_pass_unit :
    cellPairPassMat Y (𝟙_ (cellWireWords Y).FullSubcategory).obj =
      (coordinateCodeExchange (D := oneSlotPt S) (X := Unit)).submatrix (Prod.map (cellWireUnitEquiv Y) id)
        (Prod.map id (cellWireUnitEquiv Y)) :=
  cellPairPassMat_unit Y

/-- **The passage of the pair of points past a letter is the passage of the one-slot algebra through the carrier of its
letter of charge `±1`**
(Theorem 15.11 and Lemma 15.17): `l(L, 1)` for `W`, `l(L, −1)` for `Wᵛ`, on the coordinates of the
carrier. -/
theorem cellWire_pass_letter (b : Bool) :
    cellPairPassMat Y (cellWireLetter Y b).obj =
      (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b)))).submatrix
        (Prod.map (cellWireLetterEquiv Y b) id) (Prod.map id (cellWireLetterEquiv Y b)) := by
  cases b <;> exact cellPairPassMat_letter Y _

/-- **The reading takes composites of actual maps to products.** -/
theorem cellWire_read_comp {U V W : (cellWireWords Y).FullSubcategory} {f : U ⟶ V} {g : V ⟶ W}
    (hf : f.hom.hom ∈ (EActY).actual) (hg : g.hom.hom ∈ (EActY).actual) :
    pairReadAll Y (f ≫ g).hom = pairReadAll Y g.hom * pairReadAll Y f.hom :=
  pairReadAll_comp Y hf hg

/-- **A map whiskered on the right reads by the right tensor rule.** -/
theorem cellWire_read_whiskerRight {U V : (cellWireWords Y).FullSubcategory} {f : U ⟶ V}
    (hf : f.hom.hom ∈ (EActY).actual) (Z : (cellWireWords Y).FullSubcategory) :
    pairReadAll Y (f ▷ Z).hom =
      (Fine.rtensorMat (pairReadAll Y f.hom) (Fine.wordTy (YB) ((CBaseY) Z.obj))).submatrix
        (Prod.map id (cellWireTensorEquiv Y V Z)) (Prod.map id (cellWireTensorEquiv Y U Z)) :=
  pairReadAll_whiskerRight Y hf Z.property

/-- **A map whiskered on the left reads by the left tensor rule** through the passage of the pair of points. -/
theorem cellWire_read_whiskerLeft (Z : (cellWireWords Y).FullSubcategory) {U V : (cellWireWords Y).FullSubcategory}
    {f : U ⟶ V} (hf : f.hom.hom ∈ (EActY).actual) :
    pairReadAll Y (Z ◁ f).hom =
      (Fine.ltensorMat (cellPairPassMat Y Z.obj) (pairReadAll Y f.hom)).submatrix
        (Prod.map id (cellWireTensorEquiv Y Z V)) (Prod.map id (cellWireTensorEquiv Y Z U)) :=
  pairReadAll_whiskerLeft Y Z.property hf

/-- **The associator reads as the reindexing of the coordinates.** -/
theorem cellWire_read_assoc (U V W : (cellWireWords Y).FullSubcategory) :
    pairReadAll Y (α_ U V W).hom.hom =
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U.obj) × (Fine.wordTy (YB) ((CBaseY) V.obj) ×
          Fine.wordTy (YB) ((CBaseY) W.obj)))) (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U.obj) ×
          (Fine.wordTy (YB) ((CBaseY) V.obj) × Fine.wordTy (YB) ((CBaseY) W.obj)))) ℂ).submatrix
        (Prod.map id fun x => ((cellWireTensorEquiv Y U (V ⊗ W) x).1,
          cellWireTensorEquiv Y V W (cellWireTensorEquiv Y U (V ⊗ W) x).2))
        (Prod.map id fun x => ((cellWireTensorEquiv Y U V (cellWireTensorEquiv Y (U ⊗ V) W x).1).1,
          ((cellWireTensorEquiv Y U V (cellWireTensorEquiv Y (U ⊗ V) W x).1).2,
            (cellWireTensorEquiv Y (U ⊗ V) W x).2))) :=
  pairReadAll_associator_hom Y U.property V.property W.property

/-- **The inverse associator reads as the reindexing of the coordinates.** -/
theorem cellWire_read_assoc_inv (U V W : (cellWireWords Y).FullSubcategory) :
    pairReadAll Y (α_ U V W).inv.hom =
      (1 : Matrix (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U.obj) × (Fine.wordTy (YB) ((CBaseY) V.obj) ×
          Fine.wordTy (YB) ((CBaseY) W.obj)))) (oneSlotPt S × (Fine.wordTy (YB) ((CBaseY) U.obj) ×
          (Fine.wordTy (YB) ((CBaseY) V.obj) × Fine.wordTy (YB) ((CBaseY) W.obj)))) ℂ).submatrix
        (Prod.map id fun x => ((cellWireTensorEquiv Y U V (cellWireTensorEquiv Y (U ⊗ V) W x).1).1,
          ((cellWireTensorEquiv Y U V (cellWireTensorEquiv Y (U ⊗ V) W x).1).2,
            (cellWireTensorEquiv Y (U ⊗ V) W x).2)))
        (Prod.map id fun x => ((cellWireTensorEquiv Y U (V ⊗ W) x).1,
          cellWireTensorEquiv Y V W (cellWireTensorEquiv Y U (V ⊗ W) x).2)) :=
  pairReadAll_associator_inv Y U.property V.property W.property

/-- **The right unitor reads as the reindexing of the coordinates.** -/
theorem cellWire_read_rightUnitor (U : (cellWireWords Y).FullSubcategory) :
    pairReadAll Y (ρ_ U).hom.hom =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U.obj))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U.obj)) ℂ).submatrix id
        (Prod.map id fun x => (cellWireTensorEquiv Y U (𝟙_ (cellWireWords Y).FullSubcategory) x).1) :=
  pairReadAll_rightUnitor_hom Y U.property

/-- **The inverse left unitor reads as the reindexing of the coordinates.** -/
theorem cellWire_read_leftUnitor_inv (U : (cellWireWords Y).FullSubcategory) :
    pairReadAll Y (λ_ U).inv.hom =
      (1 : Matrix (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U.obj))
        (oneSlotPt S × Fine.wordTy (YB) ((CBaseY) U.obj)) ℂ).submatrix
        (Prod.map id fun x => (cellWireTensorEquiv Y (𝟙_ (cellWireWords Y).FullSubcategory) U x).2) id := by
  refine (pairReadAll_leftUnitor_inv Y U.property).trans ?_
  ext ⟨a, x⟩ ⟨a', y⟩
  rfl

end RNatCell

end SymPlGH.Evaluation.Odd.Record
