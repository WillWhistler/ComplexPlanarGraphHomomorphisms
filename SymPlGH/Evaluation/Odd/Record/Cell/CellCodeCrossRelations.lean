module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodePairRelations
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLetterPassW
public import SymPlGH.Evaluation.Odd.Record.Cell.CellKeptCarrier
public import SymPlGH.Evaluation.Odd.Record.RelPassLetters
public import SymPlGH.Evaluation.Odd.Codes.PassReindex
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRelPassY
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCornerRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellOnePairRead
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBundleRight
public import SymPlGH.Evaluation.Odd.Record.PinCable
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairCarried
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation


/-!
# The crossings and the right actions of the relative units of the codes of the cell (Section 15)

Lemma 15.17 (the
crossings of the new codes are the restrictions of the passages of the physical words), Lemma 15.17 (the bundle over
the one-slot algebra `A`, its relative unit and the right `A`-action through the passage), Lemma 15.17
(right half), Section 13 (the passage through a word is the successive passage through its letters).

For the new codes of the cell (`openedNewCodes` of `cellCodes`), with the relative units scaled by the unit scales:

* `relCross_generic`, `relCrossBack_generic`, `openedSource_generic`, `reindexCarrier_successiveCablePassage`,
  `relRight_generic`, `pointConj_generic`, `frobeniusRightAction_compress`: the matrix algebra of the relations;
* `CellSortCode.cable_relB`: **a code passes an opened word as the pair passes it**, the two outer codes by `RelMix`
  and the letters `W`, `Wᵛ` by the compressed half-passages (`CellWordCode.passW_relR`);
* `openedPassPair_kept`, `source_unitary`: the pair passing an opened word is the source of this naturality, unitary;
* `cellCodes_relCross`, `cellCodes_relCrossBack`: `RelCross` and `RelCrossBack`, the crossing of two new codes being
  the restriction of the passage of the first through the opened word of the second;
* `CellWordCode.relRight`, `cellCodes_relRight`: `RelRight`, from the right action of the relative unit of the reads
  through the passage of the frame of the last two slots, read on the pairs (`framePassage_pairTupEquivAt`);
* `cellCodes_pairRightCarried`: `PairRightCarried` at any coordinates of the extended family.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_adj ofEquiv_mul mul_ofEquiv)
open scoped Kronecker

/-! ### The algebra of the crossings with the pairs -/

section Generic

/-- **A cable natural for a relative unit, restricted to the range of an isometry it keeps**: the algebra of the
relation `RelCross`. -/
theorem relCross_generic {X Y P Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype P]
    [DecidableEq P] [Fintype Q] [DecidableEq Q] (J : Matrix X Y ℂ) (R : Matrix (X × P) (P × X) ℂ)
    (rel : Matrix P Q ℂ) {src src' : Matrix (X × Q) (Q × X) ℂ} (hJ : Jᴴ * J = 1)
    (hE : ∀ a b, passageBlock R a b * (J * Jᴴ) = (J * Jᴴ) * passageBlock R a b)
    (hnat : MatrixPassNatural src' R rel) (hsrc : src = src') :
    (J ⊗ₖ (1 : Matrix P P ℂ)) * restrictProbePassage J R * (rel ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((1 : Matrix X X ℂ) ⊗ₖ rel) * src * ((1 : Matrix Q Q ℂ) ⊗ₖ J) := by
  subst hsrc
  have hb : R * ((1 : Matrix P P ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix P P ℂ)) * restrictProbePassage J R := by
    refine (matrixCarrierNaturality_iff_block _ _ _).mpr fun a b => ?_
    rw [restrictProbePassage_block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hE a b]
    simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hk : ((1 : Matrix P P ℂ) ⊗ₖ J) * (rel ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (rel ⊗ₖ (1 : Matrix X X ℂ)) * ((1 : Matrix Q Q ℂ) ⊗ₖ J) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  unfold MatrixPassNatural at hnat
  rw [← hb, Matrix.mul_assoc, hk, ← Matrix.mul_assoc, hnat]

/-- **The inverse cable natural for a relative unit, restricted to the range of an isometry the cable keeps**: the
algebra of the relation `RelCrossBack`, the cable and the source being unitary. -/
theorem relCrossBack_generic {X Y P Q : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype P]
    [DecidableEq P] [Fintype Q] [DecidableEq Q] (J : Matrix X Y ℂ) (R : Matrix (X × P) (P × X) ℂ)
    (rel : Matrix P Q ℂ) {src : Matrix (X × Q) (Q × X) ℂ} {Qm : Matrix (Q × X) (X × Q) ℂ} (hJ : Jᴴ * J = 1)
    (hE : ∀ a b, passageBlock R a b * (J * Jᴴ) = (J * Jᴴ) * passageBlock R a b) (hRu : Rᴴ * R = 1)
    (hSu : src * srcᴴ = 1) (hnat : MatrixPassNatural src R rel) (hQ : Qmᴴ = src) :
    ((1 : Matrix P P ℂ) ⊗ₖ J) * (restrictProbePassage J R)ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rel) =
      (rel ⊗ₖ (1 : Matrix X X ℂ)) * Qm * (J ⊗ₖ (1 : Matrix Q Q ℂ)) := by
  have hQ' : Qm = srcᴴ := by rw [← hQ, Matrix.conjTranspose_conjTranspose]
  subst hQ'
  have hb : R * ((1 : Matrix P P ℂ) ⊗ₖ J) = (J ⊗ₖ (1 : Matrix P P ℂ)) * restrictProbePassage J R := by
    refine (matrixCarrierNaturality_iff_block _ _ _).mpr fun a b => ?_
    rw [restrictProbePassage_block, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hE a b]
    simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hT : restrictProbePassage J R = (Jᴴ ⊗ₖ (1 : Matrix P P ℂ)) * R * ((1 : Matrix P P ℂ) ⊗ₖ J) := by
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ← mul_kronecker_mul, hJ, Matrix.mul_one, one_kronecker_one,
      Matrix.one_mul]
  have hRE : R * ((1 : Matrix P P ℂ) ⊗ₖ (J * Jᴴ)) = ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ)) * R :=
    (matrixCarrierNaturality_iff_block _ _ _).mpr hE
  have hRE' : ((1 : Matrix P P ℂ) ⊗ₖ (J * Jᴴ)) * Rᴴ = Rᴴ * ((J * Jᴴ) ⊗ₖ (1 : Matrix P P ℂ)) := by
    have h := congrArg Matrix.conjTranspose hRE
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose] using h
  have hback : Rᴴ * ((1 : Matrix X X ℂ) ⊗ₖ rel) = (rel ⊗ₖ (1 : Matrix X X ℂ)) * srcᴴ := by
    unfold MatrixPassNatural at hnat
    calc Rᴴ * ((1 : Matrix X X ℂ) ⊗ₖ rel) = Rᴴ * ((1 : Matrix X X ℂ) ⊗ₖ rel) * (src * srcᴴ) := by
          rw [hSu, Matrix.mul_one]
      _ = Rᴴ * (((1 : Matrix X X ℂ) ⊗ₖ rel) * src) * srcᴴ := by simp only [Matrix.mul_assoc]
      _ = Rᴴ * (R * (rel ⊗ₖ (1 : Matrix X X ℂ))) * srcᴴ := by rw [hnat]
      _ = (rel ⊗ₖ (1 : Matrix X X ℂ)) * srcᴴ := by rw [← Matrix.mul_assoc Rᴴ, hRu, Matrix.one_mul]
  have hTa : (restrictProbePassage J R)ᴴ =
      ((1 : Matrix P P ℂ) ⊗ₖ Jᴴ) * Rᴴ * (J ⊗ₖ (1 : Matrix P P ℂ)) := by
    rw [hT]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hTa]
  calc ((1 : Matrix P P ℂ) ⊗ₖ J) * (((1 : Matrix P P ℂ) ⊗ₖ Jᴴ) * Rᴴ * (J ⊗ₖ (1 : Matrix P P ℂ))) *
        ((1 : Matrix Y Y ℂ) ⊗ₖ rel)
      = ((1 : Matrix P P ℂ) ⊗ₖ (J * Jᴴ)) * Rᴴ * ((J ⊗ₖ (1 : Matrix P P ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ rel)) := by
        rw [← Matrix.one_mul (1 : Matrix P P ℂ), mul_kronecker_mul]
        simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = Rᴴ * ((J * Jᴴ * J) ⊗ₖ (1 : Matrix P P ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ rel) := by
        rw [hRE', Matrix.mul_assoc Rᴴ, ← Matrix.mul_assoc ((J * Jᴴ) ⊗ₖ _), ← mul_kronecker_mul, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Rᴴ * ((1 : Matrix X X ℂ) ⊗ₖ rel) * (J ⊗ₖ (1 : Matrix Q Q ℂ)) := by
        have hk2 : (J ⊗ₖ (1 : Matrix P P ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ rel) =
            ((1 : Matrix X X ℂ) ⊗ₖ rel) * (J ⊗ₖ (1 : Matrix Q Q ℂ)) := by
          rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_one]
        simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
        rw [hk2]
    _ = (rel ⊗ₖ (1 : Matrix X X ℂ)) * srcᴴ * (J ⊗ₖ (1 : Matrix Q Q ℂ)) := by rw [hback]

/-- A cable passage read on new coordinates of the carrier is the cable of the passages read on them. -/
theorem reindexCarrier_successiveCablePassage {Y Y' U V : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
    [Fintype U] [Fintype V] (e : Y' ≃ Y) (p : Matrix (Y × U) (U × Y) ℂ) (q : Matrix (Y × V) (V × Y) ℂ) :
    reindexCarrierPassage e (successiveCablePassage p q) =
      successiveCablePassage (reindexCarrierPassage e p) (reindexCarrierPassage e q) := by
  ext ⟨y, u, v⟩ ⟨⟨u', v'⟩, y'⟩
  simp only [reindexCarrierPassage, successiveCablePassage, passageBlock, Matrix.submatrix_apply,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e _).symm

/-- **The pair passing an opened word read through its coordinates**: the adjoint of the opened word passing the pair
is the pair passing its two codes and then the word read on new coordinates. -/
theorem openedSource_generic {A B W W' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W]
    [DecidableEq W] [Fintype W'] [DecidableEq W'] (pf : Matrix ((A × B) × A) (A × (A × B)) ℂ)
    (pt : Matrix ((A × B) × B) (B × (A × B)) ℂ) (Q : Matrix (W × (A × B)) ((A × B) × W) ℂ) (e : W' ≃ W) :
    ((successiveCablePassage (successiveCablePassage pf pt) Qᴴ).submatrix
        (Prod.map id ((Equiv.refl (A × B)).prodCongr e)) (Prod.map ((Equiv.refl (A × B)).prodCongr e) id))ᴴ =
      successiveCarrierPassage (successiveCarrierPassage pfᴴ ptᴴ) (reindexCarrierPassage e Q) := by
  rw [Matrix.conjTranspose_submatrix]
  have h1 : (successiveCablePassage (successiveCablePassage pf pt) Qᴴ)ᴴ =
      successiveCarrierPassage (successiveCablePassage pf pt)ᴴ Q := by
    rw [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose]
  have h2 : (successiveCablePassage pf pt)ᴴ = successiveCarrierPassage pfᴴ ptᴴ := by
    rw [successiveCarrierPassage, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have h3 : reindexCarrierPassage ((Equiv.refl (A × B)).prodCongr e)
      (successiveCarrierPassage (successiveCarrierPassage pfᴴ ptᴴ) Q) =
      successiveCarrierPassage (successiveCarrierPassage pfᴴ ptᴴ) (reindexCarrierPassage e Q) := by
    rw [← successiveCarrierPassage_reindexCarriers, reindexCarrierPassage_refl]
  rw [h1, h2]
  exact h3

end Generic

section RightGeneric

variable {H K : Type} [Fintype H] [DecidableEq H] [Fintype K] [DecidableEq K]

/-- The unit inserted on the right of a compressed column, carried by the isometry. -/
theorem insertRightUnit_compress (v : Matrix H K ℂ) (w : Matrix H Unit ℂ) :
    (v ⊗ₖ v) * insertRightUnit (vᴴ * w) = insertRightUnit (v * vᴴ * w) * v := by
  rw [Matrix.mul_assoc v]
  ext ⟨h₁, h₂⟩ k
  simp only [insertRightUnit, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, id, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single k (fun a _ ha => by simp [ha]) (by simp)]
  simp only [ite_true, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring_nf

/-- **The right action of a compressed product on a compressed column in the range is the compression of the right
action.** -/
theorem frobeniusRightAction_compress (m : Matrix H (H × H) ℂ) (v : Matrix H K ℂ) (w : Matrix H Unit ℂ)
    (hw : v * vᴴ * w = w) :
    frobeniusRightAction (vᴴ * m * (v ⊗ₖ v)) (vᴴ * w) = vᴴ * frobeniusRightAction m w * v := by
  unfold frobeniusRightAction
  rw [Matrix.mul_assoc, insertRightUnit_compress, hw]
  simp only [Matrix.mul_assoc]

/-- The right multiplication by a column is its right action. -/
theorem rightMulM_col (m : Matrix H (H × H) ℂ) (a : Matrix H Unit ℂ) :
    rightMulM m (fun g => a g ()) = frobeniusRightAction m a := by
  ext i j
  rw [frobeniusRightAction_apply]
  rfl

/-- **The right action of a compressed product at a compressed column, read through an isometry**: the algebra of
the relation `RelRight` at a code on its range. -/
theorem relRight_generic {I k : Type} [Fintype k] [DecidableEq k] [Fintype I]
    (m : Matrix H (H × H) ℂ) (emb : Matrix I H ℂ) (rI : Matrix H k ℂ) (E D1 : Matrix H H ℂ) (Q : Matrix I I ℂ)
    (w : Matrix H Unit ℂ) (hE : rI * rIᴴ = E) (hEr : E * rI = rI) (hw : E * w = w)
    (hL : frobeniusRightAction m w = D1 * E) (hED : E * D1 = D1 * E) (hQ : emb * D1 = Q * emb) :
    emb * rI * frobeniusRightAction (rIᴴ * m * (rI ⊗ₖ rI)) (rIᴴ * w) = Q * (emb * rI) * (1 : Matrix k k ℂ) := by
  rw [frobeniusRightAction_compress m rI w (by rw [hE, hw]), hL]
  have h1 : emb * rI * (rIᴴ * (D1 * E) * rI) = emb * (rI * rIᴴ) * D1 * (E * rI) := by
    simp only [Matrix.mul_assoc]
  rw [h1, hE, hEr, Matrix.mul_assoc emb E D1, hED, ← Matrix.mul_assoc emb D1 E, hQ, Matrix.mul_assoc (Q * emb) E rI,
    hEr, Matrix.mul_one, Matrix.mul_assoc]

end RightGeneric

/-- **A conjugated point projection read through the coordinates of a pair beside a word**: the conjugation by a
passage `T` of the projection onto the tuple `e₁ p` beside the identity, read through `e₁ × e₂`, is the conjugation by
the passage `S` read on the pairs of the projection onto `p`, read through `1 × e₂`. -/
theorem pointConj_generic {A Tp W W' : Type} [Fintype A] [DecidableEq A] [Fintype Tp] [DecidableEq Tp] [Fintype W]
    [DecidableEq W] [Fintype W'] [DecidableEq W'] (T : Matrix (W × Tp) (Tp × W) ℂ) (e₁ : A ≃ Tp) (e₂ : W' ≃ W)
    (p : A) {S : Matrix (W × A) (A × W) ℂ}
    (hS : T.submatrix ((Equiv.refl W).prodCongr e₁) (e₁.prodCongr (Equiv.refl W)) = S)
    {D : Matrix Tp Tp ℂ} (hD : D = diagonal (Pi.single (e₁ p) (1 : ℂ))) {D' : Matrix A A ℂ}
    (hD' : D' = diagonal (Pi.single p (1 : ℂ))) :
    ofEquiv (e₁.prodCongr e₂).symm * (Tᴴ * ((1 : Matrix W W ℂ) ⊗ₖ D) * T) =
      (ofEquiv ((Equiv.refl A).prodCongr e₂))ᴴ * (Sᴴ * ((1 : Matrix W W ℂ) ⊗ₖ D') * S) *
        ofEquiv ((Equiv.refl A).prodCongr e₂) * ofEquiv (e₁.prodCongr e₂).symm := by
  subst hS hD hD'
  have hD : ((1 : Matrix W W ℂ) ⊗ₖ diagonal (Pi.single p (1 : ℂ))) =
      ((1 : Matrix W W ℂ) ⊗ₖ diagonal (Pi.single (e₁ p) (1 : ℂ))).submatrix ((Equiv.refl W).prodCongr e₁)
        ((Equiv.refl W).prodCongr e₁) := by
    ext ⟨w, a⟩ ⟨w', a'⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      Matrix.diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Pi.single_apply]
  have hS : (T.submatrix ((Equiv.refl W).prodCongr e₁) (e₁.prodCongr (Equiv.refl W)))ᴴ *
      ((1 : Matrix W W ℂ) ⊗ₖ diagonal (Pi.single p (1 : ℂ))) *
      T.submatrix ((Equiv.refl W).prodCongr e₁) (e₁.prodCongr (Equiv.refl W)) =
      (Tᴴ * ((1 : Matrix W W ℂ) ⊗ₖ diagonal (Pi.single (e₁ p) (1 : ℂ))) * T).submatrix
        (e₁.prodCongr (Equiv.refl W)) (e₁.prodCongr (Equiv.refl W)) := by
    rw [hD, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hS]
  simp only [ofEquiv_adj, ofEquiv_mul, mul_ofEquiv, Matrix.submatrix_submatrix]
  ext ⟨a, w⟩ ⟨t, z⟩
  simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm, id, Equiv.apply_symm_apply]

/-- **The right multiplication of the frame of the pair by a point is the diagonal point projection**, the crossings
of the two outer codes being literal (Section 13). -/
theorem pairRightMul_outer {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
    {period : ℕ} [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
    (S : ChargedSupportInputs D period pair) [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
    (p : S.outer.X false × S.outer.X true) :
    pairRightMul S.outer p = diagonal (Pi.single p 1) := by
  have h := frobeniusRightAction_frameMul_two (F := S.outer) ![false, true]
    (outer_cross_block (S := S) (b0 := false) (b1 := true) (by decide))
    (Matrix.of fun τ (_ : Unit) => if pairTupEquiv' S.outer τ = p then (1 : ℂ) else 0)
  unfold pairRightMul
  rw [show (fun x => if pairTupEquiv' S.outer x = p then (1 : ℂ) else 0) =
    fun g => (Matrix.of fun τ (_ : Unit) => if pairTupEquiv' S.outer τ = p then (1 : ℂ) else 0) g () from rfl,
    rightMulM_col, h]
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, Matrix.of_apply, Equiv.apply_symm_apply,
    Pi.single_apply, EmbeddingLike.apply_eq_iff_eq]

/-- **The pair passing the old carrier of a word of charged letters** is the pair passing the letters one by one. -/
theorem slotPairPass_oldWordCarrier {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} [NeZero period]
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)} (S : ChargedSupportInputs D period pair) :
    ∀ w : List (Fin (Charged.dLetters period)), slotPairPass (oldWordCarrier S w) =
      listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a)) w
  | [] => slotPairPass_unitC
  | _ :: w => (slotPairPass_tensor _ _).trans (congrArg (successiveCarrierPassage _) (slotPairPass_oldWordCarrier S w))

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.YB Notation.PcY Notation.CBaseY Notation.PTE Notation.AlphY

/-- **The passages of the pair through the letters of the base word of a word of the cell**, read on the coordinates
of its opened word: the pair passing the letters one by one. -/
theorem reindex_slotPairPass_kept (U : Detectors.Alpha.AWords (LObjY)) :
    reindexCarrierPassage (cellKeptEquiv Y U) (slotPairPass (wordCar (PcY) ((CBaseY) U))) =
      listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a)) (keptWord Y U) :=
  (reindexCarrier_successiveCablePassage _ _ _).trans
    ((congrArg (fun Q => slotPairPass Q) (oldWordCarrier_wireKept Y ((AlphY).rword U)).symm).trans
      (slotPairPass_oldWordCarrier S _))


namespace CellWordCode

variable {Y} {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)

/-- **The right multiplication by the image of a point of the pair is, in the opened coordinates of the code, the
pair passing the base word, the point projection, and the pair passing back** (Lemma 15.17, `RelRight` at a code of
the cell on its range). -/
theorem relRight (p : S.outer.X false × S.outer.X true) :
    K.embR * frobeniusRightAction K.codeR.m (Matrix.of fun h (_ : Unit) => K.relB h p) =
      (ofEquiv (keptPairCoords (Y := Y) (U := U)))ᴴ * ((slotPairPass (wordCar (PcY) ((CBaseY) U)))ᴴ *
        ((1 : Matrix (Fine.wordTy (YB) ((CBaseY) U)) (Fine.wordTy (YB) ((CBaseY) U)) ℂ) ⊗ₖ pairRightMul S.outer p) *
        slotPairPass (wordCar (PcY) ((CBaseY) U))) * ofEquiv (keptPairCoords (Y := Y) (U := U)) * K.embR *
        K.codeR.P := by
  rw [K.relB_col p]
  have hED : K.code.P * (show Matrix K.code.H K.code.H ℂ from passRightAct
      (copyReg (S.outer.Tup (Fine.lastTwo Y.O.sort))) K.reads.PT (Pi.single ((PTE) p) 1)) =
      (show Matrix K.code.H K.code.H ℂ from passRightAct (copyReg (S.outer.Tup (Fine.lastTwo Y.O.sort))) K.reads.PT
        (Pi.single ((PTE) p) 1)) * K.code.P := K.reads.E_right _
  exact relRight_generic K.code.m K.emb K.rangeIso K.code.P _ _ (K.relCol ((PTE) p)) K.rangeIso_range
    ((congrArg (· * K.rangeIso) K.rangeIso_range).symm.trans (by rw [Matrix.mul_assoc, K.rangeIso_iso,
      Matrix.mul_one])) (K.code_P_relCol _)
    (K.reads.rel_rightMul K.hab ((PTE) p)) hED
    (pointConj_generic K.reads.T (PTE) (cellKeptEquiv Y U) p
      (framePassage_pairTupEquivAt (cell_lastTwo Y.M Y.O Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec)
        (wordCar (PcY) ((CBaseY) U))) (rightMulR_copyReg _) (pairRightMul_outer S p))

end CellWordCode
namespace CellSortCode

variable {Y} (c : CellSortCode Y) (hper : 2 < period)

set_option hygiene false in
local notation "Oc" => (c.leftCode hper).toOpenedCode Y.M Y.conj Y.keep Y.xfer

/-- The code passes a letter `W` or `Wᵛ` as the pair passes its charged carrier, for the scaled relative unit. -/
theorem letter_relB (b : Bool) :
    MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (shoreDLetter period (wireLetter b))))
      ((Oc).letterPass (shoreDLetter period (wireLetter b))) c.K.relB := by
  have h := cellLeftOpenedCode_letterPass_wire Y c.K c.Pw hper c.Hd b
  unfold CellSortCode.leftCode
  rw [h]
  exact MatrixPassNatural.smul c.K.b (c.K.passW_relR c.Pw b)

/-- **The code passes the letters of a word of `W`, `Wᵛ` as the pair passes them**, letter by letter. -/
theorem wordCable_relB : ∀ l : List Bool,
    MatrixPassNatural (listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a)) (wireKept period l))
      ((Oc).wordCable (wireKept period l)) c.K.relB
  | [] => literal_passNatural _
  | b :: l => MatrixPassNatural.successiveCarrier (c.letter_relB hper b) (wordCable_relB l)

/-- The code passes an outer code as the pair passes it, for the scaled relative unit (`RelMix` at the code). -/
theorem mix_relB (s : Bool) :
    MatrixPassNatural (codePassPair S.outer s)ᴴ (oldMix S (Oc).code (Oc).word (Oc).emb s)ᴴ c.K.relB :=
  rel_smul_generic _ _ _ c.K.b (cellCode_relMix Y c.K c.Pw c.Hd s)

/-- **The code passes an opened word as the pair passes it**: the two outer codes and then the letters. -/
theorem cable_relB (l : List Bool) :
    MatrixPassNatural (successiveCarrierPassage (successiveCarrierPassage (codePassPair S.outer false)ᴴ
        (codePassPair S.outer true)ᴴ) (listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a))
          (wireKept period l)))
      ((Oc).cable (wireKept period l)) c.K.relB :=
  MatrixPassNatural.successiveCarrier (MatrixPassNatural.successiveCarrier (c.mix_relB hper false)
    (c.mix_relB hper true)) (c.wordCable_relB hper l)

end CellSortCode

/-- **The pair passing the opened word of a code of the cell**, as in `RelCross`: the adjoint of the opened word
passing the pair, read through the coordinates of the pairs beside the base word, is the pair passing the two outer
codes and then the letters of the opened word. -/
theorem openedPassPair_kept (U : Detectors.Alpha.AWords (LObjY)) :
    ((openedPassPair S.outer (PcY) ((CBaseY) U)).submatrix (Prod.map id (CellWordCode.keptPairCoords (Y := Y) (U := U)))
        (Prod.map (CellWordCode.keptPairCoords (Y := Y) (U := U)) id))ᴴ =
      successiveCarrierPassage (successiveCarrierPassage (codePassPair S.outer false)ᴴ (codePassPair S.outer true)ᴴ)
        (listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a)) (keptWord Y U)) :=
  (openedSource_generic _ _ _ (cellKeptEquiv Y U)).trans (congrArg _ (reindex_slotPairPass_kept Y U))

/-- The pair passing an opened word of the cell, as the source of `RelCross`, is unitary. -/
theorem source_unitary (U : Detectors.Alpha.AWords (LObjY)) :
    successiveCarrierPassage (successiveCarrierPassage (codePassPair S.outer false)ᴴ (codePassPair S.outer true)ᴴ)
        (listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a)) (keptWord Y U)) *
      (successiveCarrierPassage (successiveCarrierPassage (codePassPair S.outer false)ᴴ (codePassPair S.outer true)ᴴ)
        (listCable (fun a => pairPassage (chargedDCarrier period S.V S.W a)) (keptWord Y U)))ᴴ = 1 := by
  have hc : ∀ s, (codePassPair S.outer s)ᴴ * codePassPair S.outer s = 1 ∧
      codePassPair S.outer s * (codePassPair S.outer s)ᴴ = 1 := fun s => by
    rw [show codePassPair S.outer s = (pinCarrier S).pass s from (pinCarrier_pass S s).symm]
    exact (pinCarrier S).unitary s
  have hA := successiveCarrierPassage_unitary (codePassPair S.outer false)ᴴ (codePassPair S.outer true)ᴴ
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (hc false).2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (hc false).1)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (hc true).2)
    (by rw [Matrix.conjTranspose_conjTranspose]; exact (hc true).1)
  have hB := pairPassage_unitary (oldWordCarrier S (keptWord Y U))
  rw [← slotPairPass_oldWordCarrier S (keptWord Y U)]
  exact (successiveCarrierPassage_unitary _ _ hA.1 hA.2 hB.1 hB.2).2

section Family

variable (sc : RNatSort → CellSortCode Y) (hper : 2 < period)
  (L : CrossLaws (cellCodes Y fun t => (sc t).leftCode hper))

end Family

end RNatCell

end SymPlGH.Evaluation.Odd.Record
