module

public import SymPlGH.Evaluation.Odd.Record.CodePartNatural
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotPairsHom
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutRange
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightPairNew
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightRelations


/-!
# The relative passage of a code is natural, and so the code part is natural for the later pairs (Lemma 15.17)

Lemma 15.17, Lemma 13.19 (an opened map is a morphism when it is natural for the
passages of the codes; crossings extend to words by cabling and satisfy the braid relations).

* `hom_of_halfBraid`: **a crossing of two carriers half-braided with every code is natural** from one tensor order to
  the other;
* `slotPairPass_adj_hom`: the pair passing back through a carrier is natural (`halfBraid_pairStrand`);
* `relMixOpened_hom`: **the opened coordinates of a new code are natural** (F2, `RelMixOpened`);
* `codeRelBox_eq`, `codeRelBox_hom`: **the relative passage of a code, opened, is `(p₁ᴴ ⊗ 1) α (1 ⊗ Λ) G`**, the passage
  `G` of the code through the strand, and so it is natural;
* `codePart_natural_of_hom`: **the code part is natural for the later pairs** (`codePart_natural_apply`,
  `slotPairsPass_hom`, `slotPairsPass_tensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_refl ofEquiv_prod ofEquiv_mul mul_ofEquiv ofEquiv_adj
  ofEquiv_trans)
open scoped Kronecker

section HalfBraidHom

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {U X : Type} [Fintype U] [DecidableEq U]
  [Fintype X] [DecidableEq X]

/-- **A crossing of two carriers half-braided with every code is natural**: `S` crossing `U` over `X` intertwines
the passages of the codes through `U ⊗ X` and `X ⊗ U`. -/
theorem hom_of_halfBraid (A : F.Carrier U) (B : F.Carrier X) (S : Matrix (X × U) (U × X) ℂ)
    (h : ∀ s, ProbeHalfBraid (A.pass s) (B.pass s) S) : CodeFamily.Carrier.Hom (A.tensor B) (B.tensor A) S := by
  intro s a b
  ext ⟨x, u⟩ ⟨u', x'⟩
  have e := congrFun (congrFun (h s b a u' u) x) x'
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, passageBlock,
    Finset.mul_sum, Fintype.sum_prod_type] at e
  simp only [Matrix.mul_apply, CodeFamily.Carrier.tensor_pass, passageBlock, successiveCarrierPassage_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Eq.trans ?_ (e.trans ?_)
  · refine Finset.sum_comm.trans ?_
    refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring

end HalfBraidHom

section Factors

variable {F : CodeFamily Bool}

open FrameChain

/-- **The pair passing back through a carrier is natural**: `p₁ᴴ` takes the carrier beside the pair to the pair beside
the carrier. -/
theorem slotPairPass_adj_hom {X : Type} [Fintype X] [DecidableEq X] (Xc : F.Carrier X) :
    CodeFamily.Carrier.Hom (Xc.tensor (pairCarrier F)) ((pairCarrier F).tensor Xc) (slotPairPass Xc)ᴴ :=
  hom_of_halfBraid Xc (pairCarrier F) _ (halfBraid_pairStrand Xc)

/-- A passage read on new coordinates of the passing strand, after the identification. -/
theorem ofEquiv_kron_mul_submatrix {Z I S : Type} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
    [Fintype S] [DecidableEq S] (e : I ≃ Z) (Mx : Matrix (Z × S) (S × Z) ℂ) :
    (ofEquiv e ⊗ₖ (1 : Matrix S S ℂ)) * Mx.submatrix (Prod.map e id) (Prod.map id e) =
      Mx * ((1 : Matrix S S ℂ) ⊗ₖ ofEquiv e) := by
  have h1 : (1 : Matrix S S ℂ) = ofEquiv (Equiv.refl S) := ofEquiv_refl.symm
  rw [h1, ofEquiv_prod, ofEquiv_prod, ofEquiv_mul, mul_ofEquiv]
  ext ⟨z, s⟩ ⟨s', i⟩
  simp [Matrix.submatrix_apply]

/-- **The opened coordinates of a new code are natural** (F2, `RelMixOpened`): the isometry of the new code into the
pair beside its cell word intertwines the passages of the old codes. -/
theorem relMixOpened_hom {τ : Type} [Fintype τ] [DecidableEq τ] {G : FrobCodeFamily τ}
    {M : FrobMixedCrossing F.toFrob G} {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)]
    {Pcar : ∀ a, F.Carrier (Yl a)} {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
    {emb : ∀ t, Matrix (I t) (G.code t).H ℂ} {lw : τ → Word L}
    {eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t)} (hrel : RelMixOpened F G M Pcar emb lw eI)
    (t : τ) (A : F.Carrier (G.code t).H) (hA : ∀ s, A.pass s = M.mix s t) :
    CodeFamily.Carrier.Hom A ((pairCarrier F).tensor (Fine.wordCar Pcar (lw t))) (ofEquiv (eI t) * emb t) := by
  refine CodeFamily.Carrier.hom_of_pass fun s => ?_
  have h := hrel s t
  have e1 : (ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) =
      (ofEquiv (eI t) ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ)) *
        (emb t ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ ofEquiv (eI t)) *
      ((1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ emb t) =
      (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ (ofEquiv (eI t) * emb t) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have key : ((ofEquiv (eI t) * emb t) ⊗ₖ (1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ)) * M.mix s t =
      codePassOpened F Pcar s (lw t) *
        ((1 : Matrix (F.toFrob.code s).H (F.toFrob.code s).H ℂ) ⊗ₖ (ofEquiv (eI t) * emb t)) := by
    rw [e1, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ofEquiv_kron_mul_submatrix, Matrix.mul_assoc, e2]
  rw [CodeFamily.Carrier.tensor_pass, pairCarrier_pass, hA]
  exact key.symm

end Factors

section RelHom

variable {F : CodeFamily Bool} {H X Wt I : Type} [Fintype H] [DecidableEq H] [Fintype X] [DecidableEq X]
  [Fintype Wt] [DecidableEq Wt] [Fintype I] [DecidableEq I]

open FrameChain

/-- **The relative passage of a code, opened, is the pair passing back after the identification after the passage of
the code through the strand**, given the passage `Gt` of the code through the strand (`hT`). -/
theorem codeRelBox_eq (Xc : F.Carrier X) (e : I ≃ (F.X false × F.X true) × Wt) (emb : Matrix I H ℂ)
    (Q : Matrix (X × I) (I × X) ℂ) (Gt : Matrix (X × H) (H × X) ℂ) (hT : MatrixPassNatural Gt Q emb) :
    ((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
        (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
          (Equiv.prodAssoc X (F.X false × F.X true) Wt) id * ((ofEquiv e * emb) ⊗ₖ (1 : Matrix X X ℂ)) =
      ((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) * (CodeFamily.Carrier.assocMat X (F.X false × F.X true) Wt *
        (((1 : Matrix X X ℂ) ⊗ₖ (ofEquiv e * emb)) * Gt)) := by
  rw [Matrix.mul_assoc, Record.relCodeSplit_submatrix_mul]
  have hE : (ofEquiv e)ᴴ * ofEquiv e = 1 := by rw [ofEquiv_adj, ofEquiv_trans, Equiv.self_trans_symm, ofEquiv_refl]
  have h1 : ((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ *
      ((ofEquiv e * emb) ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ (ofEquiv e * emb)) * Gt := by
    rw [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_assoc, ← mul_kronecker_mul, ← Matrix.mul_assoc,
      hE, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, hT, ← Matrix.mul_assoc, ← mul_kronecker_mul,
      Matrix.one_mul]
  rw [h1]
  congr 1
  ext ⟨⟨x, p⟩, w⟩ k
  rw [CodeFamily.Carrier.assocMat_mul_apply]
  rfl

/-- **The relative passage of a code is natural** (Lemmas 15.17 and 13.19): from the code beside the strand to the
pair beside the strand beside the word of the code, given the passage `Gt` of the code through the strand,
half-braided with the old codes, and the opened coordinates of the code natural. -/
theorem codeRelBox_hom (A : F.Carrier H) (Xc : F.Carrier X) (Wc : F.Carrier Wt) (e : I ≃ (F.X false × F.X true) × Wt)
    (emb : Matrix I H ℂ) (Q : Matrix (X × I) (I × X) ℂ) (Gt : Matrix (X × H) (H × X) ℂ)
    (hT : MatrixPassNatural Gt Q emb) (hG : ∀ s, ProbeHalfBraid (A.pass s) (Xc.pass s) Gt)
    (hΛ : CodeFamily.Carrier.Hom A ((pairCarrier F).tensor Wc) (ofEquiv e * emb)) :
    CodeFamily.Carrier.Hom (A.tensor Xc) (((pairCarrier F).tensor Xc).tensor Wc)
      (((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
        (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
          (Equiv.prodAssoc X (F.X false × F.X true) Wt) id * ((ofEquiv e * emb) ⊗ₖ (1 : Matrix X X ℂ))) := by
  rw [codeRelBox_eq Xc e emb Q Gt hT]
  exact (((hom_of_halfBraid A Xc Gt hG).comp (CodeFamily.Carrier.Hom.kron (CodeFamily.Carrier.Hom.id Xc) hΛ)).comp
    (CodeFamily.Carrier.Hom.assoc Xc (pairCarrier F) Wc)).comp (CodeFamily.Carrier.Hom.kron (slotPairPass_adj_hom Xc)
      (CodeFamily.Carrier.Hom.id Wc))

/-- **The code part is natural for the later pairs** (Lemmas 15.17 and 13.19): with the relative passage of the code
natural (`codeRelBox_hom`), the passage back of the `n` later pairs through the pair after the code part is the
relative passage after the pairs pass back through the code. -/
theorem codePart_natural_of_hom (A : F.Carrier H) (Xc : F.Carrier X) (Wc : F.Carrier Wt)
    (e : I ≃ (F.X false × F.X true) × Wt) (emb : Matrix I H ℂ) (Q : Matrix (X × I) (I × X) ℂ)
    (Gt : Matrix (X × H) (H × X) ℂ) (hT : MatrixPassNatural Gt Q emb)
    (hG : ∀ s, ProbeHalfBraid (A.pass s) (Xc.pass s) Gt)
    (hΛ : CodeFamily.Carrier.Hom A ((pairCarrier F).tensor Wc) (ofEquiv e * emb)) (n : ℕ) {Wr : Type} [Fintype Wr]
    [DecidableEq Wr] (G : Fin n → F.X false × F.X true) (U : F.X false × F.X true) (r : X × (Wt × Wr)) (h : H)
    (g : Fin n → F.X false × F.X true) (y : X × Wr) :
    ∑ f : Fin (n + 1) → F.X false × F.X true, star (slotPairsPass (pairCarrier F) n (f 0, Fin.tail f) (G, U)) *
        (Record.relCodeSplitRHS (Wr := Wr) (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true)
            (slotPairsPass Xc n) (slotPairsPass Wc n)
            (((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
              (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
                (Equiv.prodAssoc X (F.X false × F.X true) Wt) id) *
          ((1 : Matrix ((F.X false × F.X true) × Wt) ((F.X false × F.X true) × Wt) ℂ) ⊗ₖ
            ((slotPairsPass Xc n) ⊗ₖ (1 : Matrix Wr Wr ℂ)).submatrix
              (Equiv.prodAssoc X (Fin n → F.X false × F.X true) Wr).symm id) *
          ((ofEquiv e * emb) ⊗ₖ (1 : Matrix (((Fin n → F.X false × F.X true) × X) × Wr)
            (((Fin n → F.X false × F.X true) × X) × Wr) ℂ))) ((f, r.1), r.2) (h, (g, y.1), y.2) =
      ∑ h' : H, (if r.2.2 = y.2 then
          (((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
            (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
              (Equiv.prodAssoc X (F.X false × F.X true) Wt) id * ((ofEquiv e * emb) ⊗ₖ (1 : Matrix X X ℂ)))
            ((U, r.1), r.2.1) (h', y.1) else 0) * star (slotPairsPass A n (h, g) (G, h')) := by
  have hb := codeRelBox_hom A Xc Wc e emb Q Gt hT hG hΛ
  have hbox : ∀ a b : Fin n → F.X false × F.X true,
      (passageBlock (successiveCarrierPassage (successiveCarrierPassage (slotPairsPass (pairCarrier F) n)
        (slotPairsPass Xc n)) (slotPairsPass Wc n)) a b)ᴴ *
        (((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
          (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
            (Equiv.prodAssoc X (F.X false × F.X true) Wt) id * ((ofEquiv e * emb) ⊗ₖ (1 : Matrix X X ℂ))) =
      (((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
          (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
            (Equiv.prodAssoc X (F.X false × F.X true) Wt) id * ((ofEquiv e * emb) ⊗ₖ (1 : Matrix X X ℂ))) *
        (passageBlock (successiveCarrierPassage (slotPairsPass A n) (slotPairsPass Xc n)) a b)ᴴ := by
    intro a b
    have h1 := slotPairsPass_hom hb.adjoint n a b
    rw [slotPairsPass_tensor ((pairCarrier F).tensor Xc) Wc, slotPairsPass_tensor (pairCarrier F) Xc,
      slotPairsPass_tensor A Xc] at h1
    have h2 := congrArg conjTranspose h1
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h2 ⊢
    exact h2.symm
  have a := Record.codePart_natural_apply (Wr := Wr) (Fin.consEquiv fun _ : Fin (n + 1) => F.X false × F.X true)
    (slotPairsPass Xc n) (slotPairsPass Wc n)
    (((slotPairPass Xc)ᴴ ⊗ₖ (1 : Matrix Wt Wt ℂ)) *
      (((1 : Matrix X X ℂ) ⊗ₖ ofEquiv e) * Q * (ofEquiv e ⊗ₖ (1 : Matrix X X ℂ))ᴴ).submatrix
        (Equiv.prodAssoc X (F.X false × F.X true) Wt) id) (ofEquiv e * emb) (slotPairsPass (pairCarrier F) n)
    (slotPairsPass A n) (slotPairsPass_unitary Xc n).1 hbox G U r h g y
  exact a

end RelHom

end SymPlGH.Evaluation.Odd.Codes
