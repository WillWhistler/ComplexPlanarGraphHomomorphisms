module

public import SymPlGH.Paper.Section15Lemma1572WholeListRegroup
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedRightOld
public import SymPlGH.Evaluation.Odd.Record.Adjoined.AdjoinedPresentRight

/-!
# Lemma 15.72(iii), the projection rule with the larger numbering: the parts at the old places, summed, through
# the presentation

Paragraph *The projection rule with the larger numbering* of Lemma 15.67. For a carrier `Y` of the old codes and a
passage `S` of `Y` through the cell word of the new points, let

  `K(Θ) = (1_A ⊗ S)(Θ τᴴ ⊗ 1)`,  `τ` the passage of the frame `A` with the pairs through `Y`

(`adjoinedThetaPass`; for `Θ = Θ_c` this is the passage at the place `c` read on the bundle). If the parts `Θ` add up
to `1` on the old regular range, then the presentation `J` carries `K(Θ)` to the adjoint of the passage of the regular
frame through the carrier `W` of the whole family: `(Jᴴ ⊗ 1) K(Θ) (1 ⊗ J) = (p_W)ᴴ`
(`presented_thetaPass_compress`), when the new codes pass `Y` as their pairs and then their cell words.

* `adjoinedThetaPass`, `adjoinedThetaPass_sum`: `K(Θ)`, additive in `Θ`;
* `adjoinedThetaPass_adjoint`: `K(Xᴴ)` with `S = Vᴴ` is the adjoint of the successive passage of `X` and `V`;
* `framePassage_adjoined_compress`: the passage of the frame with the pairs, read on the old regular range, is
  `adjoinedPass`;
* `adjoinedPass_regroup`: with the cell word after it, it is the regrouped passage of the presentation;
* `presented_thetaPass_compress`: **`(Jᴴ ⊗ 1) K(Θ) (1 ⊗ J) = (p_W)ᴴ`**.

Paper: Lemma 15.67 (the projection rule with the larger numbering); Lemmas 13.19, 15.17, 15.60.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Codes.FrameChain SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Decision.Spaces
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

namespace FrameChainRange

section Algebra

variable {A Tw Y : Type} [Fintype A] [DecidableEq A] [Fintype Tw] [DecidableEq Tw] [Fintype Y] [DecidableEq Y]

/-- **`K_Z = (1_A ⊗ S)(Z ⊗ 1)`**: the carrier passes back the frame `A` by `Z`, then the word by `S`. -/
def thetaPassOf (Z : Matrix (A × Y) (Y × A) ℂ) (S : Matrix (Tw × Y) (Y × Tw) ℂ) :
    Matrix ((A × Tw) × Y) (Y × (A × Tw)) ℂ :=
  ((1 : Matrix A A ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc A Tw Y) (Equiv.prodAssoc A Y Tw) *
    (Z ⊗ₖ (1 : Matrix Tw Tw ℂ)).submatrix id (Equiv.prodAssoc Y A Tw).symm

/-- **`K(Θ) = (1_A ⊗ S)(Θ τᴴ ⊗ 1)`**, `τ` the passage of the frame through the carrier. -/
abbrev adjoinedThetaPass (Θ : Matrix (A × Y) (A × Y) ℂ) (τ : Matrix (Y × A) (A × Y) ℂ)
    (S : Matrix (Tw × Y) (Y × Tw) ℂ) : Matrix ((A × Tw) × Y) (Y × (A × Tw)) ℂ :=
  thetaPassOf (Θ * τᴴ) S

theorem thetaPassOf_sum {κ : Type} (s : Finset κ) (Z : κ → Matrix (A × Y) (Y × A) ℂ)
    (S : Matrix (Tw × Y) (Y × Tw) ℂ) :
    thetaPassOf (∑ c ∈ s, Z c) S = ∑ c ∈ s, thetaPassOf (Z c) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold thetaPassOf
    ext i j
    simp [Matrix.mul_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold thetaPassOf
    rw [← Matrix.mul_add]
    congr 1
    ext i j
    simp [Matrix.add_apply, Matrix.kroneckerMap_apply, add_mul]

theorem adjoinedThetaPass_sum {κ : Type} (s : Finset κ) (Θ : κ → Matrix (A × Y) (A × Y) ℂ)
    (τ : Matrix (Y × A) (A × Y) ℂ) (S : Matrix (Tw × Y) (Y × Tw) ℂ) :
    adjoinedThetaPass (∑ c ∈ s, Θ c) τ S = ∑ c ∈ s, adjoinedThetaPass (Θ c) τ S := by
  unfold adjoinedThetaPass
  rw [Matrix.sum_mul, thetaPassOf_sum]

/-- **`K_{Xᴴ}` with `S = Vᴴ` is the adjoint of the successive passage of `X` and `V`.** -/
theorem thetaPassOf_adjoint (X : Matrix (Y × A) (A × Y) ℂ) (V : Matrix (Y × Tw) (Tw × Y) ℂ) :
    thetaPassOf Xᴴ Vᴴ = (successiveCablePassage X V)ᴴ := by
  unfold thetaPassOf
  ext ⟨⟨a, w⟩, y⟩ ⟨y', ⟨a', w'⟩⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id,
    successiveCablePassage, passageBlock]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, star_sum, star_mul']
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem thetaPassOf_compress_left {A' : Type} [Fintype A'] [DecidableEq A'] (ι : Matrix A A' ℂ)
    (S : Matrix (Tw × Y) (Y × Tw) ℂ) :
    ((ιᴴ ⊗ₖ (1 : Matrix Tw Tw ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) *
        ((1 : Matrix A A ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc A Tw Y) (Equiv.prodAssoc A Y Tw) =
      ((1 : Matrix A' A' ℂ) ⊗ₖ S).submatrix (Equiv.prodAssoc A' Tw Y) (Equiv.prodAssoc A' Y Tw) *
        ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ (1 : Matrix Tw Tw ℂ)) := by
  ext ⟨⟨a', w⟩, y⟩ ⟨⟨a, y'⟩, w'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

theorem kron_one_reassoc {A' : Type} [Fintype A'] [DecidableEq A'] (ι : Matrix A A' ℂ) :
    (1 : Matrix Y Y ℂ) ⊗ₖ (ι ⊗ₖ (1 : Matrix Tw Tw ℂ)) =
      (((1 : Matrix Y Y ℂ) ⊗ₖ ι) ⊗ₖ (1 : Matrix Tw Tw ℂ)).submatrix (Equiv.prodAssoc Y A Tw).symm
        (Equiv.prodAssoc Y A' Tw).symm := by
  ext ⟨y, a, w⟩ ⟨y', a', w'⟩
  simp [Matrix.kroneckerMap_apply, mul_assoc]

/-- **`K_Z` read through coordinates of the frame** is `K` of the compressed `Z`. -/
theorem thetaPassOf_compress {A' : Type} [Fintype A'] [DecidableEq A'] (ι : Matrix A A' ℂ)
    (Z : Matrix (A × Y) (Y × A) ℂ) (S : Matrix (Tw × Y) (Y × Tw) ℂ) :
    ((ιᴴ ⊗ₖ (1 : Matrix Tw Tw ℂ)) ⊗ₖ (1 : Matrix Y Y ℂ)) * thetaPassOf Z S *
        ((1 : Matrix Y Y ℂ) ⊗ₖ (ι ⊗ₖ (1 : Matrix Tw Tw ℂ))) =
      thetaPassOf ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Z * ((1 : Matrix Y Y ℂ) ⊗ₖ ι)) S := by
  unfold thetaPassOf
  rw [← Matrix.mul_assoc, thetaPassOf_compress_left, Matrix.mul_assoc _ ((ιᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) ⊗ₖ _),
    ← submatrix_mul_right, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc, kron_one_reassoc,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

end Algebra

section Frame

variable (F : CodeFamily Bool) (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J]
  (e : J ≃ Fin (Fintype.card J)) {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The coordinates of the frame with the pairs `J` as those of the numbered pairs. -/
abbrev pairsNumbering : Fin O.k × (J → F.X false × F.X true) ≃ Fin O.k × (Fin (Fintype.card J) → F.X false × F.X true) :=
  (Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl _))

/-- **The passage of the frame with the pairs through a carrier, read on the old regular range, is `adjoinedPass`.** -/
theorem framePassage_adjoined_compress (P : F.Carrier Y) :
    ((1 : Matrix Y Y ℂ) ⊗ₖ (adjoinedIota F O J e)ᴴ) * F.framePassage P (adjoinedSort F O (Fintype.card J)) *
        (adjoinedIota F O J e ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (adjoinedPass F O P (Fintype.card J)).submatrix ((Equiv.refl Y).prodCongr (pairsNumbering F O J e))
        ((pairsNumbering F O J e).prodCongr (Equiv.refl Y)) := by
  rw [adjoinedPass, CodeFamily.framePassage_eq_fused (n := O.n + 2 * Fintype.card J), adjoinedIota_eq]
  unfold fusedAdjoinedIota
  set eq := (Equiv.refl (Fin O.k)).prodCongr (e.arrowCongr (Equiv.refl (F.X false × F.X true))) with heq
  set I₀ := adjoinedIotaOn F O (Fintype.card J) with hI₀
  set Sec := F.sectorMat (adjoinedSort F O (Fintype.card J)) with hSec
  have k1 : (1 : Matrix Y Y ℂ) ⊗ₖ (I₀.submatrix id eq)ᴴ =
      ((1 : Matrix Y Y ℂ) ⊗ₖ I₀ᴴ).submatrix ((Equiv.refl Y).prodCongr eq) id := by
    ext ⟨y, a⟩ ⟨y', t⟩
    rfl
  have k2 : I₀.submatrix id eq ⊗ₖ (1 : Matrix Y Y ℂ) =
      (I₀ ⊗ₖ (1 : Matrix Y Y ℂ)).submatrix id (eq.prodCongr (Equiv.refl Y)) := by
    ext ⟨t, y⟩ ⟨a, y'⟩
    rfl
  have k3 : (1 : Matrix Y Y ℂ) ⊗ₖ (I₀ᴴ * Secᴴ) = ((1 : Matrix Y Y ℂ) ⊗ₖ I₀ᴴ) * ((1 : Matrix Y Y ℂ) ⊗ₖ Secᴴ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  have k4 : (Sec * I₀) ⊗ₖ (1 : Matrix Y Y ℂ) = (Sec ⊗ₖ (1 : Matrix Y Y ℂ)) * (I₀ ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [k1, k2, conjTranspose_mul, k3, k4]
  simp only [Matrix.mul_assoc]
  ext i j
  rfl

end Frame

section Present

variable (F : CodeFamily Bool) {τ : Type} [Fintype τ] [DecidableEq τ] (G : FrobCodeFamily τ)
  (M : FrobMixedCrossing F.toFrob G) (C : (F.toFrob.sum G M).Coords) (O : OuterOpening F)
  {L : Type} {Yl : L → Type} [∀ a, Fintype (Yl a)] [∀ a, DecidableEq (Yl a)] (Pcar : ∀ a, F.Carrier (Yl a))
  {I : τ → Type} [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)] (emb : ∀ t, Matrix (I t) (G.code t).H ℂ)
  (lw : τ → Word L) (eI : ∀ t, I t ≃ (F.X false × F.X true) × Fine.wordTy Yl (lw t))
  {Y : Type} [Fintype Y] [DecidableEq Y] (V : F.Carrier Y)
  (XV : ∀ u : Word L, Matrix (Y × Fine.wordTy Yl u) (Fine.wordTy Yl u × Y) ℂ)

/-- **The passage of the frame with the pairs, then the cell word, is the regrouped passage of the presentation.** -/
theorem adjoinedPass_regroup :
    successiveCablePassage ((adjoinedPass F O V (Fintype.card (Σ t, C.X (Sum.inr t)))).submatrix
        ((Equiv.refl Y).prodCongr (pairsNumbering F O (Σ t, C.X (Sum.inr t)) C.newEnum))
        ((pairsNumbering F O (Σ t, C.X (Sum.inr t)) C.newEnum).prodCongr (Equiv.refl Y)))
      (XV (newCellWord F G M C lw)) =
    (successiveCablePassage (F.compPass V O.sort O.res.ι) (regroupPassV lw V XV (newSorts F G M C))).submatrix
      ((Equiv.refl _).prodCongr (presentRegroupEquiv F G M C O lw).symm)
      ((presentRegroupEquiv F G M C O lw).symm.prodCongr (Equiv.refl _)) := by
  rw [adjoinedPass_eq_successive]
  ext ⟨y, ⟨k, f⟩, w⟩ ⟨⟨⟨k', f'⟩, w'⟩, y'⟩
  have hg : ∀ g : (Σ t, C.X (Sum.inr t)) → F.X false × F.X true,
      ((newPlaces F G M C).arrowCongr (Equiv.refl (F.X false × F.X true))).symm g =
        fun i => (C.newEnum.arrowCongr (Equiv.refl (F.X false × F.X true)) g) (Fin.cast List.length_ofFn i) := by
    intro g
    funext i
    show g (newPlaces F G M C i) = g (C.newEnum.symm (Fin.cast List.length_ofFn i))
    rw [← equivFin_newPlaces F G M C i, Equiv.symm_apply_apply]
  simp only [successiveCablePassage, passageBlock, Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.refl_apply, id, presentRegroupEquiv, Equiv.symm_trans_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_symm, Equiv.refl_symm, regroupPassV, hg, slotPairsPass_cast, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, Equiv.symm_symm, Equiv.prodAssoc_apply]
  rw [Finset.sum_comm]

/-- **(4) The parts at the old places, summed, carried by the presentation** (paragraph *The projection rule with the
larger numbering* of Lemma 15.67): if the new codes pass `Y` as their pairs and then their cell words, naturally
for their isometries, and the parts `Θ` add up to `1` on the old regular range, then
`(Jᴴ ⊗ 1) K(Θ) (1 ⊗ J) = (p_W)ᴴ`. -/
theorem presented_thetaPass_compress {k' : ℕ} (R'' : C.FrameResolution k') (hemb : ∀ t, (emb t)ᴴ * emb t = 1)
    (W : (F.toFrob.sum G M).Carrier Y) (hW : ∀ s, W.pass (Sum.inl s) = V.pass s)
    (hT : ∀ t, MatrixPassNatural (W.pass (Sum.inr t)) (openedPassV I lw eI V XV t) (emb t))
    (H0 : ∀ a b, passageBlock (XV .empty) a b = 1)
    (H1 : ∀ u v, XV (.tensor u v) = successiveCablePassage (XV u) (XV v))
    (H2 : ∀ u n, ProbeHalfBraid (slotPairsPass (Fine.wordCar Pcar u) n)ᴴ (XV u) (slotPairsPass V n))
    (Θ : Matrix (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Y)
      (F.Tup (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))) × Y) ℂ)
    (hsum : ((adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * Θ *
      (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum ⊗ₖ (1 : Matrix Y Y ℂ)) = 1) :
    ((presentJ F G M C O Pcar emb lw eI R'')ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        adjoinedThetaPass Θ (F.framePassage V (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t)))))
          (XV (newCellWord F G M C lw))ᴴ *
        ((1 : Matrix Y Y ℂ) ⊗ₖ presentJ F G M C O Pcar emb lw eI R'') =
      (R''.carrierPass W)ᴴ := by
  refine presented_compress_adjoint F G M C O Pcar emb lw eI R'' hemb V W hW (openedPassV I lw eI V XV) hT _ ?_
  rw [presentedPass_opened F G M C O Pcar lw eI V XV H0 H1 H2, ← adjoinedPass_regroup]
  have hτ := framePassage_adjoinedRange O (Σ t, C.X (Sum.inr t)) C.newEnum V
  have hc := framePassage_adjoined_compress F O (Σ t, C.X (Sum.inr t)) C.newEnum V
  have hθ := sum_theta_passage_compress (adjoinedIota F O (Σ t, C.X (Sum.inr t)) C.newEnum)
    (F.framePassage V (adjoinedSort F O (Fintype.card (Σ t, C.X (Sum.inr t))))) Θ hsum hτ (adjoinedIota_iso F O _ _)
  unfold adjoinedThetaPass
  rw [thetaPassOf_compress, ← Matrix.mul_assoc, hθ, ← thetaPassOf_adjoint]
  congr 1
  rw [← hc, conjTranspose_mul, conjTranspose_mul, conjTranspose_kronecker, conjTranspose_kronecker,
    conjTranspose_one, conjTranspose_conjTranspose, Matrix.mul_assoc]

end Present

end FrameChainRange

end SymPlGH.Paper.Section15Steps
