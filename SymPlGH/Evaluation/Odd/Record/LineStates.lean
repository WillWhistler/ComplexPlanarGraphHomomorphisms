module

public import SymPlGH.Evaluation.Odd.Record.LineRealized
public import SymPlGH.Evaluation.Odd.Record.RealizedStates

@[expose] public section

attribute [local simp] Function.swap

/-!
# The values at the unit of the expressions on the twisted lines, and their joins (Sections 13 and 43)

Section 43 (a bimodule map u : L_g → F(T)` is determined by `r = u(η)`, since `u(k) =
kr`; maps on `L_g, L_h` are joined by their balanced tensor product on `L_{gh} , which sends the unit to the product
of the units), Section 13 (the passage of the reference through a word; the tensor rule of the opened maps).

* `letterVec`, `openedVec`: the value at the unit of a map from a line into an opened carrier, in the coordinates of
  the opening; `W_letterVec_join`: **the value of a join** is the product of the values through the multiplication map
  of the openings (`OpenedCarrierData.jMat`); `W_letterVec_joinHom`, `W_openedVec_joinHom`: the same followed by the
  opening of a natural map;
* `openedRegVal`, `regVal`, `recV`: the values at the unit in the regular coordinates of the record;
  `openedRegCoord_eq_leftMul`: **the regular coordinates of a map from a line are the left multiplication of the
  reference on its value at the unit**; so the record matrix of an expression is realized when its value at the unit
  is a realized state (`realized_recM_of_stateMem`), and conversely (`stateMem_of_realized_recM`);
* `exprBase_join`, `W_openedVec_exprBase_join`: the value of a joined expression, read on the base words, through the
  coherence of the words of letters (`baseAppend`, `appendMat`);
* `realized_wordPass`: the passage of the reference through the opened carrier of a record word is realized when the
  passage of the frame through its carrier is a member; `realized_recJt`: **the multiplication map of the record on two
  opened words is realized**; `realized_chainAppend`: the split of the coordinates of a joined record word is realized;
* `recV_join`, `stateMem_recV_join`: **the value at the unit of a joined expression is a realized state when those of
  the two expressions are**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

section JtReindex

variable {𝕜 : Type} [CommRing 𝕜] {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y Y' Y₂ Y₂' : Type} [Fintype Y]
  [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] [Fintype Y₂] [DecidableEq Y₂] [Fintype Y₂'] [DecidableEq Y₂']

/-- **The multiplication map read through renumberings of the two words.** -/
theorem jt_reindex_apply (A : RegAlgebra Λ 𝕜) (P : RefPassage Λ Y 𝕜) (e : Y₂ ≃ Y) (e' : Y₂' ≃ Y')
    (p : Λ × (Y₂ × Y₂')) (q : (Λ × Y₂) × (Λ × Y₂')) :
    jt A (P.reindex e) Y₂' p q =
      jt A P Y' (p.1, (e p.2.1, e' p.2.2)) ((q.1.1, e q.1.2), (q.2.1, e' q.2.2)) := by
  have h := passRightAct_reindex A P (P.reindex e) e rfl rfl (Pi.single q.2.1 1)
  change passRightAct A (P.reindex e) (Pi.single q.2.1 1) (p.1, p.2.1) q.1 * (if p.2.2 = q.2.2 then 1 else 0) =
    passRightAct A P (Pi.single q.2.1 1) (p.1, e p.2.1) (q.1.1, e q.1.2) * (if e' p.2.2 = e' q.2.2 then 1 else 0)
  rw [h]
  by_cases hpq : p.2.2 = q.2.2
  · simp only [hpq, ite_true, mul_one]
    rfl
  · simp only [hpq, e'.injective.eq_iff, ite_false, mul_zero]

end JtReindex

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- The left action of the corner on an opened carrier, in the coordinates of the opening. -/
abbrev openedLeftAct (D : OpenedCarrierData laws std hV hp) (x : cornerAlg hV) : Matrix (Fin r × D.Y) (Fin r × D.Y) ℂ :=
  D.letter.bim.left x

/-- **The value at the unit of a map from a line into an opened carrier**, in the coordinates of the opening. -/
abbrev letterVec (D : OpenedCarrierData laws std hV hp) {a : cornerAlg hV ≃⋆ₐ[ℂ] cornerAlg hV}
    (U : BimCat.lineObj (cornerRefFrobenius hV) a ⟶ D.letter) : Fin r × D.Y → ℂ :=
  BimCat.mat U *ᵥ BimCat.unitVec (cornerRefFrobenius hV)

/-- **The value at the unit of a join**, through the comparison of the openings: the multiplication map of the
openings on the product of the values (Section 43: the join sends the unit to the product of the units). -/
theorem W_letterVec_join (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) {a₁ a₂ : cornerAlg hV ≃⋆ₐ[ℂ] cornerAlg hV}
    (U₁ : BimCat.lineObj (cornerRefFrobenius hV) a₁ ⟶ D₁.letter)
    (U₂ : BimCat.lineObj (cornerRefFrobenius hV) a₂ ⟶ D₂.letter) :
    (tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ letterVec (tensor D₁ D₂ c₃ hc passMul pass)
        (BimCat.lineJoin U₁ U₂ ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom) =
      jMat D₁ D₂ *ᵥ fun p => (D₁.W *ᵥ letterVec D₁ U₁) p.1 * (D₂.W *ᵥ letterVec D₂ U₂) p.2 := by
  have hbal : ∀ a, tensorMapB D₁ D₂ c₃ hc passMul pass *
      (D₁.letter.bim.right (MulOpposite.op a) ⊗ₖ (1 : Matrix D₂.letter.bim.ι D₂.letter.bim.ι ℂ)) =
      tensorMapB D₁ D₂ c₃ hc passMul pass *
        ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ D₂.letter.bim.left a) := fun a => by
    rw [letter_right, letter_left, MulOpposite.unop_op]
    exact tensorMap_balanced D₁ D₂ (Supported.pre a).2
  have hP := D₁.letter.bim.mul_balancing_of_balanced D₂.letter.bim (cornerRefFrobenius hV).toSeparability _ hbal
  have hW : (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * tensorMap D₁ D₂ =
      jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W) := by
    rw [← jMat_W]
    change (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
        ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) * jMat D₁ D₂ * (D₁.W ⊗ₖ D₂.W)) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have hv : letterVec (tensor D₁ D₂ c₃ hc passMul pass)
      (BimCat.lineJoin U₁ U₂ ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom) =
      tensorMapB D₁ D₂ c₃ hc passMul pass *ᵥ fun p => letterVec D₁ U₁ p.1 * letterVec D₂ U₂ p.2 := by
    change BimCat.mat (BimCat.lineJoin U₁ U₂ ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom) *ᵥ
      BimCat.unitVec (cornerRefFrobenius hV) = _
    rw [BimCat.mat_comp, ← Matrix.mulVec_mulVec, BimCat.lineJoin_unit, mat_tensorIso_hom]
    change (tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E) *ᵥ
      ((BimCat.bc D₁.letter D₂.letter).Eᴴ *ᵥ fun p : D₁.letter.bim.ι × D₂.letter.bim.ι =>
        letterVec D₁ U₁ p.1 * letterVec D₂ U₂ p.2) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, (BimCat.bc _ _).range, hP]
  rw [hv]
  change (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *ᵥ (tensorMap D₁ D₂ *ᵥ
      fun p => letterVec D₁ U₁ p.1 * letterVec D₂ U₂ p.2) = _
  rw [Matrix.mulVec_mulVec, hW, ← Matrix.mulVec_mulVec, BimCat.kronecker_mulVec_prod]

/-- **The value after a map of opened carriers** is the value read through the bimodule matrix `W₂ f W₁ᴴ`. -/
theorem W_letterVec_comp (D D' : OpenedCarrierData laws std hV hp) {a : cornerAlg hV ≃⋆ₐ[ℂ] cornerAlg hV}
    (U : BimCat.lineObj (cornerRefFrobenius hV) a ⟶ D.letter) (f : D.letter ⟶ D'.letter) :
    D'.W *ᵥ letterVec D' (U ≫ f) = (D'.W * openedMat f * D.Wᴴ) *ᵥ (D.W *ᵥ letterVec D U) := by
  have e : D'.W * openedMat f * D.Wᴴ * D.W = D'.W * openedMat f := by
    rw [Matrix.mul_assoc _ D.Wᴴ, W_iso, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
  congr 1
  change BimCat.mat (U ≫ f) *ᵥ _ = BimCat.mat f *ᵥ (BimCat.mat U *ᵥ _)
  rw [BimCat.mat_comp, Matrix.mulVec_mulVec]

/-- The bimodule matrix of the opening of a natural map at a full corner is `1 ⊗ g`. -/
theorem W_openedHom_Wadj (h_vv : V * Vᴴ = 1) (D D' : OpenedCarrierData laws std hV hp) (g : Matrix D'.Y D.Y ℂ)
    (hg : PassNatural D D' g) : D'.W * openedMat (openedHom g hg) * D.Wᴴ = (1 : Matrix X X ℂ) ⊗ₖ g := by
  rw [W_adj, openedMat, mat_openedHom]
  change (V ⊗ₖ (1 : Matrix D'.Y D'.Y ℂ)) * ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ g) *
    (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, h_vv, Matrix.one_mul, Matrix.mul_one]

section JoinHom

variable (h_vv : V * Vᴴ = 1) (D' : OpenedCarrierData laws std hV hp)
  (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ) (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
  (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
    ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
  (pass : PassesCarrier m η c₃ (V * Vᴴ)) (g : Matrix D'.Y (tensor D₁ D₂ c₃ hc passMul pass).Y ℂ)
  (hg : PassNatural (tensor D₁ D₂ c₃ hc passMul pass) D' g) {a₁ a₂ : cornerAlg hV ≃⋆ₐ[ℂ] cornerAlg hV}
  (U₁ : BimCat.lineObj (cornerRefFrobenius hV) a₁ ⟶ D₁.letter)
  (U₂ : BimCat.lineObj (cornerRefFrobenius hV) a₂ ⟶ D₂.letter)

include h_vv in
/-- The value of a join followed by an opened natural map, read through `1 ⊗ g`. -/
theorem W_letterVec_joinHom_hom : D'.W *ᵥ letterVec D'
      ((BimCat.lineJoin U₁ U₂ ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom) ≫ openedHom g hg) =
    ((1 : Matrix X X ℂ) ⊗ₖ g) *ᵥ ((tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ letterVec (tensor D₁ D₂ c₃ hc passMul pass)
      (BimCat.lineJoin U₁ U₂ ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom)) :=
  (W_letterVec_comp _ _ _ _).trans (congrArg (· *ᵥ _) (W_openedHom_Wadj h_vv _ _ g hg))

/-- The value of a join read through `1 ⊗ g`, as the multiplication map of the openings on the product of the
values. -/
theorem W_letterVec_joinHom_join : ((1 : Matrix X X ℂ) ⊗ₖ g) *ᵥ ((tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ
      letterVec (tensor D₁ D₂ c₃ hc passMul pass) (BimCat.lineJoin U₁ U₂ ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom)) =
    ((1 : Matrix X X ℂ) ⊗ₖ g) *ᵥ (jMat D₁ D₂ *ᵥ
      fun p => (D₁.W *ᵥ letterVec D₁ U₁) p.1 * (D₂.W *ᵥ letterVec D₂ U₂) p.2) :=
  congrArg _ (W_letterVec_join D₁ D₂ c₃ hc passMul pass U₁ U₂)

include h_vv in
/-- **The value of a join followed by an opened natural map**, at a full corner: the multiplication map of the
openings on the product of the values, then `1 ⊗ g`. -/
theorem W_letterVec_joinHom : D'.W *ᵥ letterVec D'
      (BimCat.lineJoin U₁ U₂ ≫ (tensorIso D₁ D₂ c₃ hc passMul pass).hom ≫ openedHom g hg) =
    ((1 : Matrix X X ℂ) ⊗ₖ g) *ᵥ (jMat D₁ D₂ *ᵥ
      fun p => (D₁.W *ᵥ letterVec D₁ U₁) p.1 * (D₂.W *ᵥ letterVec D₂ U₂) p.2) :=
  (congrArg (fun t => D'.W *ᵥ letterVec D' t) (Category.assoc _ _ _)).symm.trans
    ((W_letterVec_joinHom_hom D₁ D₂ h_vv D' c₃ hc passMul pass g hg U₁ U₂).trans
      (W_letterVec_joinHom_join D₁ D₂ D' c₃ hc passMul pass g U₁ U₂))

end JoinHom

section Reindex

variable {Z₁ Z₂ : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂] [DecidableEq Z₂] (e₁ : Z₁ ≃ D₁.Y)
  (e₂ : Z₂ ≃ D₂.Y)

/-- The renumbered passage of an opened carrier is unitary. -/
theorem recPass_reindex_unitary {Z : Type} [Fintype Z] [DecidableEq Z] (D : OpenedCarrierData laws std hV hp)
    (e : Z ≃ D.Y) : ((D.recPass.reindex e).c)ᴴ * (D.recPass.reindex e).c = 1 :=
  (congrArg (· * (D.recPass.reindex e).c) (Matrix.conjTranspose_submatrix _ _ _)).trans (D.recPass.reindex e).cinv_c

/-- **The multiplication map of the openings, read through renumberings of the two carriers.** -/
theorem jMat_mulVec_apply_reindex (f : (X × D₁.Y) × (X × D₂.Y) → ℂ) (p : X) (z : Z₁ × Z₂) :
    (jMat D₁ D₂ *ᵥ f) (p, (e₁ z.1, e₂ z.2)) =
      ∑ q, Record.jt (refRegAlgebra laws) (D₁.recPass.reindex e₁) Z₂ (p, z) q *
        f ((q.1.1, e₁ q.1.2), (q.2.1, e₂ q.2.2)) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Fintype.sum_equiv (((Equiv.refl X).prodCongr e₁).prodCongr ((Equiv.refl X).prodCongr e₂)) _ _
    fun q => ?_).symm
  rw [Record.jt_reindex_apply (refRegAlgebra laws) D₁.recPass e₁ e₂]
  rfl

/-- **The product of two values through the multiplication map and a permutation of the carriers**, read through
renumberings: the multiplication map on the renumbered carriers. -/
theorem kron_perm_jMat_mulVec_apply {Zx T : Type} [Fintype T] [DecidableEq T] (ex : Zx ≃ T) (E : Zx ≃ Z₁ × Z₂)
    (G : Matrix T (D₁.Y × D₂.Y) ℂ) (hG : ∀ z q, G (ex z) q = if (e₁ (E z).1, e₂ (E z).2) = q then 1 else 0)
    (v₁ : X × D₁.Y → ℂ) (v₂ : X × D₂.Y → ℂ) (p : X) (z : Zx) :
    (((1 : Matrix X X ℂ) ⊗ₖ G) *ᵥ (jMat D₁ D₂ *ᵥ fun q => v₁ q.1 * v₂ q.2)) (p, ex z) =
      ∑ q, Record.jt (refRegAlgebra laws) (D₁.recPass.reindex e₁) Z₂ (p, E z) q *
        (v₁ (q.1.1, e₁ q.1.2) * v₂ (q.2.1, e₂ q.2.2)) := by
  have h : (((1 : Matrix X X ℂ) ⊗ₖ G) *ᵥ (jMat D₁ D₂ *ᵥ fun q => v₁ q.1 * v₂ q.2)) (p, ex z) =
      (jMat D₁ D₂ *ᵥ fun q => v₁ q.1 * v₂ q.2) (p, (e₁ (E z).1, e₂ (E z).2)) := by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (p, (e₁ (E z).1, e₂ (E z).2))]
    · simp [Matrix.kroneckerMap_apply, hG]
    · rintro ⟨p', q⟩ _ hb
      rw [Matrix.kroneckerMap_apply, hG, Matrix.one_apply]
      by_cases h1 : p = p'
      · by_cases h2 : (e₁ (E z).1, e₂ (E z).2) = q
        · exact absurd (by rw [← h1, ← h2]) hb
        · simp [h2]
      · simp [h1]
    · simp
  rw [h, jMat_mulVec_apply_reindex]

end Reindex

end SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The join of maps from lines is natural**: `J(u, u') (f ⊗ f') = J(u f, u' f')`. -/
theorem lineJoin_comp_tensorHom {a₁ a₂ : K ≃⋆ₐ[ℂ] K} {M₁ M₂ N₁ N₂ : BimCat F} (u₁ : lineObj F a₁ ⟶ M₁)
    (u₂ : lineObj F a₂ ⟶ M₂) (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) :
    lineJoin u₁ u₂ ≫ (f₁ ⊗ₘ f₂) = lineJoin (u₁ ≫ f₁) (u₂ ≫ f₂) := by
  rw [lineJoin_eq, lineJoin_eq, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]

/-- A join followed by a map of the products that is read through maps of the factors and a comparison. -/
theorem join_comp_read {a a₁ a₂ : K ≃⋆ₐ[ℂ] K} (h : a = a₂.trans a₁)
    {M₁ M₂ N₁ N₂ O₁ O₂ X Y Z Ot : BimCat F} (u₁ : lineObj F a₁ ⟶ M₁) (u₂ : lineObj F a₂ ⟶ M₂)
    (q₁ : M₁ ⟶ N₁) (q₂ : M₂ ⟶ N₂) (i₁ : N₁ ≅ O₁) (i₂ : N₂ ≅ O₂) (A : M₁ ⊗ M₂ ⟶ X) (Q : X ⟶ Y)
    (bA : N₁ ⊗ N₂ ⟶ Y) (i : Y ≅ Z) (Tt : O₁ ⊗ O₂ ≅ Ot) (hA : A ≫ Q = (q₁ ⊗ₘ q₂) ≫ bA) :
    ((eqToHom (congrArg (lineObj F) h) ≫ lineJoin u₁ u₂ ≫ A) ≫ Q) ≫ i.hom =
      eqToHom (congrArg (lineObj F) h) ≫ lineJoin ((u₁ ≫ q₁) ≫ i₁.hom) ((u₂ ≫ q₂) ≫ i₂.hom) ≫ Tt.hom ≫
        ((Tt.inv ≫ (i₁.inv ⊗ₘ i₂.inv)) ≫ bA ≫ i.hom) := by
  have e1 : lineJoin (u₁ ≫ q₁ ≫ i₁.hom) (u₂ ≫ q₂ ≫ i₂.hom) ≫ (i₁.inv ⊗ₘ i₂.inv) = lineJoin u₁ u₂ ≫ (q₁ ⊗ₘ q₂) := by
    rw [lineJoin_comp_tensorHom]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [lineJoin_comp_tensorHom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc (lineJoin _ _) (i₁.inv ⊗ₘ i₂.inv), e1, Category.assoc, ← Category.assoc (q₁ ⊗ₘ q₂), ← hA,
    Category.assoc]

/-- **The join of two maps into realized words, for the reading of words**: the join of the lines, then the
comparison of the joined word with the product of the words. -/
theorem joinWord_functor {L : Type} {read : L → BimCat F}
    {act : SymPlGH.Evaluation.Odd.Structure.ActualClass (ReadWords.dagger read (bimMonoidalDagger (F := F)))}
    {D : ChainData (ReadWords.dagger read (bimMonoidalDagger (F := F))) act}
    (Tl : SymPlGH.Decision.Spaces.Pair.TwistLines D (ReadWords.functor read)) {g g' : Tl.Gl} {a b : List Bool}
    (u : lineObj F (Tl.aut g) ⟶ (ReadWords.functor read).obj (D.wordObj a))
    (u' : lineObj F (Tl.aut g') ⟶ (ReadWords.functor read).obj (D.wordObj b)) :
    Tl.joinWord u u' = eqToHom (congrArg (lineObj F) (Tl.aut_mul g g')) ≫ lineJoin u u' ≫
      (D.appendInv a b).hom := by
  unfold SymPlGH.Decision.Spaces.Pair.TwistLines.joinWord
  exact congrArg (fun t => eqToHom (congrArg (lineObj F) (Tl.aut_mul g g')) ≫ lineJoin u u' ≫ t)
    (Category.id_comp ((ReadWords.functor read).map (D.appendIso a b).inv))

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}

section Opened

/-- **The value at the unit of a map from a line into the opened carrier of a word**, in the coordinates of the
opening. -/
abbrev openedVec (x : Word Lt) {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass x) :
    Fin r × (Fine.wordData R hV hp P pass x).Y → ℂ :=
  BimCat.mat U *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)

/-- The value at the unit is unchanged by an identification of equal lines. -/
theorem openedVec_eqToHom_comp {x : Word Lt} {a a' : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV} (h : a = a')
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a' ⟶ Fine.wordOpen R hV hp P pass x) :
    openedVec x (eqToHom (congrArg (BimCat.lineObj (Fine.cornerRefFrobenius hV)) h) ≫ U) = openedVec x U := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- The bimodule matrix of the opening of a natural map of word carriers at a full corner is `1 ⊗ g`. -/
theorem W_wordHom_Wadj (h_vv : V * Vᴴ = 1) {x y : Word Lt} {g : Matrix (Fine.wordTy Y y) (Fine.wordTy Y x) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P x) (Fine.wordCar P y) g) :
    (Fine.wordData R hV hp P pass y).W * Fine.OpenedCarrierData.openedMat (Fine.wordHom R hV hp P pass hg) *
      (Fine.wordData R hV hp P pass x).Wᴴ = (1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ g := by
  change (V ⊗ₖ (1 : Matrix (Fine.wordTy Y y) (Fine.wordTy Y y) ℂ)) *
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ g) * (V ⊗ₖ (1 : Matrix (Fine.wordTy Y x) (Fine.wordTy Y x) ℂ))ᴴ = _
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, h_vv, Matrix.one_mul, Matrix.mul_one]

/-- The value at the unit, read in the coordinates of the opening, is unchanged by an identification of equal lines. -/
theorem W_openedVec_eqToHom_comp {x : Word Lt} {a a' : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV} (h : a = a')
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a' ⟶ Fine.wordOpen R hV hp P pass x) :
    (Fine.wordData R hV hp P pass x).W *ᵥ
        openedVec x (eqToHom (congrArg (BimCat.lineObj (Fine.cornerRefFrobenius hV)) h) ≫ U) =
      (Fine.wordData R hV hp P pass x).W *ᵥ openedVec x U :=
  congrArg _ (openedVec_eqToHom_comp h U)

/-- **The value of a join of maps into word openings followed by the opening of a natural map**, at a full corner:
the multiplication map of the openings on the product of the values, then `1 ⊗ g`. -/
theorem W_openedVec_joinHom (h_vv : V * Vᴴ = 1) {u v w : Word Lt}
    {g : Matrix (Fine.wordTy Y w) (Fine.wordTy Y (.tensor u v)) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P (.tensor u v)) (Fine.wordCar P w) g)
    {a₁ a₂ : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (U₁ : BimCat.lineObj (Fine.cornerRefFrobenius hV) a₁ ⟶ Fine.wordOpen R hV hp P pass u)
    (U₂ : BimCat.lineObj (Fine.cornerRefFrobenius hV) a₂ ⟶ Fine.wordOpen R hV hp P pass v) :
    (Fine.wordData R hV hp P pass w).W *ᵥ openedVec w (BimCat.lineJoin U₁ U₂ ≫
        (Fine.wordTensorIso R hV hp P pass u v).hom ≫ Fine.wordHom R hV hp P pass hg) =
      ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ g) *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) *ᵥ
          fun p => ((Fine.wordData R hV hp P pass u).W *ᵥ openedVec u U₁) p.1 *
            ((Fine.wordData R hV hp P pass v).W *ᵥ openedVec v U₂) p.2) :=
  Fine.OpenedCarrierData.W_letterVec_joinHom (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) h_vv
    (Fine.wordData R hV hp P pass w) (F.compPass ((Fine.wordCar P u).tensor (Fine.wordCar P v)) sort R.ι)
    (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor u v)) g
    (Fine.passNatural_of_hom R hV hp hg (pass (.tensor u v)) (pass w)) U₁ U₂

end Opened

variable {B : Fine.FrameBank (sort := sort) (Y := Y) P} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {S : SlotPlacementData D F (Rp := Rp)} (m : PlacementMatch S B)

section Splits

/-- The identification of the coordinates of two equal words beginning with the same letter keeps the first letter. -/
theorem cast_wordIdx_cons {a : Fin D.letters} {x x' : List (Fin D.letters)} (h : x = x') (h' : a :: x = a :: x')
    (i : Fin (D.letterDim a)) (y : WordIdx D.letterDim x) :
    (cast (congrArg (WordIdx D.letterDim) h') ((i, y) : WordIdx D.letterDim (a :: x)) :
        WordIdx D.letterDim (a :: x')) =
      ((i, cast (congrArg (WordIdx D.letterDim) h) y) : WordIdx D.letterDim (a :: x')) := by
  subst h
  rfl

/-- **A split of a word equal to a concatenation is realized** when it is the split of the concatenation, and the
palette is closed under adjoints. -/
theorem realized_split_of_eq (adj : Rp.AdjointClosed) {u v x : List (Fin D.letters)} (h : x = u ++ v)
    (E : WordIdx D.letterDim x ≃ WordIdx D.letterDim u × WordIdx D.letterDim v)
    (hE : ∀ y, E y = appendEquiv D.letterDim u v (cast (congrArg (WordIdx D.letterDim) h) y)) :
    S.Realized sort R (.prod (.word u) (.word v)) (.word x)
      ((1 : Matrix (WordIdx D.letterDim u × WordIdx D.letterDim v) (WordIdx D.letterDim u × WordIdx D.letterDim v)
        ℂ).submatrix E id) := by
  subst h
  have hE' : E = appendEquiv D.letterDim u v := Equiv.ext hE
  subst hE'
  exact S.realized_append_symm sort R adj u v

/-- A compression read through a renumbering of the carrier is the compression of the renumbered passage. -/
theorem compress_submatrix {T Z Tp : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype Tp]
    [DecidableEq Tp] {k : ℕ} (ι : Matrix Tp (Fin k) ℂ) (C : Matrix (T × Tp) (Tp × T) ℂ) (e : Z ≃ T) :
    (((1 : Matrix T T ℂ) ⊗ₖ ιᴴ) * C * (ι ⊗ₖ (1 : Matrix T T ℂ))).submatrix (Prod.map e id) (Prod.map id e) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ) * C.submatrix (Prod.map e id) (Prod.map id e) *
        (ι ⊗ₖ (1 : Matrix Z Z ℂ)) := by
  ext ⟨z, a⟩ ⟨b, z'⟩
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A passage commuting with a projection beside the carrier still does after a renumbering of the carrier. -/
theorem submatrix_comm {T Z Tp : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Fintype Tp]
    [DecidableEq Tp] (C : Matrix (T × Tp) (Tp × T) ℂ) (Q : Matrix Tp Tp ℂ) (e : Z ≃ T)
    (h : C * (Q ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ Q) * C) :
    C.submatrix (Prod.map e id) (Prod.map id e) * (Q ⊗ₖ (1 : Matrix Z Z ℂ)) =
      ((1 : Matrix Z Z ℂ) ⊗ₖ Q) * C.submatrix (Prod.map e id) (Prod.map id e) := by
  ext ⟨z, a⟩ ⟨b, z'⟩
  have hz := congrFun (congrFun h (e z, a)) (b, e z')
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
  simp only [Matrix.submatrix_apply, Prod.map_apply, id, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact hz

end Splits

section Passage

variable (passMem : ∀ u : List (Fin D.letters), S.ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref)
  ((F.framePassage (Fine.wordCar P (m.word u)) sort).submatrix (Prod.map (lettersEquiv m.letter m.coord u) id)
    (Prod.map id (lettersEquiv m.letter m.coord u))))

include passMem in
/-- **The passage of the reference through the opened carrier of a record word is realized** (Lemma 13.19): the
compression of the passage of the frame through the carrier of its word of letters. -/
theorem realized_wordPass (u : List (Fin D.letters)) :
    S.Realized sort R (.prod .ref (.word u)) (.prod (.word u) .ref)
      ((Fine.wordData R hV hp P pass (m.word u)).recPass.reindex (lettersEquiv m.letter m.coord u)).c := by
  have reg := submatrix_comm (F.framePassage (Fine.wordCar P (m.word u)) sort) (R.ι * R.ιᴴ)
    (lettersEquiv m.letter m.coord u) (R.comm (Fine.wordCar P (m.word u)))
  exact (SlotPlacementData.realized_framePassage _ (passMem u) reg).congr sort S R
    (compress_submatrix R.ι (F.framePassage (Fine.wordCar P (m.word u)) sort) (lettersEquiv m.letter m.coord u)).symm

end Passage

section Values

/-- **The value at the unit of a map from a line into the opened carrier of a word of the record**, in the regular
coordinates of the record. -/
def openedRegVal (w : List (Fin D.letters)) {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass (m.word w)) :
    Matrix (D.Reg × WordIdx D.letterDim w) (WordIdx D.letterDim []) ℂ :=
  Matrix.of fun p _ => ((Fine.wordData R hV hp P pass (m.word w)).W *ᵥ openedVec (m.word w) U)
    (p.1, lettersEquiv m.letter m.coord w p.2)

/-- The left action of a point of the corner on an opened carrier, in the coordinates `W`: the left multiplication of
the reference. -/
theorem W_mul_left_cornerPoint (x : Word Lt) (j : Fin D.rdim) :
    (Fine.wordData R hV hp P pass x).W * Fine.OpenedCarrierData.openedLeftAct (Fine.wordData R hV hp P pass x)
      (Fine.cornerPoint R hV (Chains.basisCol j)) =
      frobeniusLeftAction (F.compMulOf sort R.ι) (Chains.basisCol j) ⊗ₖ
        (1 : Matrix (Fine.wordData R hV hp P pass x).Y (Fine.wordData R hV hp P pass x).Y ℂ) *
        (Fine.wordData R hV hp P pass x).W := by
  rw [← Fine.OpenedCarrierData.W_left (Fine.wordData R hV hp P pass x)
    (frobeniusLeftAction_intertwines _ (Chains.basisCol j) R.specialDaggerFrobenius.assoc)]
  congr 1
  rw [Fine.OpenedCarrierData.openedLeftAct, Fine.OpenedCarrierData.letter_left, ← Fine.cornerHom_apply hV,
    Supported.pre_spec]
  rfl

/-- **The regular coordinates of a map from a line are the left multiplication of the reference on its value at the
unit** (Section 43: `u(k) = k u(η)`). -/
theorem openedRegCoord_eq_leftMul (w : List (Fin D.letters)) {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (U : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Fine.wordOpen R hV hp P pass (m.word w)) :
    openedRegCoord m w U = SlotPlacementData.leftMulState sort R (openedRegVal m w U) := by
  ext ⟨i, y⟩ ⟨j, u⟩
  have hcol : ((Fine.wordData R hV hp P pass (m.word w)).W * openedCoord (m.word w) U)
      (i, lettersEquiv m.letter m.coord w y) j =
      ((frobeniusLeftAction (F.compMulOf sort R.ι) (Chains.basisCol j) ⊗ₖ
        (1 : Matrix (Fine.wordData R hV hp P pass (m.word w)).Y (Fine.wordData R hV hp P pass (m.word w)).Y ℂ)) *ᵥ
        ((Fine.wordData R hV hp P pass (m.word w)).W *ᵥ openedVec (m.word w) U))
          (i, lettersEquiv m.letter m.coord w y) := by
    rw [Matrix.mulVec_mulVec, ← W_mul_left_cornerPoint, ← Matrix.mulVec_mulVec, Matrix.mul_apply]
    rfl
  change ((Fine.wordData R hV hp P pass (m.word w)).W * openedCoord (m.word w) U)
      (i, lettersEquiv m.letter m.coord w y) j = _
  rw [hcol, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [SlotPlacementData.leftMulState, openedRegVal, Matrix.of_apply, Matrix.kroneckerMap_apply,
    frobeniusLeftAction_apply, Chains.basisCol, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, F.compMul_eq_compMulOf sort R.ι]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (Finset.sum_eq_single (lettersEquiv m.letter m.coord w y) (fun y' _ hy' => ?_)
    (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · simp [Matrix.one_apply]
    intro h
    exact absurd h.symm hy'
  · simp

end Values

/-- **The value at the unit of a map from a line into the reading of a word of the record**: that of the map read in
the opened carrier of the word. -/
abbrev regVal (w : List (Fin D.letters)) {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    (u : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Words.real (Fine.letterRead R hV hp P pass) (m.word w)) :
    Matrix (D.Reg × WordIdx D.letterDim w) (WordIdx D.letterDim []) ℂ :=
  openedRegVal m w (u ≫ (Fine.wordIso R hV hp P pass (m.word w)).hom)

section Chain

variable {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (Tl : Pair.TwistLines (Dc.ext rl h₀) (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)))
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))
  {mm : ℕ} {ll : Fin mm → Tl.Gl} {lw : Fin mm → List Bool}
  {lst : ∀ i, BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut (ll i)) ⟶
    (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj (lw i))}

/-- **The value at the unit of an expression** in the regular coordinates of the record: that of the expression read
on the base word of its word. -/
def recV {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter e.wd)) (WordIdx D.letterDim []) ℂ :=
  regVal m (recWord recLetter e.wd) (exprBase m Tl recLetter hletter e)

/-- **The record matrix of an expression is the left multiplication of the reference on its value at the unit.** -/
theorem recM_eq_leftMul {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    recM m Tl recLetter hletter e = SlotPlacementData.leftMulState sort R (recV m Tl recLetter hletter e) :=
  openedRegCoord_eq_leftMul m _ _

variable (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))

include mul cross in
/-- **The record matrix of an expression is realized when its value at the unit is a realized state.** -/
theorem realized_recM_of_stateMem {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g)
    (h : S.StateMem sort R (.prod .ref (.word (recWord recLetter e.wd))) (recV m Tl recLetter hletter e)) :
    S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter e.wd)))
      (recM m Tl recLetter hletter e) := by
  rw [recM_eq_leftMul]
  exact SlotPlacementData.realized_leftMulState mul cross h

include unitC in
/-- **The value at the unit of an expression is a realized state when its record matrix is realized**: the record
matrix applied to the unit of the reference. -/
theorem stateMem_of_realized_recM {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g)
    (h : S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter e.wd)))
      (recM m Tl recLetter hletter e)) :
    S.StateMem sort R (.prod .ref (.word (recWord recLetter e.wd))) (recV m Tl recLetter hletter e) := by
  have hs := SlotPlacementData.StateMem.of_realized h (SlotPlacementData.stateMem_unit unitC)
  rwa [recM_eq_leftMul, SlotPlacementData.leftMulState_mul_unitState] at hs


section Join

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A product of maps followed by an identification of the products is the product of the maps followed by the
identifications. -/
theorem tensorHom_comp_eqToHom {A₁ A₂ B₁ B₂ C₁ C₂ : C} (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (h₁ : B₁ = C₁) (h₂ : B₂ = C₂)
    (h : B₁ ⊗ B₂ = C₁ ⊗ C₂) : (f₁ ⊗ₘ f₂) ≫ eqToHom h = (f₁ ≫ eqToHom h₁) ⊗ₘ (f₂ ≫ eqToHom h₂) := by
  subst h₁ h₂
  simp

/-- The left unitor commutes with a map beside an identity of the unit. -/
theorem leftUnitor_comp_of_eq_id {X X' : C} (Q : X ⟶ X') (Q₀ : 𝟙_ C ⟶ 𝟙_ C) (h₀ : Q₀ = 𝟙 _) :
    (λ_ X).hom ≫ Q = (Q₀ ⊗ₘ Q) ≫ (λ_ X').hom := by
  rw [h₀, MonoidalCategory.id_tensorHom, MonoidalCategory.leftUnitor_naturality]

/-- The step of the comparison of a word `b T T'` with the product of `b T` and `T'`. -/
theorem assoc_whisker_step {L X₁ X₂ X₁₂ L' X₁' X₂' X₁₂' : C} (Ql : L ⟶ L') (Q₁ : X₁ ⟶ X₁') (Q₂ : X₂ ⟶ X₂')
    (f : X₁ ⊗ X₂ ⟶ X₁₂) (Q₁₂ : X₁₂ ⟶ X₁₂') (g : X₁' ⊗ X₂' ⟶ X₁₂') (ih : f ≫ Q₁₂ = (Q₁ ⊗ₘ Q₂) ≫ g) :
    ((α_ L X₁ X₂).hom ≫ (L ◁ f)) ≫ (Ql ⊗ₘ Q₁₂) = ((Ql ⊗ₘ Q₁) ⊗ₘ Q₂) ≫ ((α_ L' X₁' X₂').hom ≫ (L' ◁ g)) := by
  rw [Category.assoc, MonoidalCategory.whiskerLeft_comp_tensorHom, ih, MonoidalCategory.associator_naturality_assoc,
    ← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]

end Monoidal

variable (rl h₀) in
/-- The base word of a letter of the chain on the larger letters is its letter of the record. -/
theorem baseWord_extLetter
    (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))
    (b : Bool) :
    ReadWords.baseWord (Sum.elim (fun a => (rl a).base) ReadWords.ProjLetter.base) ((Dc.ext rl h₀).letter b) =
      .letter (m.letter (recLetter b)) := by
  have e : (Dc.ext rl h₀).letter b = ReadWords.inlWord (Dc.letter b) := by cases b <;> rfl
  rw [e, ReadWords.baseWord_inl, hletter b]

/-- A letter of the chain read on its letter of the record. -/
def Qletter (b : Bool) :
    Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (.letter (m.letter (recLetter b))) :=
  ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b) ≫
    eqToHom (congrArg (Words.real (Fine.letterRead R hV hp P pass)) (baseWord_extLetter m rl h₀ recLetter hletter b))

/-- **A word of the chain read on the word of letters of its record word**: the isometry into the base word. -/
def Qw (w : List Bool) :
    Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).wordObj w) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (m.word (recWord recLetter w)) :=
  ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).wordObj w) ≫
    eqToHom (congrArg (Words.real (Fine.letterRead R hV hp P pass)) (baseWord_ext m rl h₀ recLetter hletter w))

/-- The base value of a line expression is its value followed by the comparison of its word. -/
theorem exprBase_eq {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    exprBase m Tl recLetter hletter e = e.ev ≫ Qw m recLetter hletter e.wd := rfl

/-- The comparison of the empty word is the identity. -/
theorem Qw_nil : Qw m recLetter hletter (rl := rl) (h₀ := h₀) [] = 𝟙 _ :=
  Category.comp_id _

/-- The comparison of `b :: w` is the tensor product of the comparison of the letter and that of `w`. -/
theorem Qw_cons (b : Bool) (w : List Bool) :
    Qw m recLetter hletter (rl := rl) (h₀ := h₀) (b :: w) =
      Qletter m recLetter hletter b ⊗ₘ Qw m recLetter hletter w :=
  tensorHom_comp_eqToHom _ _ _ _ _

/-- **The coherence of the words of letters of two record words with that of their join**: the reassociation of the
letters. -/
def baseAppend : ∀ w₁ w₂ : List Bool,
    Words.real (Fine.letterRead R hV hp P pass)
        (.tensor (m.word (recWord recLetter w₁)) (m.word (recWord recLetter w₂))) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (m.word (recWord recLetter (w₁ ++ w₂)))
  | [], _ => (λ_ _).hom
  | _ :: w₁, w₂ => (α_ _ _ _).hom ≫ (_ ◁ baseAppend w₁ w₂)

/-- **The append comparison of the chain, read on the words of letters, is the reassociation of the letters.** -/
theorem appendInv_Qw : ∀ w₁ w₂ : List Bool,
    ((Dc.ext rl h₀).appendInv w₁ w₂).hom ≫ Qw m recLetter hletter (w₁ ++ w₂) =
      (Qw m recLetter hletter w₁ ⊗ₘ Qw m recLetter hletter w₂) ≫ baseAppend m recLetter w₁ w₂
  | [], w₂ => leftUnitor_comp_of_eq_id _ _ (Qw_nil m recLetter hletter)
  | b :: w₁, w₂ => by
    have e₁ : Qw m recLetter hletter (h₀ := h₀) ((b :: w₁) ++ w₂) =
        Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ Qw m recLetter hletter (h₀ := h₀) (w₁ ++ w₂) :=
      Qw_cons m recLetter hletter b (w₁ ++ w₂)
    have e₂ : Qw m recLetter hletter (h₀ := h₀) (b :: w₁) =
        Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ Qw m recLetter hletter (h₀ := h₀) w₁ :=
      Qw_cons m recLetter hletter b w₁
    rw [e₁, e₂]
    exact assoc_whisker_step _ _ _ _ _ _ (appendInv_Qw w₁ w₂)

/-- **The matrix of the reassociation of the letters** of two record words with those of their join. -/
def appendMat : ∀ w₁ w₂ : List Bool,
    Matrix (Fine.wordTy Y (m.word (recWord recLetter (w₁ ++ w₂))))
      (Fine.wordTy Y (m.word (recWord recLetter w₁)) × Fine.wordTy Y (m.word (recWord recLetter w₂))) ℂ
  | [], _ => CodeFamily.Carrier.leftUnitorMat _
  | b :: w₁, w₂ => ((1 : Matrix (Y (m.letter (recLetter b))) (Y (m.letter (recLetter b))) ℂ) ⊗ₖ appendMat w₁ w₂) *
      (CodeFamily.Carrier.assocMat (Y (m.letter (recLetter b))) (Fine.wordTy Y (m.word (recWord recLetter w₁)))
        (Fine.wordTy Y (m.word (recWord recLetter w₂))))ᴴ

/-- The reassociation of the letters is a natural map of the word carriers. -/
theorem appendMat_hom : ∀ w₁ w₂ : List Bool,
    CodeFamily.Carrier.Hom (Fine.wordCar P (.tensor (m.word (recWord recLetter w₁)) (m.word (recWord recLetter w₂))))
      (Fine.wordCar P (m.word (recWord recLetter (w₁ ++ w₂)))) (appendMat m recLetter w₁ w₂)
  | [], _ => CodeFamily.Carrier.hom_unitor _
  | b :: w₁, w₂ => (CodeFamily.Carrier.Hom.assoc _ _ _).adjoint.comp
      ((CodeFamily.Carrier.Hom.id (P (m.letter (recLetter b)))).kron (appendMat_hom w₁ w₂))

/-- **The transport of the coherence of the words of letters is the opening of the reassociation of the letters.** -/
theorem wordTransport_baseAppend : ∀ w₁ w₂ : List Bool,
    Fine.wordTransport R hV hp P pass (u := .tensor (m.word (recWord recLetter w₁)) (m.word (recWord recLetter w₂)))
        (v := m.word (recWord recLetter (w₁ ++ w₂))) (baseAppend m recLetter w₁ w₂) =
      Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter w₁ w₂)
  | [], _ => Fine.wordTransport_leftUnitor (Fine.word_coherence R hV hp P pass) _
  | b :: w₁, w₂ => by
    have hid : Fine.wordTransport R hV hp P pass (u := .letter (m.letter (recLetter b)))
        (v := .letter (m.letter (recLetter b))) (𝟙 _) =
        Fine.wordHom R hV hp P pass (CodeFamily.Carrier.Hom.id (Fine.wordCar P (.letter (m.letter (recLetter b))))) :=
      (Fine.wordTransport_id _).trans (Fine.wordHom_id' _).symm
    have ht := Fine.wordTransport_tensor_hom _ _ (CodeFamily.Carrier.Hom.id _)
      (appendMat_hom (P := P) m recLetter w₁ w₂) hid (wordTransport_baseAppend w₁ w₂)
    have hc := Fine.wordTransport_comp (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass)
      (u := .tensor (.tensor (.letter (m.letter (recLetter b))) (m.word (recWord recLetter w₁)))
        (m.word (recWord recLetter w₂)))
      (v := .tensor (.letter (m.letter (recLetter b)))
        (.tensor (m.word (recWord recLetter w₁)) (m.word (recWord recLetter w₂))))
      (w := .tensor (.letter (m.letter (recLetter b))) (m.word (recWord recLetter (w₁ ++ w₂))))
      (α_ _ _ _).hom (_ ◁ baseAppend m recLetter w₁ w₂)
    rw [← MonoidalCategory.id_tensorHom, ht, Fine.wordTransport_associator (Fine.word_coherence R hV hp P pass)] at hc
    exact hc.trans (Fine.wordHom_comp' _ _)

/-- **An expression joined from two read on the base word**: the join of the two readings, the comparison of the
openings and the coherence of the words of letters. -/
theorem exprBase_join {g g' : Tl.Gl} (e₁ : Pair.LineExpr (Tl.lineData mm ll lw lst) g)
    (e₂ : Pair.LineExpr (Tl.lineData mm ll lw lst) g') :
    exprBase m Tl recLetter hletter (.join e₁ e₂) ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (e₁.wd ++ e₂.wd)))).hom =
      eqToHom (congrArg (BimCat.lineObj (Fine.cornerRefFrobenius hV)) (Tl.aut_mul g g')) ≫
        BimCat.lineJoin ((e₁.ev ≫ Qw m recLetter hletter e₁.wd) ≫
            (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₁.wd))).hom)
          ((e₂.ev ≫ Qw m recLetter hletter e₂.wd) ≫
            (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₂.wd))).hom) ≫
        (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter e₁.wd)) (m.word (recWord recLetter e₂.wd))).hom ≫
        (((Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter e₁.wd))
            (m.word (recWord recLetter e₂.wd))).inv ≫
          ((Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₁.wd))).inv ⊗ₘ
            (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₂.wd))).inv)) ≫
          baseAppend m recLetter e₁.wd e₂.wd ≫
            (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (e₁.wd ++ e₂.wd)))).hom) := by
  have hev : (Pair.LineExpr.join e₁ e₂).ev = Tl.joinWord e₁.ev e₂.ev := rfl
  have hexpr : exprBase m Tl recLetter hletter (.join e₁ e₂) =
      (eqToHom (congrArg (BimCat.lineObj (Fine.cornerRefFrobenius hV)) (Tl.aut_mul g g')) ≫
        BimCat.lineJoin e₁.ev e₂.ev ≫ ((Dc.ext rl h₀).appendInv e₁.wd e₂.wd).hom) ≫
        Qw m recLetter hletter (Pair.LineExpr.join e₁ e₂).wd :=
    (exprBase_eq m Tl recLetter hletter _).trans
      (congrArg (· ≫ Qw m recLetter hletter (Pair.LineExpr.join e₁ e₂).wd)
        (hev.trans (BimCat.joinWord_functor Tl e₁.ev e₂.ev)))
  refine (congrArg (· ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (e₁.wd ++ e₂.wd)))).hom)
    hexpr).trans ?_
  exact BimCat.join_comp_read (Tl.aut_mul g g') e₁.ev e₂.ev _ _ _ _ _ _ _ _ _
    (appendInv_Qw m recLetter hletter e₁.wd e₂.wd)

/-- **The value at the unit of a joined expression**, in the coordinates of the openings: the multiplication map of the
openings on the product of the values, then the reassociation of the letters. -/
theorem W_openedVec_exprBase_join (h_vv : V * Vᴴ = 1) {g g' : Tl.Gl} (e₁ : Pair.LineExpr (Tl.lineData mm ll lw lst) g)
    (e₂ : Pair.LineExpr (Tl.lineData mm ll lw lst) g') :
    (Fine.wordData R hV hp P pass (m.word (recWord recLetter (e₁.wd ++ e₂.wd)))).W *ᵥ
        openedVec (m.word (recWord recLetter (e₁.wd ++ e₂.wd))) (exprBase m Tl recLetter hletter (.join e₁ e₂) ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (e₁.wd ++ e₂.wd)))).hom) =
      ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ appendMat m recLetter e₁.wd e₂.wd) *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass (m.word (recWord recLetter e₁.wd)))
          (Fine.wordData R hV hp P pass (m.word (recWord recLetter e₂.wd))) *ᵥ
          fun p => ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e₁.wd))).W *ᵥ
              openedVec (m.word (recWord recLetter e₁.wd)) (exprBase m Tl recLetter hletter e₁ ≫
                (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₁.wd))).hom)) p.1 *
            ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e₂.wd))).W *ᵥ
              openedVec (m.word (recWord recLetter e₂.wd)) (exprBase m Tl recLetter hletter e₂ ≫
                (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₂.wd))).hom)) p.2) := by
  have hF : ((Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter e₁.wd))
        (m.word (recWord recLetter e₂.wd))).inv ≫
      ((Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₁.wd))).inv ⊗ₘ
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₂.wd))).inv)) ≫
        baseAppend m recLetter e₁.wd e₂.wd ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (e₁.wd ++ e₂.wd)))).hom =
      Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter e₁.wd e₂.wd) :=
    wordTransport_baseAppend m recLetter e₁.wd e₂.wd
  have hmor := (exprBase_join m Tl recLetter hletter e₁ e₂).trans
    (congrArg (fun t => eqToHom (congrArg (BimCat.lineObj (Fine.cornerRefFrobenius hV)) (Tl.aut_mul g g')) ≫
      BimCat.lineJoin ((e₁.ev ≫ Qw m recLetter hletter e₁.wd) ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₁.wd))).hom)
        ((e₂.ev ≫ Qw m recLetter hletter e₂.wd) ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₂.wd))).hom) ≫
      (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter e₁.wd)) (m.word (recWord recLetter e₂.wd))).hom ≫
        t) hF)
  exact (congrArg (fun X => (Fine.wordData R hV hp P pass (m.word (recWord recLetter (e₁.wd ++ e₂.wd)))).W *ᵥ
      openedVec (m.word (recWord recLetter (e₁.wd ++ e₂.wd))) X) hmor).trans
    ((W_openedVec_eqToHom_comp (Tl.aut_mul g g') _).trans
      (W_openedVec_joinHom h_vv (appendMat_hom (P := P) m recLetter e₁.wd e₂.wd)
        ((e₁.ev ≫ Qw m recLetter hletter e₁.wd) ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₁.wd))).hom)
        ((e₂.ev ≫ Qw m recLetter hletter e₂.wd) ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e₂.wd))).hom)))

section JoinRecord

/-- The record word of a joined chain word is the concatenation of the record words. -/
theorem recWord_append (w₁ w₂ : List Bool) :
    recWord recLetter (w₁ ++ w₂) = recWord recLetter w₁ ++ recWord recLetter w₂ := by
  simp only [recWord, List.map_append]

/-- **The split of the coordinates of a joined record word** into those of the record words of the two chain words. -/
def chainAppendEquiv : ∀ w₁ w₂ : List Bool,
    WordIdx D.letterDim (recWord recLetter (w₁ ++ w₂)) ≃
      WordIdx D.letterDim (recWord recLetter w₁) × WordIdx D.letterDim (recWord recLetter w₂)
  | [], _ => (Equiv.punitProd _).symm
  | b :: w₁, w₂ => ((Equiv.refl (Fin (D.letterDim (recLetter b)))).prodCongr (chainAppendEquiv w₁ w₂)).trans
      (Equiv.prodAssoc _ _ _).symm

/-- The split of the coordinates of a joined record word is the split of the concatenation of the record words. -/
theorem chainAppendEquiv_apply : ∀ (w₁ w₂ : List Bool) (y : WordIdx D.letterDim (recWord recLetter (w₁ ++ w₂))),
    chainAppendEquiv recLetter w₁ w₂ y = appendEquiv D.letterDim (recWord recLetter w₁) (recWord recLetter w₂)
      (cast (congrArg (WordIdx D.letterDim) (recWord_append recLetter w₁ w₂)) y)
  | [], _, _ => rfl
  | b :: w₁, w₂, (i, y) =>
    (congrArg (fun t : WordIdx D.letterDim (recWord recLetter w₁) × WordIdx D.letterDim (recWord recLetter w₂) =>
      (((i, t.1), t.2) :
        WordIdx D.letterDim (recWord recLetter (b :: w₁)) × WordIdx D.letterDim (recWord recLetter w₂)))
      (chainAppendEquiv_apply w₁ w₂ y)).trans
      (congrArg (appendEquiv D.letterDim (recWord recLetter (b :: w₁)) (recWord recLetter w₂))
        (cast_wordIdx_cons (a := recLetter b) (recWord_append recLetter w₁ w₂)
          (recWord_append recLetter (b :: w₁) w₂) i y)).symm

/-- **The split of the type of the word of letters of a joined record word** into those of the two record words. -/
def tyAppend : ∀ w₁ w₂ : List Bool,
    Fine.wordTy Y (m.word (recWord recLetter (w₁ ++ w₂))) ≃
      Fine.wordTy Y (m.word (recWord recLetter w₁)) × Fine.wordTy Y (m.word (recWord recLetter w₂))
  | [], _ => (Equiv.punitProd _).symm
  | b :: w₁, w₂ => ((Equiv.refl (Y (m.letter (recLetter b)))).prodCongr (tyAppend w₁ w₂)).trans
      (Equiv.prodAssoc _ _ _).symm

/-- **The reassociation of the letters is the permutation matrix of the split of the types.** -/
theorem appendMat_apply : ∀ (w₁ w₂ : List Bool) (y : Fine.wordTy Y (m.word (recWord recLetter (w₁ ++ w₂))))
    (q : Fine.wordTy Y (m.word (recWord recLetter w₁)) × Fine.wordTy Y (m.word (recWord recLetter w₂))),
    appendMat m recLetter w₁ w₂ y q = if tyAppend m recLetter w₁ w₂ y = q then 1 else 0
  | [], _, y, (⟨⟩, q) => by
    change (if q = y then (1 : ℂ) else 0) = if ((PUnit.unit, y) : PUnit × _) = (PUnit.unit, q) then 1 else 0
    by_cases h : q = y
    · subst h
      simp
    · simp [h, Ne.symm h]
  | b :: w₁, w₂, (i, y), ((i', t₁), t₂) => by
    have e1 : appendMat m recLetter (b :: w₁) w₂ (i, y) ((i', t₁), t₂) =
        ∑ w', appendMat m recLetter w₁ w₂ y w' * (CodeFamily.Carrier.assocMat (Y (m.letter (recLetter b)))
          (Fine.wordTy Y (m.word (recWord recLetter w₁))) (Fine.wordTy Y (m.word (recWord recLetter w₂))))ᴴ
            (i, w') ((i', t₁), t₂) :=
      CodeFamily.Carrier.one_kron_mul_apply' _ _ _ _ _
    have e2 : tyAppend m recLetter (b :: w₁) w₂ (i, y) =
        ((i, (tyAppend m recLetter w₁ w₂ y).1), (tyAppend m recLetter w₁ w₂ y).2) := rfl
    rw [e1, e2]
    simp only [appendMat_apply w₁ w₂ y, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    generalize tyAppend m recLetter w₁ w₂ y = tA
    obtain ⟨a, c⟩ := tA
    refine (CodeFamily.Carrier.assocMat_adj_apply i a c _).trans ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

/-- The split of the types read on the coordinates of the record is the split of the coordinates. -/
theorem tyAppend_lettersEquiv : ∀ (w₁ w₂ : List Bool) (y : WordIdx D.letterDim (recWord recLetter (w₁ ++ w₂))),
    tyAppend m recLetter w₁ w₂ (lettersEquiv m.letter m.coord (recWord recLetter (w₁ ++ w₂)) y) =
      (lettersEquiv m.letter m.coord (recWord recLetter w₁) (chainAppendEquiv recLetter w₁ w₂ y).1,
        lettersEquiv m.letter m.coord (recWord recLetter w₂) (chainAppendEquiv recLetter w₁ w₂ y).2)
  | [], _, _ => rfl
  | b :: w₁, w₂, (i, y) =>
    congrArg (fun t : Fine.wordTy Y (m.word (recWord recLetter w₁)) × Fine.wordTy Y (m.word (recWord recLetter w₂)) =>
      (((m.coord (recLetter b) i, t.1), t.2) :
        Fine.wordTy Y (m.word (recWord recLetter (b :: w₁))) × Fine.wordTy Y (m.word (recWord recLetter w₂))))
      (tyAppend_lettersEquiv w₁ w₂ y)

variable (passMem : ∀ u : List (Fin D.letters), S.ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref)
  ((F.framePassage (Fine.wordCar P (m.word u)) sort).submatrix (Prod.map (lettersEquiv m.letter m.coord u) id)
    (Prod.map id (lettersEquiv m.letter m.coord u))))

include mul cross passMem in
/-- **The multiplication map of the record on the opened words of two record words is realized** (Lemma 13.25). -/
theorem realized_recJt (adj : Rp.AdjointClosed) (u v : List (Fin D.letters)) :
    S.Realized sort R (.prod (.prod .ref (.word u)) (.prod .ref (.word v))) (.prod .ref (.prod (.word u) (.word v)))
      (jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
        ((Fine.wordData R hV hp P pass (m.word u)).recPass.reindex (lettersEquiv m.letter m.coord u))
        (WordIdx D.letterDim v)) :=
  SlotPlacementData.realized_jt mul cross adj _ (F.compMul_eq_compMulOf sort R.ι).symm _
    (Fine.OpenedCarrierData.recPass_reindex_unitary _ _) (realized_wordPass m passMem u)

/-- **The split of the coordinates of a joined record word is realized**, beside the reference. -/
theorem realized_chainAppend (adj : Rp.AdjointClosed) (w₁ w₂ : List Bool) :
    S.Realized sort R (.prod .ref (.prod (.word (recWord recLetter w₁)) (.word (recWord recLetter w₂))))
      (.prod .ref (.word (recWord recLetter (w₁ ++ w₂))))
      ((1 : Matrix (D.Reg × (WordIdx D.letterDim (recWord recLetter w₁) × WordIdx D.letterDim (recWord recLetter w₂)))
        (D.Reg × (WordIdx D.letterDim (recWord recLetter w₁) × WordIdx D.letterDim (recWord recLetter w₂))) ℂ).submatrix
          ((Equiv.refl D.Reg).prodCongr (chainAppendEquiv recLetter w₁ w₂)) id) := by
  refine ((SlotPlacementData.Realized.one sort S R .ref).kron sort S R
    (realized_split_of_eq adj (recWord_append recLetter w₁ w₂) _ (chainAppendEquiv_apply recLetter w₁ w₂))).congr
      sort S R ?_
  ext ⟨a, y⟩ ⟨a', q⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id, Matrix.one_apply, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The reassociation of the letters read on the coordinates of the record: the permutation of the split. -/
theorem appendMat_lettersEquiv (w₁ w₂ : List Bool) (z : WordIdx D.letterDim (recWord recLetter (w₁ ++ w₂)))
    (q : Fine.wordTy Y (m.word (recWord recLetter w₁)) × Fine.wordTy Y (m.word (recWord recLetter w₂))) :
    appendMat m recLetter w₁ w₂ (lettersEquiv m.letter m.coord (recWord recLetter (w₁ ++ w₂)) z) q =
      if (lettersEquiv m.letter m.coord (recWord recLetter w₁) (chainAppendEquiv recLetter w₁ w₂ z).1,
        lettersEquiv m.letter m.coord (recWord recLetter w₂) (chainAppendEquiv recLetter w₁ w₂ z).2) = q
      then 1 else 0 := by
  rw [appendMat_apply, tyAppend_lettersEquiv]

/-- **The product of two values through the multiplication map of the openings and the reassociation of the letters**,
in the coordinates of the record: the multiplication map of the record, at the split of the coordinates. -/
theorem appendJoin_apply (w₁ w₂ : List Bool)
    (v₁ : Fin D.rdim × (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).Y → ℂ)
    (v₂ : Fin D.rdim × (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))).Y → ℂ) (p : Fin D.rdim)
    (y : WordIdx D.letterDim (recWord recLetter (w₁ ++ w₂))) :
    (((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ appendMat m recLetter w₁ w₂) *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁)))
          (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))) *ᵥ fun q => v₁ q.1 * v₂ q.2))
        (p, lettersEquiv m.letter m.coord (recWord recLetter (w₁ ++ w₂)) y) =
      ∑ q, jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter w₁)))
          (WordIdx D.letterDim (recWord recLetter w₂)) (p, chainAppendEquiv recLetter w₁ w₂ y) q *
        (v₁ (q.1.1, lettersEquiv m.letter m.coord (recWord recLetter w₁) q.1.2) *
          v₂ (q.2.1, lettersEquiv m.letter m.coord (recWord recLetter w₂) q.2.2)) :=
  Fine.OpenedCarrierData.kron_perm_jMat_mulVec_apply _ _ _ _ _ _ _ (appendMat_lettersEquiv m recLetter w₁ w₂) v₁ v₂ p y

/-- The value at the unit of a joined expression at a coordinate of the record, from the values in the openings. -/
theorem recV_join_apply (h_vv : V * Vᴴ = 1) {g g' : Tl.Gl} (e₁ : Pair.LineExpr (Tl.lineData mm ll lw lst) g)
    (e₂ : Pair.LineExpr (Tl.lineData mm ll lw lst) g') (p : D.Reg)
    (y : WordIdx D.letterDim (recWord recLetter (e₁.wd ++ e₂.wd))) (c : WordIdx D.letterDim []) :
    recV m Tl recLetter hletter (.join e₁ e₂) (p, y) c =
      ∑ q, jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e₁.wd))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter e₁.wd)))
          (WordIdx D.letterDim (recWord recLetter e₂.wd)) (p, chainAppendEquiv recLetter e₁.wd e₂.wd y) q *
        (recV m Tl recLetter hletter e₁ q.1 c * recV m Tl recLetter hletter e₂ q.2 c) :=
  (congrFun (W_openedVec_exprBase_join m Tl recLetter hletter h_vv e₁ e₂)
    (p, lettersEquiv m.letter m.coord (recWord recLetter (e₁.wd ++ e₂.wd)) y)).trans
    (appendJoin_apply m recLetter e₁.wd e₂.wd _ _ p y)

/-- **The value at the unit of a joined expression, in the coordinates of the record**: the multiplication map of the
record on the product of the values, then the split of the coordinates of the joined word. -/
theorem recV_join (h_vv : V * Vᴴ = 1) {g g' : Tl.Gl} (e₁ : Pair.LineExpr (Tl.lineData mm ll lw lst) g)
    (e₂ : Pair.LineExpr (Tl.lineData mm ll lw lst) g') :
    recV m Tl recLetter hletter (.join e₁ e₂) =
      (1 : Matrix (D.Reg × (WordIdx D.letterDim (recWord recLetter e₁.wd) ×
          WordIdx D.letterDim (recWord recLetter e₂.wd)))
        (D.Reg × (WordIdx D.letterDim (recWord recLetter e₁.wd) ×
          WordIdx D.letterDim (recWord recLetter e₂.wd))) ℂ).submatrix
          ((Equiv.refl D.Reg).prodCongr (chainAppendEquiv recLetter e₁.wd e₂.wd)) id *
        (jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e₁.wd))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter e₁.wd)))
            (WordIdx D.letterDim (recWord recLetter e₂.wd)) *
          (Matrix.of fun q c => recV m Tl recLetter hletter e₁ q.1 c * recV m Tl recLetter hletter e₂ q.2 c :
            Matrix ((D.Reg × WordIdx D.letterDim (recWord recLetter e₁.wd)) ×
              (D.Reg × WordIdx D.letterDim (recWord recLetter e₂.wd))) (WordIdx D.letterDim []) ℂ)) := by
  refine Matrix.ext fun i c => ?_
  have h1 := recV_join_apply m Tl recLetter hletter h_vv e₁ e₂ i.1 i.2 c
  have h2 := submatrixOne_mul_apply ((Equiv.refl D.Reg).prodCongr (chainAppendEquiv recLetter e₁.wd e₂.wd))
    (jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
      ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e₁.wd))).recPass.reindex
        (lettersEquiv m.letter m.coord (recWord recLetter e₁.wd)))
        (WordIdx D.letterDim (recWord recLetter e₂.wd)) *
      (Matrix.of fun q c => recV m Tl recLetter hletter e₁ q.1 c * recV m Tl recLetter hletter e₂ q.2 c :
        Matrix ((D.Reg × WordIdx D.letterDim (recWord recLetter e₁.wd)) ×
          (D.Reg × WordIdx D.letterDim (recWord recLetter e₂.wd))) (WordIdx D.letterDim []) ℂ)) i c
  exact h1.trans (h2.trans Matrix.mul_apply).symm

include mul cross passMem in
/-- **The value at the unit of a joined expression is a realized state when those of the two expressions are.** -/
theorem stateMem_recV_join (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed) {g g' : Tl.Gl}
    (e₁ : Pair.LineExpr (Tl.lineData mm ll lw lst) g) (e₂ : Pair.LineExpr (Tl.lineData mm ll lw lst) g')
    (h₁ : S.StateMem sort R (.prod .ref (.word (recWord recLetter e₁.wd))) (recV m Tl recLetter hletter e₁))
    (h₂ : S.StateMem sort R (.prod .ref (.word (recWord recLetter e₂.wd))) (recV m Tl recLetter hletter e₂)) :
    S.StateMem sort R (.prod .ref (.word (recWord recLetter (e₁.wd ++ e₂.wd))))
      (recV m Tl recLetter hletter (.join e₁ e₂)) :=
  (SlotPlacementData.StateMem.of_realized (realized_chainAppend recLetter adj e₁.wd e₂.wd)
    (SlotPlacementData.StateMem.of_realized (realized_recJt m mul cross passMem adj _ _) (h₁.kron h₂))).congr
    (recV_join m Tl recLetter hletter h_vv e₁ e₂).symm

end JoinRecord

end Join

end Chain

end SymPlGH.Evaluation.Odd.Record
