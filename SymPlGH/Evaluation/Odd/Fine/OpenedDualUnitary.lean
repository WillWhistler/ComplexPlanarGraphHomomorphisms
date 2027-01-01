module

public import SymPlGH.Evaluation.Odd.Fine.OpenedDual
public import SymPlGH.Evaluation.Odd.Structure.OuterEnd

@[expose] public section

attribute [local simp] Function.swap

/-!
# The canonical isomorphism of the genuine and the opened dual is unitary (Lemma 13.19)

Lemma 13.19 (the opening keeps duals), Lemma 15.16
(`Wᵛ := F(Vᵛ)`, the genuine dual).

Let `D : Wᵛ → F(Vᵛ)` be the canonical isomorphism between the genuine dual of `W = F(V)` and the
opening of the dual carrier, the mate of the identity of `W` (`ev = F(cap) (D ⊗ 1)`,
`(1 ⊗ D) coev = F(cup)`). It is unitary:

* the genuine evaluation and coevaluation read the trace (`trace_dualEv_conj`,
  `trace_dualCoev_conj`): `Tr (ev (g ⊗ 1) ev*) = Tr g = Tr (coev* (1 ⊗ g) coev)` for every
  endomorphism `g` of `Wᵛ`, by `∑ b_i² = 1`;
* the opened cap and cup have the Gram `|Y|`;
* hence `Q := D* D` has `Tr Q = Tr Q⁻¹ = dim Wᵛ`, and `Tr ((Q − 1) Q⁻¹ (Q − 1)) = 0` forces `Q = 1`
  (`eq_one_of_trace_inv`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Fine
open scoped Kronecker

section MatrixTrace

open scoped ComplexOrder

/-- **A positive matrix whose trace and the trace of its inverse are both the dimension is the
identity**: `Tr ((Q − 1) Q⁻¹ (Q − 1)) = Tr Q + Tr Q⁻¹ − 2n = 0`. -/
theorem eq_one_of_trace_inv {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] (Q Qi : Matrix n n ℂ)
    (C : Matrix n m ℂ)
    (hQ : Qᴴ = Q) (hQi : Qi = C * Cᴴ) (h1 : Q * Qi = 1) (h2 : Qi * Q = 1)
    (t1 : Q.trace = Fintype.card n) (t2 : Qi.trace = Fintype.card n) : Q = 1 := by
  have hX : ((Q - 1) * C) * ((Q - 1) * C)ᴴ = Q - 1 - 1 + Qi := by
    rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, hQ]
    calc (Q - 1) * C * (Cᴴ * (Q - 1)) = (Q - 1) * Qi * (Q - 1) := by
          rw [hQi]; simp only [Matrix.mul_assoc]
      _ = Q * Qi * Q - Q * Qi - Qi * Q + Qi := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
      _ = _ := by rw [h1, h2, Matrix.one_mul]
  have htr : (((Q - 1) * C) * ((Q - 1) * C)ᴴ).trace = 0 := by
    rw [hX, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_one, t1, t2]
    ring
  have hz := (Matrix.trace_mul_conjTranspose_self_eq_zero_iff).mp htr
  have : (Q - 1) * Qi = 0 := by rw [hQi, ← Matrix.mul_assoc, hz, Matrix.zero_mul]
  have h3 : (Q - 1) * Qi * Q = 0 := by rw [this, Matrix.zero_mul]
  rw [Matrix.mul_assoc, h2, Matrix.mul_one] at h3
  exact sub_eq_zero.mp h3

end MatrixTrace

namespace Chains.BimCat

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The evaluation on the coordinates of `Mᵛ ⊗ M`. -/
def evFlatD (M : BimCat F) : Matrix (Fin F.k) ((dualObj M).bim.ι × M.bim.ι) ℂ := M.dualEvFlat

/-- The coevaluation on the coordinates of `M ⊗ Mᵛ`. -/
def coevFlatD (M : BimCat F) : Matrix (M.bim.ι × (dualObj M).bim.ι) (Fin F.k) ℂ := M.dualCoevFlat

/-- The matrix of the dual evaluation is the flat dual evaluation times the balanced embedding. -/
theorem mat_dualEv (M : BimCat F) :
    mat M.dualEv = evFlatD M * (bc (dualObj M) M).E := by
  have h := SymPlGH.Decision.Spaces.Pair.BalObj.mat_eq_bflat M.evB
  rw [M.evB_flat] at h
  change mat M.dualEv = _ at h
  rw [h]
  simp [SymPlGH.Decision.Spaces.Pair.BalObj.bQ, BimTree.Q]
  erw [Matrix.one_mul]
  rfl

/-- The matrix of the evaluation on the balanced coordinates. -/
def matEv (M : BimCat F) : Matrix (Fin F.k) (Fin (bc (dualObj M) M).d) ℂ := mat M.dualEv

/-- The flat dual evaluation is the evaluation matrix times the adjoint balanced embedding. -/
theorem evFlatD_eq (M : BimCat F) : evFlatD M = matEv M * (bc (dualObj M) M).Eᴴ := by
  have h := M.evB_flat
  unfold SymPlGH.Decision.Spaces.Pair.BalObj.bflat at h
  simp only [SymPlGH.Decision.Spaces.Pair.BalObj.bQ, BimTree.Q] at h
  rw [one_kronecker_one] at h
  erw [Matrix.one_mul, Matrix.one_mul] at h
  exact h.symm

/-- `Tr (rows(r) (g ⊗ 1) rows(r)*) = Tr g` for a self-adjoint family with `∑ r_i² = 1`. -/
theorem trace_famRows_kron {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (r : n → Matrix ι ι ℂ) (hsa : ∀ i, (r i)ᴴ = r i) (hsum : ∑ i, r i * r i = 1)
    (g : Matrix ι ι ℂ) :
    (famRows r * (g ⊗ₖ (1 : Matrix ι ι ℂ)) * (famRows r)ᴴ).trace = g.trace := by
  rw [famRows_mul_kron]
  have h : ∀ (G H : n → Matrix ι ι ℂ), (famRows G * (famRows H)ᴴ).trace =
      ∑ i, (G i * (H i)ᴴ).trace := by
    intro G H
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, famRows_apply,
      conjTranspose_apply]
  rw [h]
  simp only [Matrix.mul_one, hsa]
  rw [← Matrix.trace_sum]
  simp only [Matrix.mul_assoc, ← Matrix.mul_sum, hsum, Matrix.mul_one, Matrix.trace_transpose]

/-- **The genuine evaluation reads the trace**: `Tr (ev (g ⊗ 1) ev*) = Tr g`. -/
theorem trace_dualEv_conj (M : BimCat F) (g : dualObj M ⟶ dualObj M) :
    (mat (adj M.dualEv ≫ (g ▷ M) ≫ M.dualEv)).trace = (mat g).trace := by
  have e1 : mat (adj M.dualEv ≫ (g ▷ M) ≫ M.dualEv) =
      evFlatD M * (mat g ⊗ₖ (1 : Matrix M.bim.ι M.bim.ι ℂ)) * (evFlatD M)ᴴ := by
    rw [evFlatD_eq, conjTranspose_mul, conjTranspose_conjTranspose]
    change matEv M * tmat (mat g) (1 : Matrix M.bim.ι M.bim.ι ℂ) * (matEv M)ᴴ = _
    unfold tmat
    simp only [Matrix.mul_assoc]
  rw [e1]
  exact trace_famRows_kron (fun i => M.bim.right (op (F.b i))) (right_b_adj M) M.sum_right_sq
    (mat (M := dualObj M) (N := dualObj M) g)


/-- The matrix of the coevaluation on the balanced coordinates. -/
def matCoev (M : BimCat F) : Matrix (Fin (bc M (dualObj M)).d) (Fin F.k) ℂ := mat M.dualCoev

/-- The flat dual coevaluation is the balanced embedding times the coevaluation matrix. -/
theorem coevFlatD_eq (M : BimCat F) : coevFlatD M = (bc M (dualObj M)).E * matCoev M := by
  have h := M.coevB_flat
  unfold SymPlGH.Decision.Spaces.Pair.BalObj.bflat at h
  simp only [SymPlGH.Decision.Spaces.Pair.BalObj.bQ, BimTree.Q, conjTranspose_one] at h
  rw [one_kronecker_one] at h
  erw [Matrix.one_mul] at h
  exact h.symm.trans (Matrix.mul_one _)

/-- `Tr (cols(l)* (1 ⊗ g) cols(l)) = Tr g` for a self-adjoint family with `∑ l_j² = 1`. -/
theorem trace_famCols_kron {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (l : n → Matrix ι ι ℂ) (hsa : ∀ j, (l j)ᴴ = l j) (hsum : ∑ j, l j * l j = 1)
    (g : Matrix ι ι ℂ) :
    ((famCols l)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ g) * famCols l).trace = g.trace := by
  rw [Matrix.mul_assoc, kron_mul_famCols]
  have h : ∀ (G H : n → Matrix ι ι ℂ), ((famCols G)ᴴ * famCols H).trace =
      ∑ j, ((G j)ᴴ * H j).trace := by
    intro G H
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, famCols_apply,
      conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h]
  simp only [Matrix.one_mul, hsa]
  rw [← Matrix.trace_sum]
  simp only [← Matrix.mul_assoc, ← Matrix.sum_mul, hsum, Matrix.one_mul, Matrix.trace_transpose]

/-- **The genuine coevaluation reads the trace**: `Tr (coev* (1 ⊗ g) coev) = Tr g`. -/
theorem trace_dualCoev_conj (M : BimCat F) (g : dualObj M ⟶ dualObj M) :
    (mat (M.dualCoev ≫ (M ◁ g) ≫ adj M.dualCoev)).trace = (mat g).trace := by
  have e1 : mat (M.dualCoev ≫ (M ◁ g) ≫ adj M.dualCoev) =
      (coevFlatD M)ᴴ * ((1 : Matrix M.bim.ι M.bim.ι ℂ) ⊗ₖ mat g) * coevFlatD M := by
    rw [coevFlatD_eq, conjTranspose_mul]
    change (matCoev M)ᴴ * tmat (1 : Matrix M.bim.ι M.bim.ι ℂ) (mat g) * matCoev M = _
    unfold tmat
    simp only [Matrix.mul_assoc]
  rw [e1]
  exact trace_famCols_kron (fun j => M.bim.left (F.b j)) (left_b_adj M) M.sum_left_sq
    (mat (M := dualObj M) (N := dualObj M) g)

/-- The adjoint of a left whiskering of bimodule maps is the left whiskering of the adjoint. -/
theorem adj_whiskerLeft_bim (X : BimCat F) {Y Z : BimCat F} (f : Y ⟶ Z) :
    adj (X ◁ f) = X ◁ adj f :=
  bimMonoidalDagger.adjoint_whiskerLeft X f

/-- The adjoint of a right whiskering of bimodule maps is the right whiskering of the adjoint. -/
theorem adj_whiskerRight_bim {Y Z : BimCat F} (f : Y ⟶ Z) (X : BimCat F) :
    adj (f ▷ X) = adj f ▷ X :=
  bimMonoidalDagger.adjoint_whiskerRight f X

/-- The adjoint of a composite of bimodule maps is the reversed composite. -/
theorem adj_comp' {A B C : BimCat F} (f : A ⟶ B) (g : B ⟶ C) : adj (f ≫ g) = adj g ≫ adj f := by
  apply mat_injective
  rw [mat_adj, mat_comp, mat_comp, mat_adj, mat_adj, conjTranspose_mul]

/-- The trace of the matrix of `c` times the identity on the tensor unit is `c * k`. -/
theorem trace_mat_smul_id (c : ℂ) :
    (mat (c • 𝟙 (𝟙_ (BimCat F)))).trace = c * F.k := by
  change (c • (1 : Matrix (Fin F.k) (Fin F.k) ℂ)).trace = _
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]

/-- **The canonical isomorphism of the genuine dual with another right dual is unitary** when the
other pairing has the Gram `c` on both sides and `c · dim K = dim Mᵛ`. -/
theorem rightDualIso_unitary {X Y : BimCat F} (p : ExactPairing X Y) (c : ℂ)
    (hε : adj p.evaluation' ≫ p.evaluation' = c • 𝟙 _)
    (hη : p.coevaluation' ≫ adj p.coevaluation' = c • 𝟙 _)
    (hdim : (Fintype.card (dualObj X).bim.ι : ℂ) = c * F.k) :
    (rightDualIso (dualPairing X) p).hom ≫ adj (rightDualIso (dualPairing X) p).hom = 𝟙 _ := by
  set D := (rightDualIso (dualPairing X) p).hom with hD
  set E := (rightDualIso (dualPairing X) p).inv with hE
  have hev : (D ▷ X) ≫ p.evaluation' = X.dualEv := by
    have h := @rightAdjointMate_comp_evaluation _ _ _ X X (HasRightDual.mk (rightDual := Y))
      (HasRightDual.mk (rightDual := dualObj X) (exact := dualPairing X)) (𝟙 X)
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
    exact h
  have hcoev : X.dualCoev ≫ (X ◁ D) = p.coevaluation' := by
    have h := @coevaluation_comp_rightAdjointMate _ _ _ X X (HasRightDual.mk (rightDual := Y))
      (HasRightDual.mk (rightDual := dualObj X) (exact := dualPairing X)) (𝟙 X)
    rw [MonoidalCategory.id_whiskerRight, Category.comp_id] at h
    exact h
  have hDE : D ≫ E = 𝟙 _ := (rightDualIso (dualPairing X) p).hom_inv_id
  have hED : E ≫ D = 𝟙 _ := (rightDualIso (dualPairing X) p).inv_hom_id
  -- the trace of `D* D`
  have tQ : (mat (D ≫ adj D)).trace = c * F.k := by
    rw [← trace_dualCoev_conj X (D ≫ adj D)]
    have e : X.dualCoev ≫ (X ◁ (D ≫ adj D)) ≫ adj X.dualCoev =
        p.coevaluation' ≫ adj p.coevaluation' := by
      rw [← hcoev, adj_comp', MonoidalCategory.whiskerLeft_comp, adj_whiskerLeft_bim]
      simp only [Category.assoc]
    rw [e, hη, trace_mat_smul_id]
  -- the trace of `(D* D)⁻¹ = E E*`
  have hev' : (E ▷ X) ≫ X.dualEv = p.evaluation' := by
    rw [← hev, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hED,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  have tQi : (mat (adj E ≫ E)).trace = c * F.k := by
    rw [← trace_dualEv_conj X (adj E ≫ E)]
    have e : adj X.dualEv ≫ ((adj E ≫ E) ▷ X) ≫ X.dualEv =
        adj p.evaluation' ≫ p.evaluation' := by
      rw [← hev', adj_comp', MonoidalCategory.comp_whiskerRight, adj_whiskerRight_bim]
      simp only [Category.assoc]
    rw [e, hε, trace_mat_smul_id]
  have m1 : mat D * mat E = 1 := by rw [← mat_comp, hED, mat_id]
  have m2 : mat E * mat D = 1 := by rw [← mat_comp, hDE, mat_id]
  apply mat_injective
  rw [mat_id]
  refine eq_one_of_trace_inv (mat (D ≫ adj D)) (mat (adj E ≫ E)) (mat E) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mat_comp, mat_adj, conjTranspose_mul, conjTranspose_conjTranspose]
  · rw [mat_comp, mat_adj]
  · rw [mat_comp, mat_comp, mat_adj, mat_adj]
    calc (mat D)ᴴ * mat D * (mat E * (mat E)ᴴ) = (mat D)ᴴ * (mat D * mat E) * (mat E)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [m1, Matrix.mul_one, ← conjTranspose_mul, m2, conjTranspose_one]
  · rw [mat_comp, mat_comp, mat_adj, mat_adj]
    calc mat E * (mat E)ᴴ * ((mat D)ᴴ * mat D) = mat E * ((mat D * mat E)ᴴ) * mat D := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [m1, conjTranspose_one, Matrix.mul_one, m2]
  · rw [tQ, ← hdim]
  · rw [tQi, ← hdim]

open scoped MatrixOrder ComplexOrder in
/-- The unitary part of a unitary isomorphism is the isomorphism. -/
theorem polarHom_eq_of_unitary {X Y : BimCat F} (e : X ≅ Y) (h : e.hom ≫ adj e.hom = 𝟙 X) :
    polarHom e = e.hom := by
  have hP : mat (polarGram e) = 1 := by
    change mat (e.hom ≫ adj e.hom) = 1
    rw [h, mat_id]
  have hPi : mat (polarGramInv e) = 1 := by
    have := polarGram_mul_inv e
    rwa [hP, Matrix.one_mul] at this
  apply mat_injective
  rw [mat_polarHom]
  unfold polarSqrtInv polarSqrt
  rw [hP, hPi, CFC.sqrt_one, Matrix.mul_one, Matrix.mul_one]

/-- The adjoint of bimodule maps is an involution. -/
theorem adj_adj_bim {X Y : BimCat F} (f : X ⟶ Y) : adj (adj f) = f := by
  apply mat_injective
  rw [mat_adj, mat_adj, conjTranspose_conjTranspose]

/-- The matrix of a scalar multiple of a bimodule map is the scalar multiple. -/
theorem mat_smul_bim {X Y : BimCat F} (c : ℂ) (f : X ⟶ Y) : mat (c • f) = c • mat f := rfl

end Chains.BimCat

namespace Fine.OpenedCarrierData

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

/-- Every scalar multiple of the identity is pass-natural. -/
theorem PassNatural.smul_one (D : OpenedCarrierData laws std hV hp) (c : ℂ) :
    PassNatural D D (c • (1 : Matrix D.Y D.Y ℂ)) := by
  unfold PassNatural
  rw [kronecker_smul, smul_kronecker, one_kronecker_one, one_kronecker_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- The opened morphism of `c` times the identity is `c` times the identity of the letter. -/
theorem openedHom_smul_one (D : OpenedCarrierData laws std hV hp) (c : ℂ) :
    openedHom (c • (1 : Matrix D.Y D.Y ℂ)) (PassNatural.smul_one D c) = c • 𝟙 D.letter := by
  apply Chains.BimCat.mat_injective
  rw [Chains.BimCat.mat_smul_bim, mat_openedHom, Chains.BimCat.mat_id, kronecker_smul,
    one_kronecker_one]
  rfl

/-- `F(f)* F(f) = F(f f*)` for the opening of a map into a carrier. -/
theorem adj_openedHom_comp {D₁ D₂ : OpenedCarrierData laws std hV hp} {f : Matrix D₂.Y D₁.Y ℂ}
    (hf : PassNatural D₁ D₂ f) (c : ℂ) (hg : f * fᴴ = c • 1) :
    Chains.BimCat.adj (openedHom f hf) ≫ openedHom f hf = c • 𝟙 D₂.letter := by
  rw [adj_openedHom, openedHom_comp, ← openedHom_smul_one]
  exact openedHom_eq_of_eq _ _ hg

/-- If `fᴴ f = c`, the opened map of `f` followed by its adjoint is `c` times the identity. -/
theorem openedHom_comp_adj {D₁ D₂ : OpenedCarrierData laws std hV hp} {f : Matrix D₂.Y D₁.Y ℂ}
    (hf : PassNatural D₁ D₂ f) (c : ℂ) (hg : fᴴ * f = c • 1) :
    openedHom f hf ≫ Chains.BimCat.adj (openedHom f hf) = c • 𝟙 D₁.letter := by
  rw [adj_openedHom, openedHom_comp, ← openedHom_smul_one]
  exact openedHom_eq_of_eq _ _ hg

end Fine.OpenedCarrierData

section CopyGram

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The Gram of the cap `Σ_i ⟨e_i ⊗ e_i|` is `|W|`. -/
theorem copy_cap_gram :
    (CodeFamily.Carrier.onesRow W * (coordinateCopy (C := W))ᴴ) *
      (CodeFamily.Carrier.onesRow W * (coordinateCopy (C := W))ᴴ)ᴴ = (Fintype.card W : ℂ) • 1 := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, onesRow_mul_copyAdj, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  simp [apply_ite (starRingEnd ℂ), Finset.sum_ite_eq]

/-- The Gram of the cup `Σ_i |e_i ⊗ e_i⟩` is `|W|`. -/
theorem copy_cup_gram :
    (coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ)ᴴ *
      (coordinateCopy (C := W) * (CodeFamily.Carrier.onesRow W)ᴴ) = (Fintype.card W : ℂ) • 1 := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, copy_mul_onesRowAdj, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]
  simp [apply_ite (starRingEnd ℂ), Finset.sum_ite_eq]

end CopyGram

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {Y Y' : Type} [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']
  (P : F.Carrier Y) (Q : F.Carrier Y')
  {capM : Matrix Unit (Y' × Y) ℂ} {cupM : Matrix (Y × Y') Unit ℂ}
  (hcap : CodeFamily.Carrier.Hom (Q.tensor P) (CodeFamily.Carrier.unitC F) capM)
  (hcup : CodeFamily.Carrier.Hom (CodeFamily.Carrier.unitC F) (P.tensor Q) cupM)
  (pP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass P sort R.ι) (V * Vᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V * Vᴴ))
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V * Vᴴ))
  (pPQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (P.tensor Q) sort R.ι) (V * Vᴴ))
  (pQP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass (Q.tensor P) sort R.ι) (V * Vᴴ))

/-- The adjoint of the inverse unit comparison of openings is the comparison. -/
theorem adj_unitCarrierIso_inv :
    Chains.BimCat.adj (unitCarrierIso R hV hp pU).inv = (unitCarrierIso R hV hp pU).hom :=
  Chains.BimCat.adj_adj_bim _

/-- **The Gram of the opened cap.** -/
theorem carrierEv_gram (c : ℂ) (hg : capM * capMᴴ = c • 1) :
    Chains.BimCat.adj (carrierEv R hV hp P Q hcap pP pQ pU pQP) ≫
      carrierEv R hV hp P Q hcap pP pQ pU pQP = c • 𝟙 _ := by
  unfold carrierEv
  rw [Chains.BimCat.adj_comp', Chains.BimCat.adj_comp', adj_unitCarrierIso_inv]
  have hΦ : Chains.BimCat.adj (carrierTensorIso R Q P hV hp pQ pP pQP).hom =
      (carrierTensorIso R Q P hV hp pQ pP pQP).inv := rfl
  have hF := OpenedCarrierData.adj_openedHom_comp (passNatural_of_hom R hV hp hcap pQP pU) c hg
  change Chains.BimCat.adj (carrierHom R hV hp hcap pQP pU) ≫ carrierHom R hV hp hcap pQP pU =
    c • 𝟙 _ at hF
  rw [hΦ]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hF, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

/-- **The Gram of the opened cup.** -/
theorem carrierCoev_gram (c : ℂ) (hg : cupMᴴ * cupM = c • 1) :
    carrierCoev R hV hp P Q hcup pP pQ pU pPQ ≫
      Chains.BimCat.adj (carrierCoev R hV hp P Q hcup pP pQ pU pPQ) = c • 𝟙 _ := by
  unfold carrierCoev
  rw [Chains.BimCat.adj_comp', Chains.BimCat.adj_comp']
  have hΦ : Chains.BimCat.adj (carrierTensorIso R P Q hV hp pP pQ pPQ).inv =
      (carrierTensorIso R P Q hV hp pP pQ pPQ).hom := Chains.BimCat.adj_adj_bim _
  have hU : Chains.BimCat.adj (unitCarrierIso R hV hp pU).hom = (unitCarrierIso R hV hp pU).inv := rfl
  have hF := OpenedCarrierData.openedHom_comp_adj (passNatural_of_hom R hV hp hcup pU pPQ) c hg
  change carrierHom R hV hp hcup pU pPQ ≫ Chains.BimCat.adj (carrierHom R hV hp hcup pU pPQ) =
    c • 𝟙 _ at hF
  rw [hΦ, hU]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hF, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.hom_inv_id]

variable
  (pUP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor P) sort R.ι) (V * Vᴴ))
  (pPU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V * Vᴴ))
  (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V * Vᴴ))
  (pPQ_P : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((P.tensor Q).tensor P) sort R.ι) (V * Vᴴ))
  (pP_QP : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (P.tensor (Q.tensor P)) sort R.ι) (V * Vᴴ))
  (pQP_Q : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass ((Q.tensor P).tensor Q) sort R.ι) (V * Vᴴ))
  (pQ_PQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Q.tensor (P.tensor Q)) sort R.ι) (V * Vᴴ))
  (snakeL : CodeFamily.Carrier.rightUnitorMat Y * ((1 : Matrix Y Y ℂ) ⊗ₖ capM) *
      (CodeFamily.Carrier.assocMat Y Y' Y)ᴴ * (cupM ⊗ₖ (1 : Matrix Y Y ℂ)) *
      (CodeFamily.Carrier.leftUnitorMat Y)ᴴ = 1)
  (snakeR : CodeFamily.Carrier.leftUnitorMat Y' * (capM ⊗ₖ (1 : Matrix Y' Y' ℂ)) *
      CodeFamily.Carrier.assocMat Y' Y Y' * ((1 : Matrix Y' Y' ℂ) ⊗ₖ cupM) *
      (CodeFamily.Carrier.rightUnitorMat Y')ᴴ = 1)
  (hcapG : capM * capMᴴ = (Fintype.card Y : ℂ) • 1)
  (hcupG : cupMᴴ * cupM = (Fintype.card Y : ℂ) • 1)

include hcapG hcupG in
/-- **Lemma 13.19, unitarily: the canonical isomorphism `F(P)ᵛ ≅ F(Q)` is unitary**, so the unitary
dual map is the mate of the identity: `ev = F(cap) (D ⊗ 1)`. -/
theorem dualCarrierHom_eq_mate :
    dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR =
      (rightDualIso (Chains.BimCat.dualPairing _)
        (carrierPairing R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q
          pQ_PQ snakeL snakeR)).hom := by
  refine Chains.BimCat.polarHom_eq_of_unitary _
    (Chains.BimCat.rightDualIso_unitary _ (Fintype.card Y)
      (carrierEv_gram R hV hp P Q hcap pP pQ pU pQP _ hcapG)
      (carrierCoev_gram R hV hp P Q hcup pP pQ pU pPQ _ hcupG) ?_)
  change (Fintype.card (Fin r × Y) : ℂ) = _
  rw [Fintype.card_prod, Fintype.card_fin,
    cornerRefFrobenius_k (laws := R.specialDaggerFrobenius) (hp := hp)]
  push_cast; ring

include hcapG hcupG in
/-- **The unitary dual map carries the genuine evaluation to the opened cap.** -/
theorem dualCarrierHom_ev :
    (dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR ▷ (carrierData R P hV hp pP).letter) ≫
      carrierEv R hV hp P Q hcap pP pQ pU pQP = (carrierData R P hV hp pP).letter.dualEv := by
  rw [dualCarrierHom_eq_mate R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
    pQP_Q pQ_PQ snakeL snakeR hcapG hcupG]
  have h := @rightAdjointMate_comp_evaluation _ _ _ _ _
    (HasRightDual.mk (rightDual := (carrierData R Q hV hp pQ).letter)
      (exact := carrierPairing R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
        pQP_Q pQ_PQ snakeL snakeR))
    (HasRightDual.mk (rightDual := Chains.BimCat.dualObj (carrierData R P hV hp pP).letter)
      (exact := Chains.BimCat.dualPairing _)) (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  exact h

include hcapG hcupG in
/-- **The unitary dual map carries the genuine coevaluation to the opened cup.** -/
theorem dualCarrierHom_coev :
    (carrierData R P hV hp pP).letter.dualCoev ≫ ((carrierData R P hV hp pP).letter ◁
      dualCarrierHom R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP pQP_Q pQ_PQ
        snakeL snakeR) = carrierCoev R hV hp P Q hcup pP pQ pU pPQ := by
  rw [dualCarrierHom_eq_mate R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
    pQP_Q pQ_PQ snakeL snakeR hcapG hcupG]
  have h := @coevaluation_comp_rightAdjointMate _ _ _ _ _
    (HasRightDual.mk (rightDual := (carrierData R Q hV hp pQ).letter)
      (exact := carrierPairing R hV hp P Q hcap hcup pP pQ pU pPQ pQP pUP pPU pUQ pQU pPQ_P pP_QP
        pQP_Q pQ_PQ snakeL snakeR))
    (HasRightDual.mk (rightDual := Chains.BimCat.dualObj (carrierData R P hV hp pP).letter)
      (exact := Chains.BimCat.dualPairing _)) (𝟙 _)
  rw [MonoidalCategory.id_whiskerRight, Category.comp_id] at h
  exact h

end Resolution

end SymPlGH.Evaluation.Odd
