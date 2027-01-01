module

public import SymPlGH.Evaluation.Odd.Record.LineStates
public import SymPlGH.Evaluation.Odd.Record.RealizedPalette

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bends of the expressions on the twisted lines, and the realization of all the expressions (Section 44)

Section 43 (for `u` on `L_g`, the opened cup is inserted to the right of `L_g`, `L_g` is passed through `F(Y)`, and
`u` is applied on the middle leg. The passage `L_g F(Y) → F(Y) L_g` of Lemma 13.27 sends `η ⋆ j(e_i)` to `j(e_i) ⋆ η`;
the expressions are native up to scale), Lemma 13.27 (the unitary `W_g`), Section 44.

* `mat_lineBend_unit`: **the value at the unit of a bend**, in the coordinates of the balanced products: the vector of
  the cup in the Kronecker coordinates, with the twisted unitary on its first leg and the value of the map inserted
  between its legs; `bendWord_functor`: the bend of a map into a realized word, for the reading of words;
* `shapeMem_unitLeft`, `stateMem_insert`: **a realized state inserted between the two legs of a realized state is a
  realized state**;
* `W_openedVec_bend`: the value of a bend followed by maps of its legs into openings, in the coordinates `W`;
  `exprBase_bend`: an expression bent at a letter, read on the openings of its base word;
* `flatCup`, `twistedCupRec`: the twisted cup of a letter, flat and in the coordinates of the record; `recV_bend`:
  **the value at the unit of a bent expression is the twisted cup with the value of the expression inserted between
  its legs, followed by the multiplication maps of the record**;
* `stateMem_recV_bend`, `stateMem_recV`: **the values at the unit of all the expressions are realized states**, by
  induction over the leaves, the joins and the bends; `realized_recM`: the record matrices of all the expressions are
  realized; `realProj_of_leaves`: **the hypothesis `RealProj` of the table**, from the realization of the leaves and
  of the twisted cups of the letters;
* `toPlacement_passMem`: the passage of the frame through the carrier of a word of letters is a member of the record
  placement of a palette frame data (the hypothesis `passMem` of the supply, at the palette).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Kron

variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [DecidableEq p]

/-- A Kronecker product with an identity on the right acts fiberwise. -/
theorem kronOne_mulVec_apply (A : Matrix m n ℂ) (G : n × p → ℂ) (x : m) (z : p) :
    ((A ⊗ₖ (1 : Matrix p p ℂ)) *ᵥ G) (x, z) = (A *ᵥ fun y => G (y, z)) x := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A Kronecker product with an identity on the left acts fiberwise. -/
theorem oneKron_mulVec_apply (B : Matrix m n ℂ) (G : p × n → ℂ) (z : p) (x : m) :
    (((1 : Matrix p p ℂ) ⊗ₖ B) *ᵥ G) (z, x) = (B *ᵥ fun y => G (z, y)) x := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single z (fun b _ hb => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hb]) (by simp)]
  simp

end Kron

/-- A permutation matrix on a vector reads the vector through the inverse permutation. -/
theorem ofEquiv_mulVec_symm_apply {X Y : Type} [Fintype X] [DecidableEq Y] (e : X ≃ Y) (f : X → ℂ) (y : Y) :
    (ofEquiv e *ᵥ f) y = f (e.symm y) := by
  simp only [Matrix.mulVec, dotProduct, ofEquiv_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (e.symm y) (fun b _ hb => ?_) (by simp)]
  · simp
  · rw [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, Equiv.symm_apply_apply]) hb

/-- **A product of maps on the balanced classes** is the class of the Kronecker product of the maps. -/
theorem mat_tensorHom_mul_Ebadj {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') :
    mat (f ⊗ₘ g) * (Eb M N)ᴴ = (Eb M' N')ᴴ * (mat f ⊗ₖ mat g) := by
  rw [mat_tensor_Eb, Matrix.mul_assoc _ (Eb M N), Eb_range, Matrix.mul_assoc,
    ← RefBimodule.balancing_tensor_comm F.toSeparability f g, ← Matrix.mul_assoc, Eb_adj_bal]

/-- **A product of maps on the class of a vector of the Kronecker product** is the class of the Kronecker product of
the maps on it. -/
theorem mat_tensorHom_mulVec_Eadj {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N')
    (v : M.bim.ι × N.bim.ι → ℂ) :
    mat (f ⊗ₘ g) *ᵥ ((Eb M N)ᴴ *ᵥ v) = (Eb M' N')ᴴ *ᵥ ((mat f ⊗ₖ mat g) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, mat_tensorHom_mul_Ebadj, ← Matrix.mulVec_mulVec]

/-- The matrix of a left whiskering applied after the adjoint tensor comparison is the adjoint comparison applied
after `1 ⊗ g`. -/
theorem mat_whiskerLeft_mulVec_Eadj (X : BimCat F) {N N' : BimCat F} (g : N ⟶ N') (v : X.bim.ι × N.bim.ι → ℂ) :
    mat (X ◁ g) *ᵥ ((Eb X N)ᴴ *ᵥ v) = (Eb X N')ᴴ *ᵥ (((1 : Matrix X.bim.ι X.bim.ι ℂ) ⊗ₖ mat g) *ᵥ v) :=
  mat_tensorHom_mulVec_Eadj (𝟙 X) g v

/-- The matrix of a right whiskering applied after the adjoint tensor comparison is the adjoint comparison applied
after `f ⊗ 1`. -/
theorem mat_whiskerRight_mulVec_Eadj {M M' : BimCat F} (f : M ⟶ M') (Y : BimCat F) (v : M.bim.ι × Y.bim.ι → ℂ) :
    mat (f ▷ Y) *ᵥ ((Eb M Y)ᴴ *ᵥ v) = (Eb M' Y)ᴴ *ᵥ ((mat f ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) *ᵥ v) :=
  mat_tensorHom_mulVec_Eadj f (𝟙 Y) v

/-- The right action on a vector beside the unit of the reference is the vector. -/
theorem actR_mulVec_unit (M : BimCat F) (w : M.bim.ι → ℂ) :
    actR M *ᵥ (fun p : M.bim.ι × Fin F.k => w p.1 * unitVec F p.2) = w := by
  have e := congrArg (· *ᵥ w) (right_expand M 1)
  simp only [mul_one, MulOpposite.op_one, map_one, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec] at e
  ext m
  rw [congrFun e m, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, actR, Matrix.of_apply, Fintype.sum_prod_type, unitVec, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **The inverse of the right unitor** takes a vector to its class beside the unit of the reference. -/
theorem mat_rightUnitor_inv_mulVec (M : BimCat F) (w : M.bim.ι → ℂ) :
    mat (ρ_ M).inv *ᵥ w = (Eb M (𝟙_ (BimCat F)))ᴴ *ᵥ fun p => w p.1 * unitVec F p.2 := by
  have hhom : mat (ρ_ M).hom *ᵥ ((Eb M (𝟙_ (BimCat F)))ᴴ *ᵥ fun p => w p.1 * unitVec F p.2) = w := by
    change (actR M * Eb M (unitObj F)) *ᵥ ((Eb M (unitObj F))ᴴ *ᵥ fun p => w p.1 * unitVec F p.2) = w
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Eb_range, ← actR_adj_mul,
      ← Matrix.mul_assoc, actR_mul_adj, Matrix.one_mul, actR_mulVec_unit]
  have hinv : mat (ρ_ M).inv * mat (ρ_ M).hom = 1 := by
    rw [← mat_comp, Iso.hom_inv_id, mat_id]
  calc mat (ρ_ M).inv *ᵥ w = mat (ρ_ M).inv *ᵥ (mat (ρ_ M).hom *ᵥ
        ((Eb M (𝟙_ (BimCat F)))ᴴ *ᵥ fun p => w p.1 * unitVec F p.2)) := by rw [hhom]
    _ = _ := by
      rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- **A comparison of bracketings on a vector of the letters**: the vector reindexed along the shift. -/
theorem cmp_mulVec_Qadj {w w' : BimTree F} (S : BimTree.Shift w w') (f : BimTree.Ix w → ℂ) :
    S.cmp *ᵥ ((BimTree.Q w)ᴴ *ᵥ f) = (BimTree.Q w')ᴴ *ᵥ (ofEquiv S.σ *ᵥ f) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  unfold BimTree.Shift.cmp
  rw [Matrix.mul_assoc, BimTree.Q_range, Matrix.mul_assoc, S.P_comm, ← Matrix.mul_assoc, BimTree.Qadj_P]

/-- The adjoint comparison of a left-nested tree of three objects is the adjoint comparison of the outer product after
that of the inner one. -/
theorem Qadj_assocLeft_mulVec (A B C : BimCat F) (f : (A.bim.ι × B.bim.ι) × C.bim.ι → ℂ) :
    (BimTree.Q (.node (.node (.leaf A) (.leaf B)) (.leaf C)))ᴴ *ᵥ f =
      (Eb (A ⊗ B) C)ᴴ *ᵥ (((Eb A B)ᴴ ⊗ₖ (1 : Matrix C.bim.ι C.bim.ι ℂ)) *ᵥ f) := by
  have hu : (BimTree.Q (.node (.leaf A) (.leaf B)))ᴴ = (Eb A B)ᴴ := by
    change (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (1 : Matrix B.bim.ι B.bim.ι ℂ)) * (bc A B).E)ᴴ = _
    rw [Matrix.one_kronecker_one, Matrix.one_mul]
    rfl
  change ((BimTree.Q (.node (.leaf A) (.leaf B)) ⊗ₖ (1 : Matrix C.bim.ι C.bim.ι ℂ)) *
    (bc (BimTree.obj (.node (.leaf A) (.leaf B))) C).E)ᴴ *ᵥ f = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hu,
    ← Matrix.mulVec_mulVec]
  rfl

/-- The adjoint comparison of a right-nested tree of three objects is the adjoint comparison of the outer product
after that of the inner one. -/
theorem Qadj_assocRight_mulVec (A B C : BimCat F) (f : A.bim.ι × (B.bim.ι × C.bim.ι) → ℂ) :
    (BimTree.Q (.node (.leaf A) (.node (.leaf B) (.leaf C))))ᴴ *ᵥ f =
      (Eb A (B ⊗ C))ᴴ *ᵥ (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (Eb B C)ᴴ) *ᵥ f) := by
  have hu : (BimTree.Q (.node (.leaf B) (.leaf C)))ᴴ = (Eb B C)ᴴ := by
    change (((1 : Matrix B.bim.ι B.bim.ι ℂ) ⊗ₖ (1 : Matrix C.bim.ι C.bim.ι ℂ)) * (bc B C).E)ᴴ = _
    rw [Matrix.one_kronecker_one, Matrix.one_mul]
    rfl
  change (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ BimTree.Q (.node (.leaf B) (.leaf C))) *
    (bc A (BimTree.obj (.node (.leaf B) (.leaf C)))).E)ᴴ *ᵥ f = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hu,
    ← Matrix.mulVec_mulVec]
  rfl

/-- **The associator on the class of a vector of three letters** is the class of the reassociated vector. -/
theorem mat_associator_hom_mulVec (A B C : BimCat F) (f : (A.bim.ι × B.bim.ι) × C.bim.ι → ℂ) :
    mat (α_ A B C).hom *ᵥ ((Eb (A ⊗ B) C)ᴴ *ᵥ (((Eb A B)ᴴ ⊗ₖ (1 : Matrix C.bim.ι C.bim.ι ℂ)) *ᵥ f)) =
      (Eb A (B ⊗ C))ᴴ *ᵥ (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (Eb B C)ᴴ) *ᵥ
        fun x => f ((x.1, x.2.1), x.2.2)) := by
  have h := cmp_mulVec_Qadj (BimTree.Shift.assoc (.leaf A) (.leaf B) (.leaf C)) f
  rw [Qadj_assocLeft_mulVec, Qadj_assocRight_mulVec] at h
  refine h.trans (congrArg _ (congrArg _ ?_))
  ext x
  exact ofEquiv_mulVec_symm_apply _ f x

/-- The inverse of the associator on the class of a reassociated vector of three letters. -/
theorem mat_associator_inv_mulVec (A B C : BimCat F) (f : (A.bim.ι × B.bim.ι) × C.bim.ι → ℂ) :
    mat (α_ A B C).inv *ᵥ ((Eb A (B ⊗ C))ᴴ *ᵥ (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (Eb B C)ᴴ) *ᵥ
        fun x => f ((x.1, x.2.1), x.2.2))) =
      (Eb (A ⊗ B) C)ᴴ *ᵥ (((Eb A B)ᴴ ⊗ₖ (1 : Matrix C.bim.ι C.bim.ι ℂ)) *ᵥ f) := by
  have hinv : mat (α_ A B C).inv * mat (α_ A B C).hom = 1 := by
    rw [← mat_comp, Iso.hom_inv_id, mat_id]
  rw [← mat_associator_hom_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- **The crossing of a line takes the class of `η ⊗ v` to that of `U(v) ⊗ η`** (`lineCross_unit`). -/
theorem lineCross_mulVec_Eadj {a : K ≃⋆ₐ[ℂ] K} {P : BimCat F} (U : TwistIso a P P) (v : P.bim.ι → ℂ) :
    mat (lineCross U) *ᵥ ((Eb (lineObj F a) P)ᴴ *ᵥ fun x => unitVec F x.1 * v x.2) =
      (Eb P (lineObj F a))ᴴ *ᵥ fun x => (U.U *ᵥ v) x.1 * unitVec F x.2 :=
  lineCross_unit U v

/-- The matrix of a right whiskering times the adjoint tensor comparison is the adjoint comparison times `f ⊗ 1`. -/
theorem mat_whiskerRight_mul_Ebadj {M M' : BimCat F} (f : M ⟶ M') (Y : BimCat F) :
    mat (f ▷ Y) * (Eb M Y)ᴴ = (Eb M' Y)ᴴ * (mat f ⊗ₖ (1 : Matrix Y.bim.ι Y.bim.ι ℂ)) :=
  mat_tensorHom_mul_Ebadj f (𝟙 Y)

section Fiber

variable {X Y₁ Y₂ Z : Type} [Fintype X] [Fintype Y₁] [Fintype Y₂] [Fintype Z] [DecidableEq Z]

/-- Two products with an identity on the right agree when they agree on every fiber. -/
theorem kronOne_mulVec_of_fiber (A : Matrix X Y₁ ℂ) (B : Matrix X Y₂ ℂ) (g : Y₁ × Z → ℂ) (h : Y₂ × Z → ℂ)
    (hAB : ∀ z, A *ᵥ (fun w => g (w, z)) = B *ᵥ (fun w => h (w, z))) :
    (A ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ g = (B ⊗ₖ (1 : Matrix Z Z ℂ)) *ᵥ h := by
  ext ⟨y, z⟩
  rw [kronOne_mulVec_apply, kronOne_mulVec_apply, hAB z]

end Fiber

/-- The crossing of a line with a bimodule, on the classes of the vectors `η ⊗ f(·, z)` of a family. -/
theorem lineCross_kronOne_mulVec {a : K ≃⋆ₐ[ℂ] K} {P Q : BimCat F} (U : TwistIso a P P)
    (f : P.bim.ι × Q.bim.ι → ℂ) :
    (mat (lineCross U) ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ
        (((Eb (lineObj F a) P)ᴴ ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ
          fun x => unitVec F x.1.1 * f (x.1.2, x.2)) =
      ((Eb P (lineObj F a))ᴴ ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ
        fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ f) (x.1.1, x.2) * unitVec F x.1.2 := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  refine kronOne_mulVec_of_fiber _ _ _ _ fun z => ?_
  rw [← Matrix.mulVec_mulVec]
  refine (lineCross_mulVec_Eadj U fun p => f (p, z)).trans (congrArg _ ?_)
  ext w
  rw [kronOne_mulVec_apply]

/-- The product of a map from a line with the identity of a bimodule, on the classes of a family indexed by a
bimodule on the left. -/
theorem whisker_oneKron_mulVec {a : K ≃⋆ₐ[ℂ] K} {M P Q : BimCat F} (u : lineObj F a ⟶ M)
    (h : P.bim.ι × (Fin F.k × Q.bim.ι) → ℂ) :
    ((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ mat (u ▷ Q)) *ᵥ
        (((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (Eb (lineObj F a) Q)ᴴ) *ᵥ h) =
      ((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (Eb M Q)ᴴ) *ᵥ
        (((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (mat u ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ))) *ᵥ h) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, mat_whiskerRight_mul_Ebadj]

/-- **The value at the unit of a bend** (Section 43: the opened cup is inserted to the right of `L_g`, `L_g` is passed
through `F(Y)`, and `u` is applied on the middle leg), in the coordinates of the balanced products: the vector of the
cup in the Kronecker coordinates, with the twisted unitary on its first leg and the value of the map inserted between
its legs. -/
theorem mat_lineBend_unit {a : K ≃⋆ₐ[ℂ] K} {M P Q : BimCat F} (c : 𝟙_ (BimCat F) ⟶ P ⊗ Q) (U : TwistIso a P P)
    (u : lineObj F a ⟶ M) :
    mat (lineBend c (linePass U) u) *ᵥ unitVec F =
      (Eb P (M ⊗ Q))ᴴ *ᵥ (((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (Eb M Q)ᴴ) *ᵥ
        fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ (mat c *ᵥ unitVec F))) (x.1, x.2.2) *
          (mat u *ᵥ unitVec F) x.2.1) := by
  have hc₀ : mat c *ᵥ unitVec F = (Eb P Q)ᴴ *ᵥ (Eb P Q *ᵥ (mat c *ᵥ unitVec F)) := by
    rw [Matrix.mulVec_mulVec, Eb_iso, Matrix.one_mulVec]
  have e0 : mat (lineBend c (linePass U) u) *ᵥ unitVec F =
      mat (P ◁ (u ▷ Q)) *ᵥ (mat (α_ P (lineObj F a) Q).hom *ᵥ (mat ((linePass U).map ▷ Q) *ᵥ
        (mat (α_ (lineObj F a) P Q).inv *ᵥ (mat (lineObj F a ◁ c) *ᵥ
          (mat (ρ_ (lineObj F a)).inv *ᵥ unitVec F))))) := by
    simp only [lineBend, mat_comp, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have s2 : mat (lineObj F a ◁ c) *ᵥ ((Eb (lineObj F a) (𝟙_ (BimCat F)))ᴴ *ᵥ
      fun p => unitVec F p.1 * unitVec F p.2) =
      (Eb (lineObj F a) (P ⊗ Q))ᴴ *ᵥ (((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ (Eb P Q)ᴴ) *ᵥ
        fun x => unitVec F x.1 * (Eb P Q *ᵥ (mat c *ᵥ unitVec F)) x.2) := by
    rw [mat_whiskerLeft_mulVec_Eadj, kronecker_mulVec_prod, kronecker_mulVec_prod, Matrix.one_mulVec, ← hc₀]
  have s3 : mat (α_ (lineObj F a) P Q).inv *ᵥ ((Eb (lineObj F a) (P ⊗ Q))ᴴ *ᵥ
      (((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ (Eb P Q)ᴴ) *ᵥ
        fun x => unitVec F x.1 * (Eb P Q *ᵥ (mat c *ᵥ unitVec F)) x.2)) =
      (Eb (lineObj F a ⊗ P) Q)ᴴ *ᵥ (((Eb (lineObj F a) P)ᴴ ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ
        fun x => unitVec F x.1.1 * (Eb P Q *ᵥ (mat c *ᵥ unitVec F)) (x.1.2, x.2)) :=
    mat_associator_inv_mulVec (lineObj F a) P Q
      (fun x => unitVec F x.1.1 * (Eb P Q *ᵥ (mat c *ᵥ unitVec F)) (x.1.2, x.2))
  have s4 : mat ((linePass U).map ▷ Q) *ᵥ ((Eb (lineObj F a ⊗ P) Q)ᴴ *ᵥ
      (((Eb (lineObj F a) P)ᴴ ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ
        fun x => unitVec F x.1.1 * (Eb P Q *ᵥ (mat c *ᵥ unitVec F)) (x.1.2, x.2))) =
      (Eb (P ⊗ lineObj F a) Q)ᴴ *ᵥ (((Eb P (lineObj F a))ᴴ ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ
        fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ (mat c *ᵥ unitVec F))) (x.1.1, x.2) *
          unitVec F x.1.2) := by
    rw [mat_whiskerRight_mulVec_Eadj]
    exact congrArg _ (lineCross_kronOne_mulVec U _)
  have s5 : mat (α_ P (lineObj F a) Q).hom *ᵥ ((Eb (P ⊗ lineObj F a) Q)ᴴ *ᵥ
      (((Eb P (lineObj F a))ᴴ ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ
        fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ (mat c *ᵥ unitVec F))) (x.1.1, x.2) *
          unitVec F x.1.2)) =
      (Eb P (lineObj F a ⊗ Q))ᴴ *ᵥ (((1 : Matrix P.bim.ι P.bim.ι ℂ) ⊗ₖ (Eb (lineObj F a) Q)ᴴ) *ᵥ
        fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ (mat c *ᵥ unitVec F))) (x.1, x.2.2) *
          unitVec F x.2.1) :=
    mat_associator_hom_mulVec P (lineObj F a) Q
      (fun x => ((U.U ⊗ₖ (1 : Matrix Q.bim.ι Q.bim.ι ℂ)) *ᵥ (Eb P Q *ᵥ (mat c *ᵥ unitVec F))) (x.1.1, x.2) *
        unitVec F x.1.2)
  rw [e0, mat_rightUnitor_inv_mulVec, s2, s3, s4, s5, mat_whiskerLeft_mulVec_Eadj, whisker_oneKron_mulVec]
  congr 2
  ext ⟨y, m, z⟩
  rw [oneKron_mulVec_apply, kronOne_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

/-- The matrix of a composite on a vector: the second map on the first one's image. -/
theorem mat_comp_mulVec {M N Q : BimCat F} (f : M ⟶ N) (g : N ⟶ Q) (v : M.bim.ι → ℂ) :
    mat (f ≫ g) *ᵥ v = mat g *ᵥ (mat f *ᵥ v) := by
  rw [mat_comp, Matrix.mulVec_mulVec]

/-- A bend followed by maps of its legs into openings of words, read through the coherence of the words of letters
(the identifications of a letter with its word of one letter, and of products of words with their concatenations). -/
theorem bend_post_read {P M Q N B Rr B₁ M₁ Q₁ O₁ O₂ O₃ Or Of Oin Oout : BimCat F}
    (Xa : M ⊗ Q ⟶ N) (Qb : P ⟶ B) (Qr : N ⟶ Rr) (q₁ : P ⟶ B₁) (q₂ : M ⟶ M₁) (q₃ : Q ⟶ Q₁)
    (BAin : M₁ ⊗ Q₁ ⟶ Rr) (BAout : B₁ ⊗ Rr ⟶ B ⊗ Rr) (i₁ : B₁ ≅ O₁) (i₂ : M₁ ≅ O₂) (i₃ : Q₁ ≅ O₃)
    (ir : Rr ≅ Or) (iF : B ⊗ Rr ≅ Of) (Tin : O₂ ⊗ O₃ ≅ Oin) (Tout : O₁ ⊗ Or ≅ Oout) (wHin : Oin ⟶ Or)
    (wHout : Oout ⟶ Of) (hXa : Xa ≫ Qr = (q₂ ⊗ₘ q₃) ≫ BAin) (hQb : Qb ⊗ₘ Qr = (q₁ ⊗ₘ Qr) ≫ BAout)
    (hin : BAin ≫ ir.hom = (i₂.hom ⊗ₘ i₃.hom) ≫ Tin.hom ≫ wHin)
    (hout : BAout ≫ iF.hom = (i₁.hom ⊗ₘ ir.hom) ≫ Tout.hom ≫ wHout) :
    (P ◁ Xa) ≫ (Qb ⊗ₘ Qr) ≫ iF.hom =
      ((q₁ ≫ i₁.hom) ⊗ₘ (((q₂ ≫ i₂.hom) ⊗ₘ (q₃ ≫ i₃.hom)) ≫ Tin.hom ≫ wHin)) ≫ Tout.hom ≫ wHout := by
  rw [hQb, Category.assoc, hout, ← Category.assoc (P ◁ Xa), MonoidalCategory.whiskerLeft_comp_tensorHom, hXa,
    ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, hin,
    ← Category.assoc (q₂ ⊗ₘ q₃), MonoidalCategory.tensorHom_comp_tensorHom]

/-- **The bend of a map into a realized word, for the reading of words**: the bend of the line, then the unit of the
letter `!b` and the comparison of the word `T !b` with the product of `T` and `!b`. -/
theorem bendWord_functor {L : Type} {read : L → BimCat F}
    {act : SymPlGH.Evaluation.Odd.Structure.ActualClass (ReadWords.dagger read (bimMonoidalDagger (F := F)))}
    {D : ChainData (ReadWords.dagger read (bimMonoidalDagger (F := F))) act}
    (Tl : SymPlGH.Decision.Spaces.Pair.TwistLines D (ReadWords.functor read)) (b : Bool) {g : Tl.Gl}
    {a : List Bool} (u : lineObj F (Tl.aut g) ⟶ (ReadWords.functor read).obj (D.wordObj a)) :
    Tl.bendWord b u = lineBend (SymPlGH.Decision.Spaces.Pair.TwistLines.realCup D (ReadWords.functor read) b)
      (linePass (Tl.twist g b)) u ≫ (SymPlGH.Decision.Spaces.Words.real read (D.letter b) ◁
        ((SymPlGH.Decision.Spaces.Words.real read (D.wordObj a) ◁
          (ρ_ (SymPlGH.Decision.Spaces.Words.real read (D.letter (!b)))).inv) ≫ (D.appendInv a [!b]).hom)) := by
  unfold SymPlGH.Decision.Spaces.Pair.TwistLines.bendWord
  change lineBend _ _ u ≫ (SymPlGH.Decision.Spaces.Words.real read (D.letter b) ◁ (𝟙 _ ≫
    ((SymPlGH.Decision.Spaces.Words.real read (D.wordObj a) ◁
      (ρ_ (SymPlGH.Decision.Spaces.Words.real read (D.letter (!b)))).inv) ≫ (D.appendInv a [!b]).hom))) ≫
      𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  rfl

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- A map from a bimodule into an opened carrier, in the coordinates of the opening. -/
abbrev openedInto {M : BimCat (cornerRefFrobenius hV)} (D : OpenedCarrierData laws std hV hp) (A : M ⟶ D.letter) :
    Matrix (Fin r × D.Y) M.bim.ι ℂ :=
  BimCat.mat A

/-- **The comparison of the openings on a balanced class**: the multiplication map of the openings on the opened vector
of the Kronecker product. -/
theorem W_tensorIso_mulVec_Eb (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) (G : (Fin r × D₁.Y) × (Fin r × D₂.Y) → ℂ) :
    (tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ (openedInto (tensor D₁ D₂ c₃ hc passMul pass)
        (tensorIso D₁ D₂ c₃ hc passMul pass).hom *ᵥ ((BimCat.Eb D₁.letter D₂.letter)ᴴ *ᵥ G)) =
      jMat D₁ D₂ *ᵥ ((D₁.W ⊗ₖ D₂.W) *ᵥ G) := by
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
  have hmat : openedInto (tensor D₁ D₂ c₃ hc passMul pass) (tensorIso D₁ D₂ c₃ hc passMul pass).hom *
      (BimCat.Eb D₁.letter D₂.letter)ᴴ = tensorMapB D₁ D₂ c₃ hc passMul pass := by
    change tensorMapB D₁ D₂ c₃ hc passMul pass * BimCat.Eb D₁.letter D₂.letter * (BimCat.Eb D₁.letter D₂.letter)ᴴ = _
    rw [Matrix.mul_assoc, BimCat.Eb_range, hP]
  have hT : openedInto (tensor D₁ D₂ c₃ hc passMul pass) (tensorIso D₁ D₂ c₃ hc passMul pass).hom *ᵥ
      ((BimCat.Eb D₁.letter D₂.letter)ᴴ *ᵥ G) = tensorMap D₁ D₂ *ᵥ G :=
    (Matrix.mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ G) hmat)
  refine (congrArg _ hT).trans ?_
  change (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *ᵥ (tensorMap D₁ D₂ *ᵥ G) = _
  rw [Matrix.mulVec_mulVec, hW, ← Matrix.mulVec_mulVec]

/-- **A flat vector through the multiplication map of the openings and a permutation of the carriers**, read through
renumberings: the multiplication map on the renumbered carriers. -/
theorem kron_perm_jMat_mulVec_apply_flat {Z₁ Z₂ Zx T : Type} [Fintype Z₁] [DecidableEq Z₁] [Fintype Z₂]
    [DecidableEq Z₂] [Fintype T] [DecidableEq T] (e₁ : Z₁ ≃ D₁.Y) (e₂ : Z₂ ≃ D₂.Y) (ex : Zx ≃ T)
    (E : Zx ≃ Z₁ × Z₂) (G : Matrix T (D₁.Y × D₂.Y) ℂ)
    (hG : ∀ z q, G (ex z) q = if (e₁ (E z).1, e₂ (E z).2) = q then 1 else 0)
    (f : (X × D₁.Y) × (X × D₂.Y) → ℂ) (p : X) (z : Zx) :
    (((1 : Matrix X X ℂ) ⊗ₖ G) *ᵥ (jMat D₁ D₂ *ᵥ f)) (p, ex z) =
      ∑ q, Record.jt (refRegAlgebra laws) (D₁.recPass.reindex e₁) Z₂ (p, E z) q *
        f ((q.1.1, e₁ q.1.2), (q.2.1, e₂ q.2.2)) := by
  have h : (((1 : Matrix X X ℂ) ⊗ₖ G) *ᵥ (jMat D₁ D₂ *ᵥ f)) (p, ex z) =
      (jMat D₁ D₂ *ᵥ f) (p, (e₁ (E z).1, e₂ (E z).2)) := by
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

end SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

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
  {B : Fine.FrameBank (sort := sort) (Y := Y) P} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {S : SlotPlacementData D F (Rp := Rp)} (m : PlacementMatch S B)

section FlatKron

variable {X₁ X₂ X₃ Z₁ Z₂ Z₃ : Type} [Fintype Z₁] [Fintype Z₂] [Fintype Z₃]

/-- A Kronecker product on a vector of the product, read on the first coordinate. -/
theorem kron_mulVec_apply_split (A : Matrix X₁ Z₁ ℂ) (B : Matrix X₂ Z₂ ℂ) (G : Z₁ × Z₂ → ℂ) (x : X₁) (z : X₂) :
    ((A ⊗ₖ B) *ᵥ G) (x, z) = ∑ q, A x q * (B *ᵥ fun w => G (q, w)) z := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A Kronecker product of three matrices on a vector of two legs with a vector inserted between them. -/
theorem kron3_mulVec_insert_apply (A : Matrix X₁ Z₁ ℂ) (B : Matrix X₂ Z₂ ℂ) (C : Matrix X₃ Z₃ ℂ)
    (H : Z₁ × Z₃ → ℂ) (v : Z₂ → ℂ) (x₁ : X₁) (x₂ : X₂) (x₃ : X₃) :
    ((A ⊗ₖ (B ⊗ₖ C)) *ᵥ fun x => H (x.1, x.2.2) * v x.2.1) (x₁, (x₂, x₃)) =
      ((A ⊗ₖ C) *ᵥ H) (x₁, x₃) * (B *ᵥ v) x₂ := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

/-- A state inserted between the two legs of a member state, opened. -/
theorem kron_insert_mul_apply {I₁ J₁ I₂ J₂ I₃ J₃ K : Type} [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [Fintype J₃]
    [DecidableEq J₃] (A : Matrix I₁ J₁ ℂ) (B : Matrix I₂ J₂ ℂ) (C : Matrix I₃ J₃ ℂ) (z : Matrix (J₁ × J₃) K ℂ)
    (z' : Matrix J₂ Unit ℂ) (i : I₁) (j : I₂) (l : I₃) (k : K) :
    ((A ⊗ₖ (B ⊗ₖ C)) * (((1 : Matrix J₁ J₁ ℂ) ⊗ₖ (z' ⊗ₖ (1 : Matrix J₃ J₃ ℂ))) *
      (((1 : Matrix J₁ J₁ ℂ) ⊗ₖ (1 : Matrix J₃ J₃ ℂ).submatrix (Equiv.punitProd J₃) id) * z))) (i, (j, l)) k =
      ((A ⊗ₖ C) * z) (i, l) k * (B * z') j () := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.submatrix_apply, id,
    Matrix.one_apply, Equiv.punitProd_apply, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_unique]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, x]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end FlatKron

section StateInsert

/-- **The empty word inserted on the left of a shape is a member.** -/
theorem shapeMem_unitLeft (s : Shape D.letters) :
    S.ShapeMem sort s (.prod (.word []) s)
      ((1 : Matrix (PIdx F sort s) (PIdx F sort s) ℂ).submatrix (Equiv.punitProd (PIdx F sort s)) id) := by
  right
  have h := Fine.bank_emptyOutputLeft (shores (S.shapeWord sort (.word []))) (currents (S.shapeWord sort (.word [])))
    (S.shapeChart_wire sort s)
  have r := Rp.currentCodeMapBank_recastCuts (u' := shores (S.shapeWord sort s))
    (v' := shores (S.shapeWord sort (.prod (.word []) s))) (p' := currents (S.shapeWord sort s))
    (q' := currents (S.shapeWord sort (.prod (.word []) s))) (A' := S.shapeChart sort s)
    (B' := S.shapeChart sort (.prod (.word []) s)) h rfl rfl rfl (shores_tensor _ _).symm rfl
    (currents_tensor _ _).symm (Equiv.refl _) (Equiv.refl _) rfl rfl
  exact ResiduePalette.scaledMem_of_mem r

/-- **A realized state inserted between the two legs of a realized state is a realized state** (Theorem 43.4: states are
inserted in arbitrary gaps). -/
theorem stateMem_insert {a c t : Shape D.letters} {G : Matrix (RIdx (.prod a c)) (WordIdx D.letterDim []) ℂ}
    {v : Matrix (RIdx t) (WordIdx D.letterDim []) ℂ} (hG : S.StateMem sort R (.prod a c) G)
    (hv : S.StateMem sort R t v) :
    S.StateMem sort R (.prod a (.prod t c)) (Matrix.of fun q c' => G (q.1, q.2.2) c' * v q.2.1 c') := by
  obtain ⟨z, hz, rfl⟩ := hG
  obtain ⟨z', hz', rfl⟩ := hv
  refine ⟨((1 : Matrix (PIdx F sort a) (PIdx F sort a) ℂ) ⊗ₖ (z' ⊗ₖ (1 : Matrix (PIdx F sort c) (PIdx F sort c) ℂ))) *
    (((1 : Matrix (PIdx F sort a) (PIdx F sort a) ℂ) ⊗ₖ
      (1 : Matrix (PIdx F sort c) (PIdx F sort c) ℂ).submatrix (Equiv.punitProd (PIdx F sort c)) id) * z), ?_, ?_⟩
  · exact S.shapeMem_comp sort (S.shapeMem_comp sort hz (S.shapeMem_kron sort (S.shapeMem_one sort a)
      (shapeMem_unitLeft c))) (S.shapeMem_kron sort (S.shapeMem_one sort a)
        (S.shapeMem_kron sort hz' (S.shapeMem_one sort c)))
  · refine Matrix.ext fun q k => ?_
    exact kron_insert_mul_apply (openR sort R a) (openR sort R t) (openR sort R c) z z' q.1 q.2.1 q.2.2 k

end StateInsert

section OpenedBend

/-- **Maps into the openings of two words, then the comparison of the openings, on a balanced class**: the
multiplication map of the openings on the opened vector of the Kronecker product. -/
theorem W_tensorHom_wordTensorIso_mulVec {u v : Word Lt} {X₁ X₂ : BimCat (Fine.cornerRefFrobenius hV)}
    (A₁ : X₁ ⟶ Fine.wordOpen R hV hp P pass u) (A₂ : X₂ ⟶ Fine.wordOpen R hV hp P pass v)
    (G : X₁.bim.ι × X₂.bim.ι → ℂ) :
    (Fine.wordData R hV hp P pass (.tensor u v)).W *ᵥ
        (Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (.tensor u v))
          ((A₁ ⊗ₘ A₂) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom) *ᵥ ((BimCat.Eb X₁ X₂)ᴴ *ᵥ G)) =
      Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) *ᵥ
        ((((Fine.wordData R hV hp P pass u).W *
            Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₁) ⊗ₖ
          ((Fine.wordData R hV hp P pass v).W *
            Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₂)) *ᵥ G) := by
  have h1 : Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (.tensor u v))
      ((A₁ ⊗ₘ A₂) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom) *ᵥ ((BimCat.Eb X₁ X₂)ᴴ *ᵥ G) =
      Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (.tensor u v))
        (Fine.wordTensorIso R hV hp P pass u v).hom *ᵥ
        ((BimCat.Eb (Fine.wordOpen R hV hp P pass u) (Fine.wordOpen R hV hp P pass v))ᴴ *ᵥ
          ((Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₁ ⊗ₖ
            Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₂) *ᵥ G)) :=
    (Matrix.mulVec_mulVec _ _ _).symm.trans (congrArg _ (BimCat.mat_tensorHom_mulVec_Eadj A₁ A₂ G))
  refine (congrArg _ h1).trans ((Fine.OpenedCarrierData.W_tensorIso_mulVec_Eb (Fine.wordData R hV hp P pass u)
    (Fine.wordData R hV hp P pass v) (F.compPass ((Fine.wordCar P u).tensor (Fine.wordCar P v)) sort R.ι)
    (CodeFamily.compPass_tensor R _ _) (R.compPass_mul' _) (pass (.tensor u v)) _).trans ?_)
  exact congrArg _ ((Matrix.mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ G) (Matrix.mul_kronecker_mul _ _ _ _).symm))

/-- **The opening of a natural map of word carriers on a vector**, in the coordinates `W`: `1 ⊗ g`. -/
theorem W_wordHom_mulVec (h_vv : V * Vᴴ = 1) {x y : Word Lt} {g : Matrix (Fine.wordTy Y y) (Fine.wordTy Y x) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P x) (Fine.wordCar P y) g)
    (z : Fin r × (Fine.wordData R hV hp P pass x).Y → ℂ) :
    (Fine.wordData R hV hp P pass y).W *ᵥ
        (Fine.OpenedCarrierData.openedMat (Fine.wordHom R hV hp P pass hg) *ᵥ z) =
      ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ g) *ᵥ ((Fine.wordData R hV hp P pass x).W *ᵥ z) := by
  have e : (Fine.wordData R hV hp P pass y).W * Fine.OpenedCarrierData.openedMat (Fine.wordHom R hV hp P pass hg) *
      (Fine.wordData R hV hp P pass x).Wᴴ * (Fine.wordData R hV hp P pass x).W =
      (Fine.wordData R hV hp P pass y).W * Fine.OpenedCarrierData.openedMat (Fine.wordHom R hV hp P pass hg) := by
    rw [Matrix.mul_assoc _ (Fine.wordData R hV hp P pass x).Wᴴ, Fine.OpenedCarrierData.W_iso, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, ← e, ← Matrix.mulVec_mulVec, W_wordHom_Wadj h_vv hg]
  rfl

/-- **The value at the unit of a bend followed by maps of its legs into the openings of two words and the opening of
a natural map**, in the coordinates `W`: the multiplication map of the openings on the opened vector of the cup, with
the twisted unitary on its first leg and the value of the map inserted between its legs (`mat_lineBend_unit`). -/
theorem W_openedVec_bend (h_vv : V * Vᴴ = 1) {u v w : Word Lt} {a : Fine.cornerAlg hV ≃⋆ₐ[ℂ] Fine.cornerAlg hV}
    {Mo Po Qo : BimCat (Fine.cornerRefFrobenius hV)} (c : 𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶ Po ⊗ Qo)
    (U : BimCat.TwistIso a Po Po) (uu : BimCat.lineObj (Fine.cornerRefFrobenius hV) a ⟶ Mo)
    (A₁ : Po ⟶ Fine.wordOpen R hV hp P pass u) (A₂ : Mo ⊗ Qo ⟶ Fine.wordOpen R hV hp P pass v)
    {g : Matrix (Fine.wordTy Y w) (Fine.wordTy Y (.tensor u v)) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P (.tensor u v)) (Fine.wordCar P w) g) :
    (Fine.wordData R hV hp P pass w).W *ᵥ openedVec w (BimCat.lineBend c (BimCat.linePass U) uu ≫
        ((A₁ ⊗ₘ A₂) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom ≫ Fine.wordHom R hV hp P pass hg)) =
      ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ g) *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) *ᵥ
          ((((Fine.wordData R hV hp P pass u).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₁) ⊗ₖ
            ((Fine.wordData R hV hp P pass v).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₂)) *ᵥ
            (((1 : Matrix Po.bim.ι Po.bim.ι ℂ) ⊗ₖ (BimCat.Eb Mo Qo)ᴴ) *ᵥ
              fun x => ((U.U ⊗ₖ (1 : Matrix Qo.bim.ι Qo.bim.ι ℂ)) *ᵥ
                (BimCat.Eb Po Qo *ᵥ (BimCat.mat c *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)))) (x.1, x.2.2) *
                (BimCat.mat uu *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)) x.2.1))) := by
  have h1 : openedVec w (BimCat.lineBend c (BimCat.linePass U) uu ≫
      ((A₁ ⊗ₘ A₂) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom ≫ Fine.wordHom R hV hp P pass hg)) =
      Fine.OpenedCarrierData.openedMat (Fine.wordHom R hV hp P pass hg) *ᵥ
        (Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (.tensor u v))
          ((A₁ ⊗ₘ A₂) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom) *ᵥ
          ((BimCat.Eb Po (Mo ⊗ Qo))ᴴ *ᵥ (((1 : Matrix Po.bim.ι Po.bim.ι ℂ) ⊗ₖ (BimCat.Eb Mo Qo)ᴴ) *ᵥ
            fun x => ((U.U ⊗ₖ (1 : Matrix Qo.bim.ι Qo.bim.ι ℂ)) *ᵥ
              (BimCat.Eb Po Qo *ᵥ (BimCat.mat c *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)))) (x.1, x.2.2) *
              (BimCat.mat uu *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)) x.2.1))) :=
    (BimCat.mat_comp_mulVec _ _ _).trans ((congrArg _ (BimCat.mat_lineBend_unit c U uu)).trans
      ((congrArg (fun f => BimCat.mat f *ᵥ _) (Category.assoc _ _ _).symm).trans (BimCat.mat_comp_mulVec _ _ _)))
  exact (congrArg _ h1).trans ((W_wordHom_mulVec h_vv hg _).trans
    (congrArg _ (W_tensorHom_wordTensorIso_mulVec A₁ A₂ _)))

/-- **Maps into the openings of two words, the comparison of the openings and the opening of a natural map, on a
balanced class**, in the coordinates `W`: `1 ⊗ g` after the multiplication map of the openings on the opened vector. -/
theorem W_comp_tensorHom_mulVec (h_vv : V * Vᴴ = 1) {u v w : Word Lt} {X₂ X₃ : BimCat (Fine.cornerRefFrobenius hV)}
    (A₂ : X₂ ⟶ Fine.wordOpen R hV hp P pass u) (A₃ : X₃ ⟶ Fine.wordOpen R hV hp P pass v)
    {g : Matrix (Fine.wordTy Y w) (Fine.wordTy Y (.tensor u v)) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P (.tensor u v)) (Fine.wordCar P w) g) (φ : X₂.bim.ι × X₃.bim.ι → ℂ) :
    ((Fine.wordData R hV hp P pass w).W * Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass w)
        ((A₂ ⊗ₘ A₃) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom ≫ Fine.wordHom R hV hp P pass hg)) *ᵥ
        ((BimCat.Eb X₂ X₃)ᴴ *ᵥ φ) =
      ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ g) *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) *ᵥ
          ((((Fine.wordData R hV hp P pass u).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₂) ⊗ₖ
            ((Fine.wordData R hV hp P pass v).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₃)) *ᵥ φ)) := by
  have h1 : Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass w)
      ((A₂ ⊗ₘ A₃) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom ≫ Fine.wordHom R hV hp P pass hg) *ᵥ
        ((BimCat.Eb X₂ X₃)ᴴ *ᵥ φ) =
      Fine.OpenedCarrierData.openedMat (Fine.wordHom R hV hp P pass hg) *ᵥ
        (Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (.tensor u v))
          ((A₂ ⊗ₘ A₃) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom) *ᵥ ((BimCat.Eb X₂ X₃)ᴴ *ᵥ φ)) :=
    (congrArg (fun f => BimCat.mat f *ᵥ _) (Category.assoc _ _ _).symm).trans (BimCat.mat_comp_mulVec _ _ _)
  exact (Matrix.mulVec_mulVec _ _ _).symm.trans ((congrArg _ h1).trans ((W_wordHom_mulVec h_vv hg _).trans
    (congrArg _ (W_tensorHom_wordTensorIso_mulVec A₂ A₃ φ))))

end OpenedBend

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

section BendWord

/-- **A letter beside a word is the word of that one letter beside the word**, through the coherence of the words of
letters. -/
theorem qletter_tensor_baseAppend (b : Bool) (w : List Bool) {N : BimCat (Fine.cornerRefFrobenius hV)}
    (Z : N ⟶ Words.real (Fine.letterRead R hV hp P pass) (m.word (recWord recLetter w))) :
    Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ Z =
      (((ρ_ _).inv ≫ Qw m recLetter hletter (h₀ := h₀) [b]) ⊗ₘ Z) ≫ baseAppend m recLetter [b] w := by
  have hq : Qw m recLetter hletter (h₀ := h₀) [b] = Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ 𝟙 _ := by
    rw [Qw_cons, Qw_nil]
    rfl
  rw [hq]
  change _ = ((((ρ_ _).inv ≫ (Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ 𝟙 _)) ⊗ₘ Z) ≫ (α_ _ _ _).hom ≫
    (_ ◁ (λ_ _).hom))
  monoidal

/-- The base reading of the comparison of the word `T !b` with the product of `T` and `!b`, after the unit of `!b`. -/
theorem appendInv_Qw_unit (w : List Bool) (b : Bool) :
    ((Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).wordObj w) ◁
      (ρ_ (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)
        ((Dc.ext rl h₀).letter b))).inv) ≫ ((Dc.ext rl h₀).appendInv w [b]).hom) ≫
      Qw m recLetter hletter (w ++ [b]) =
    (Qw m recLetter hletter w ⊗ₘ ((ρ_ _).inv ≫ Qw m recLetter hletter [b])) ≫ baseAppend m recLetter w [b] :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (appendInv_Qw m recLetter hletter w [b])).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ baseAppend m recLetter w [b]) (MonoidalCategory.whiskerLeft_comp_tensorHom _ _ _))))

/-- **An expression bent at a letter, read on the openings of its base word**: the bend of the line, then the maps of
the three legs into the openings of the words of one letter and of the word of the expression, the comparisons of
the openings and the coherence of the words of letters. -/
theorem exprBase_bend (b : Bool) {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    exprBase m Tl recLetter hletter (.bend b e) ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (b :: (e.wd ++ [!b]))))).hom =
      BimCat.lineBend (Pair.TwistLines.realCup (Dc.ext rl h₀)
          (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)) b)
          (BimCat.linePass (Tl.twist g b)) e.ev ≫
        (((((ρ_ _).inv ≫ Qw m recLetter hletter [b]) ≫
            (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [b]))).hom) ⊗ₘ
          (((Qw m recLetter hletter e.wd ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e.wd))).hom) ⊗ₘ
            (((ρ_ _).inv ≫ Qw m recLetter hletter [!b]) ≫
              (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [!b]))).hom)) ≫
            (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter e.wd))
              (m.word (recWord recLetter [!b]))).hom ≫
            Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter e.wd [!b]))) ≫
        (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter [b]))
          (m.word (recWord recLetter (e.wd ++ [!b])))).hom ≫
        Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter [b] (e.wd ++ [!b]))) := by
  have hev : (Pair.LineExpr.bend b e).ev = Tl.bendWord b e.ev := rfl
  have hexpr : exprBase m Tl recLetter hletter (.bend b e) =
      BimCat.lineBend (Pair.TwistLines.realCup (Dc.ext rl h₀)
          (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)) b)
          (BimCat.linePass (Tl.twist g b)) e.ev ≫
        ((Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b) ◁
          ((Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).wordObj e.wd) ◁
            (ρ_ (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)
              ((Dc.ext rl h₀).letter (!b)))).inv) ≫ ((Dc.ext rl h₀).appendInv e.wd [!b]).hom)) ≫
        (Qletter m recLetter hletter b ⊗ₘ Qw m recLetter hletter (e.wd ++ [!b]))) :=
    (exprBase_eq m Tl recLetter hletter _).trans
      ((congrArg (· ≫ Qw m recLetter hletter (b :: (e.wd ++ [!b])))
        (hev.trans (BimCat.bendWord_functor Tl b e.ev))).trans
        ((Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ _ ≫ t) (Qw_cons m recLetter hletter b _))))
  have hin := (Fine.wordTransport_eq_iff _ _).mp
    (wordTransport_baseAppend (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) m recLetter e.wd [!b])
  have hout := (Fine.wordTransport_eq_iff _ _).mp
    (wordTransport_baseAppend (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) m recLetter [b] (e.wd ++ [!b]))
  refine (congrArg (· ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (b :: (e.wd ++ [!b]))))).hom)
    hexpr).trans ((Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans ?_)))
  exact BimCat.bend_post_read
    ((Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).wordObj e.wd) ◁
      (ρ_ (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)
        ((Dc.ext rl h₀).letter (!b)))).inv) ≫ ((Dc.ext rl h₀).appendInv e.wd [!b]).hom)
    (Qletter m recLetter hletter (h₀ := h₀) b) (Qw m recLetter hletter (h₀ := h₀) (e.wd ++ [!b]))
    ((ρ_ _).inv ≫ Qw m recLetter hletter (h₀ := h₀) [b]) (Qw m recLetter hletter (h₀ := h₀) e.wd)
    ((ρ_ _).inv ≫ Qw m recLetter hletter (h₀ := h₀) [!b]) (baseAppend m recLetter e.wd [!b])
    (baseAppend m recLetter [b] (e.wd ++ [!b])) (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [b])))
    (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e.wd)))
    (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [!b])))
    (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (e.wd ++ [!b]))))
    (Fine.wordIso R hV hp P pass (m.word (recWord recLetter (b :: (e.wd ++ [!b])))))
    (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter e.wd)) (m.word (recWord recLetter [!b])))
    (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter [b])) (m.word (recWord recLetter (e.wd ++ [!b]))))
    (Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter e.wd [!b]))
    (Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter [b] (e.wd ++ [!b])))
    (appendInv_Qw_unit m recLetter hletter e.wd (!b))
    (qletter_tensor_baseAppend m recLetter hletter b (e.wd ++ [!b]) _)
    (hin.trans (Category.assoc _ _ _)) (hout.trans (Category.assoc _ _ _))

/-- **A flat vector through the multiplication map of the openings and the reassociation of the letters**, in the
coordinates of the record: the multiplication map of the record, at the split of the coordinates. -/
theorem appendJoin_apply_flat (w₁ w₂ : List Bool)
    (H : (Fin D.rdim × (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).Y) ×
      (Fin D.rdim × (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))).Y) → ℂ) (p : Fin D.rdim)
    (y : WordIdx D.letterDim (recWord recLetter (w₁ ++ w₂))) :
    (((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ appendMat m recLetter w₁ w₂) *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁)))
          (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))) *ᵥ H))
        (p, lettersEquiv m.letter m.coord (recWord recLetter (w₁ ++ w₂)) y) =
      ∑ q, jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter w₁)))
          (WordIdx D.letterDim (recWord recLetter w₂)) (p, chainAppendEquiv recLetter w₁ w₂ y) q *
        H ((q.1.1, lettersEquiv m.letter m.coord (recWord recLetter w₁) q.1.2),
          (q.2.1, lettersEquiv m.letter m.coord (recWord recLetter w₂) q.2.2)) :=
  Fine.OpenedCarrierData.kron_perm_jMat_mulVec_apply_flat _ _ _ _ _ _ _ (appendMat_lettersEquiv m recLetter w₁ w₂)
    H p y

/-- **The inner join of a bend, read on the coordinates of the record**: a map on the first leg beside the opened
join of the two other legs is the multiplication map of the record on the inner legs. -/
theorem bendInner_apply (h_vv : V * Vᴴ = 1) (w₁ w₂ : List Bool) {Z : Type} [Fintype Z]
    {X₀ X₂ X₃ : BimCat (Fine.cornerRefFrobenius hV)} (Wb : Matrix Z X₀.bim.ι ℂ)
    (A₂ : X₂ ⟶ Fine.wordOpen R hV hp P pass (m.word (recWord recLetter w₁)))
    (A₃ : X₃ ⟶ Fine.wordOpen R hV hp P pass (m.word (recWord recLetter w₂)))
    (Fv : X₀.bim.ι × (X₂.bim.ι × X₃.bim.ι) → ℂ) (z : Z) (d : Fin D.rdim)
    (y : WordIdx D.letterDim (recWord recLetter (w₁ ++ w₂))) :
    ((Wb ⊗ₖ ((Fine.wordData R hV hp P pass (m.word (recWord recLetter (w₁ ++ w₂)))).W *
        Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter (w₁ ++ w₂))))
          ((A₂ ⊗ₘ A₃) ≫ (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter w₁))
            (m.word (recWord recLetter w₂))).hom ≫
            Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter w₁ w₂)))) *ᵥ
        (((1 : Matrix X₀.bim.ι X₀.bim.ι ℂ) ⊗ₖ (BimCat.Eb X₂ X₃)ᴴ) *ᵥ Fv))
        (z, (d, lettersEquiv m.letter m.coord (recWord recLetter (w₁ ++ w₂)) y)) =
      ∑ q, jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter w₁)))
          (WordIdx D.letterDim (recWord recLetter w₂)) (d, chainAppendEquiv recLetter w₁ w₂ y) q *
        ((Wb ⊗ₖ (((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).W *
            Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))) A₂) ⊗ₖ
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))).W *
            Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))) A₃))) *ᵥ
          Fv) (z, ((q.1.1, lettersEquiv m.letter m.coord (recWord recLetter w₁) q.1.2),
            (q.2.1, lettersEquiv m.letter m.coord (recWord recLetter w₂) q.2.2))) := by
  have hT : ∀ p', (((Fine.wordData R hV hp P pass (m.word (recWord recLetter (w₁ ++ w₂)))).W *
      Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter (w₁ ++ w₂))))
        ((A₂ ⊗ₘ A₃) ≫ (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter w₁))
          (m.word (recWord recLetter w₂))).hom ≫
          Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter w₁ w₂))) *ᵥ
      fun w => (((1 : Matrix X₀.bim.ι X₀.bim.ι ℂ) ⊗ₖ (BimCat.Eb X₂ X₃)ᴴ) *ᵥ Fv) (p', w))
      (d, lettersEquiv m.letter m.coord (recWord recLetter (w₁ ++ w₂)) y) =
      ∑ q, jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter w₁)))
          (WordIdx D.letterDim (recWord recLetter w₂)) (d, chainAppendEquiv recLetter w₁ w₂ y) q *
        ((((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))).W *
            Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₁))) A₂) ⊗ₖ
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))).W *
            Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter w₂))) A₃)) *ᵥ
          fun w => Fv (p', w)) ((q.1.1, lettersEquiv m.letter m.coord (recWord recLetter w₁) q.1.2),
            (q.2.1, lettersEquiv m.letter m.coord (recWord recLetter w₂) q.2.2)) := by
    intro p'
    have hfib : (fun w => (((1 : Matrix X₀.bim.ι X₀.bim.ι ℂ) ⊗ₖ (BimCat.Eb X₂ X₃)ᴴ) *ᵥ Fv) (p', w)) =
        (BimCat.Eb X₂ X₃)ᴴ *ᵥ fun w => Fv (p', w) :=
      funext fun w => BimCat.oneKron_mulVec_apply _ _ _ _
    refine (congrArg (fun φ => (((Fine.wordData R hV hp P pass (m.word (recWord recLetter (w₁ ++ w₂)))).W *
      Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter (w₁ ++ w₂))))
        ((A₂ ⊗ₘ A₃) ≫ (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter w₁))
          (m.word (recWord recLetter w₂))).hom ≫
          Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter w₁ w₂))) *ᵥ φ)
      (d, lettersEquiv m.letter m.coord (recWord recLetter (w₁ ++ w₂)) y)) hfib).trans ?_
    exact (congrFun (W_comp_tensorHom_mulVec h_vv A₂ A₃ (appendMat_hom (P := P) m recLetter w₁ w₂) _) _).trans
      (appendJoin_apply_flat m recLetter w₁ w₂ _ d y)
  refine (kron_mulVec_apply_split _ _ _ _ _).trans ?_
  refine (Finset.sum_congr rfl fun p' _ => congrArg (Wb z p' * ·) (hT p')).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [kron_mulVec_apply_split, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p' _ => by ring

end BendWord

section BendRecord

/-- **The twisted cup of a letter, flat in the openings of its two words of one letter** (Section 43: the opened cup
is inserted to the right of `L_g`, and `L_g` is passed through `F(Y)`): the realized cup of the letter with the
twisted unitary of the line of `g` on its first leg, read on the openings of the words `b` and `!b`. -/
def flatCup (b : Bool) (g : Tl.Gl) :
    (Fin D.rdim × (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).Y) ×
      (Fin D.rdim × (Fine.wordData R hV hp P pass (m.word (recWord recLetter [!b]))).Y) → ℂ :=
  (((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).W *
      Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
        (((ρ_ _).inv ≫ Qw m recLetter hletter (h₀ := h₀) [b]) ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [b]))).hom)) ⊗ₖ
    ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [!b]))).W *
      Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [!b])))
        (((ρ_ _).inv ≫ Qw m recLetter hletter (h₀ := h₀) [!b]) ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [!b]))).hom))) *ᵥ
    (((Tl.twist g b).U ⊗ₖ
      (1 : Matrix (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)
        ((Dc.ext rl h₀).letter (!b))).bim.ι (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)
          ((Dc.ext rl h₀).letter (!b))).bim.ι ℂ)) *ᵥ (BimCat.Eb _ _ *ᵥ
      (BimCat.mat (Pair.TwistLines.realCup (Dc.ext rl h₀)
        (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)) b) *ᵥ
        BimCat.unitVec (Fine.cornerRefFrobenius hV))))

/-- **The twisted cup of a letter in the coordinates of the record**, on the two words of one letter. -/
def twistedCupRec (b : Bool) (g : Tl.Gl) :
    Matrix ((D.Reg × WordIdx D.letterDim (recWord recLetter [b])) ×
      (D.Reg × WordIdx D.letterDim (recWord recLetter [!b]))) (WordIdx D.letterDim []) ℂ :=
  Matrix.of fun q _ => flatCup m Tl recLetter hletter b g
    ((q.1.1, lettersEquiv m.letter m.coord (recWord recLetter [b]) q.1.2),
      (q.2.1, lettersEquiv m.letter m.coord (recWord recLetter [!b]) q.2.2))

/-- The value at the unit of an expression, as its map read through the isometry of its word into the opening. -/
theorem W_openedInto_exprBase {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e.wd))).W *
        Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter e.wd)))
          (Qw m recLetter hletter e.wd ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e.wd))).hom)) *ᵥ
        (BimCat.mat e.ev *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)) =
      (Fine.wordData R hV hp P pass (m.word (recWord recLetter e.wd))).W *ᵥ
        openedVec (m.word (recWord recLetter e.wd)) (exprBase m Tl recLetter hletter e ≫
          (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e.wd))).hom) :=
  (Matrix.mulVec_mulVec _ _ _).symm.trans (congrArg _ ((BimCat.mat_comp_mulVec _ _ _).symm.trans
    (congrArg (fun f : BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut g) ⟶
        Fine.wordOpen R hV hp P pass (m.word (recWord recLetter e.wd)) =>
        BimCat.mat f *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV))
      (Category.assoc e.ev (Qw m recLetter hletter e.wd)
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter e.wd))).hom).symm)))

/-- **The value at the unit of a bent expression, in the coordinates of the record** (Section 43): the twisted cup of
the letter with the value of the expression inserted between its legs, then the multiplication maps of the record on
the inner and on the outer words, through the splits of the coordinates of the joined words. -/
theorem recV_bend (h_vv : V * Vᴴ = 1) (b : Bool) {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    recV m Tl recLetter hletter (.bend b e) =
      (1 : Matrix (D.Reg × (WordIdx D.letterDim (recWord recLetter [b]) ×
          WordIdx D.letterDim (recWord recLetter (e.wd ++ [!b]))))
        (D.Reg × (WordIdx D.letterDim (recWord recLetter [b]) ×
          WordIdx D.letterDim (recWord recLetter (e.wd ++ [!b])))) ℂ).submatrix
          ((Equiv.refl D.Reg).prodCongr (chainAppendEquiv recLetter [b] (e.wd ++ [!b]))) id *
        (jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter [b])))
          (WordIdx D.letterDim (recWord recLetter (e.wd ++ [!b]))) *
          (((1 : Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter [b]))
              (D.Reg × WordIdx D.letterDim (recWord recLetter [b])) ℂ) ⊗ₖ
            ((1 : Matrix (D.Reg × (WordIdx D.letterDim (recWord recLetter e.wd) ×
                WordIdx D.letterDim (recWord recLetter [!b])))
              (D.Reg × (WordIdx D.letterDim (recWord recLetter e.wd) ×
                WordIdx D.letterDim (recWord recLetter [!b]))) ℂ).submatrix
                ((Equiv.refl D.Reg).prodCongr (chainAppendEquiv recLetter e.wd [!b])) id *
              jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
                ((Fine.wordData R hV hp P pass (m.word (recWord recLetter e.wd))).recPass.reindex
                  (lettersEquiv m.letter m.coord (recWord recLetter e.wd)))
                (WordIdx D.letterDim (recWord recLetter [!b])))) *
            (Matrix.of fun q c => twistedCupRec m Tl recLetter hletter b g (q.1, q.2.2) c *
                recV m Tl recLetter hletter e q.2.1 c :
              Matrix ((D.Reg × WordIdx D.letterDim (recWord recLetter [b])) ×
                ((D.Reg × WordIdx D.letterDim (recWord recLetter e.wd)) ×
                  (D.Reg × WordIdx D.letterDim (recWord recLetter [!b])))) (WordIdx D.letterDim []) ℂ))) := by
  refine Matrix.ext fun i c => ?_
  have hOV := (congrArg (fun t => (Fine.wordData R hV hp P pass (m.word (recWord recLetter (b :: (e.wd ++ [!b]))))).W *ᵥ
      openedVec (m.word (recWord recLetter (b :: (e.wd ++ [!b])))) t) (exprBase_bend m Tl recLetter hletter b e)).trans
    (W_openedVec_bend h_vv _ (Tl.twist g b) e.ev _ _ (appendMat_hom (P := P) m recLetter [b] (e.wd ++ [!b])))
  refine ((congrFun hOV (i.1, lettersEquiv m.letter m.coord (recWord recLetter (b :: (e.wd ++ [!b]))) i.2)).trans
    (appendJoin_apply_flat m recLetter [b] (e.wd ++ [!b]) _ i.1 i.2)).trans ?_
  refine Eq.trans ?_ ((submatrixOne_mul_apply _ _ i c).trans Matrix.mul_apply).symm
  refine Finset.sum_congr rfl fun q _ => congrArg _ ?_
  refine (bendInner_apply m recLetter h_vv e.wd [!b] _ _ _ _ _ q.2.1 q.2.2).trans ?_
  refine Eq.trans ?_ (CodeFamily.Carrier.one_kron_mul_apply' _ _ q.1 q.2 c).symm
  refine Finset.sum_congr rfl fun r _ => congrArg₂ (· * ·) (submatrixOne_mul_apply _ _ _ _).symm ?_
  exact (kron3_mulVec_insert_apply _ _ _ _ _ _ _ _).trans
    (congrArg _ (congrFun (W_openedInto_exprBase m Tl recLetter hletter e) _))

end BendRecord

section Supply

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
  (passMem : ∀ u : List (Fin D.letters), S.ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref)
    ((F.framePassage (Fine.wordCar P (m.word u)) sort).submatrix (Prod.map (lettersEquiv m.letter m.coord u) id)
      (Prod.map id (lettersEquiv m.letter m.coord u))))

include mul cross passMem in
/-- **The value at the unit of a bent expression is a realized state** when that of the expression is and the twisted
cup of the letter is (Section 43, the third operation). -/
theorem stateMem_recV_bend (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed) (b : Bool) {g : Tl.Gl}
    (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g)
    (hcup : S.StateMem sort R (.prod (.prod .ref (.word (recWord recLetter [b])))
      (.prod .ref (.word (recWord recLetter [!b])))) (twistedCupRec m Tl recLetter hletter b g))
    (h : S.StateMem sort R (.prod .ref (.word (recWord recLetter e.wd))) (recV m Tl recLetter hletter e)) :
    S.StateMem sort R (.prod .ref (.word (recWord recLetter (b :: (e.wd ++ [!b])))))
      (recV m Tl recLetter hletter (.bend b e)) :=
  (SlotPlacementData.StateMem.of_realized (realized_chainAppend recLetter adj [b] (e.wd ++ [!b]))
    (SlotPlacementData.StateMem.of_realized (realized_recJt m mul cross passMem adj _ _)
      (SlotPlacementData.StateMem.of_realized
        ((SlotPlacementData.Realized.one sort S R (.prod .ref (.word (recWord recLetter [b])))).kron sort S R
          ((realized_recJt m mul cross passMem adj _ _).comp sort S R
            (realized_chainAppend recLetter adj e.wd [!b])))
        (stateMem_insert hcup h)))).congr (recV_bend m Tl recLetter hletter h_vv b e).symm

include mul cross unitC passMem in
/-- **The values at the unit of all the expressions are realized states** (Section 43, for expressions native up to
scale): at the leaves from the realization of their record matrices, at the joins and the bends from their parts. -/
theorem stateMem_recV (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed)
    (hleaf : ∀ i, S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter (lw i))))
      (recM m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData mm ll lw lst) i)))
    (hcup : ∀ (b : Bool) (g : Tl.Gl), S.StateMem sort R (.prod (.prod .ref (.word (recWord recLetter [b])))
      (.prod .ref (.word (recWord recLetter [!b])))) (twistedCupRec m Tl recLetter hletter b g)) :
    ∀ {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g),
      S.StateMem sort R (.prod .ref (.word (recWord recLetter e.wd))) (recV m Tl recLetter hletter e)
  | _, .leaf i => stateMem_of_realized_recM m Tl recLetter hletter unitC (.leaf i) (hleaf i)
  | _, .join e₁ e₂ => stateMem_recV_join m Tl recLetter hletter mul cross passMem h_vv adj e₁ e₂
      (stateMem_recV h_vv adj hleaf hcup e₁) (stateMem_recV h_vv adj hleaf hcup e₂)
  | _, .bend b e => stateMem_recV_bend m Tl recLetter hletter mul cross passMem h_vv adj b e (hcup b _)
      (stateMem_recV h_vv adj hleaf hcup e)

include mul cross unitC passMem in
/-- **The record matrices of all the expressions are realized.** -/
theorem realized_recM (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed)
    (hleaf : ∀ i, S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter (lw i))))
      (recM m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData mm ll lw lst) i)))
    (hcup : ∀ (b : Bool) (g : Tl.Gl), S.StateMem sort R (.prod (.prod .ref (.word (recWord recLetter [b])))
      (.prod .ref (.word (recWord recLetter [!b])))) (twistedCupRec m Tl recLetter hletter b g))
    {g : Tl.Gl} (e : Pair.LineExpr (Tl.lineData mm ll lw lst) g) :
    S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter e.wd)))
      (recM m Tl recLetter hletter e) :=
  realized_recM_of_stateMem m Tl recLetter hletter mul cross e
    (stateMem_recV m Tl recLetter hletter mul cross unitC passMem h_vv adj hleaf hcup e)

include mul cross unitC passMem in
/-- **The column projections are actual up to scale** (Section 44: every expression on the full powers is a single
actual supported map up to scale): the hypothesis `RealProj` of the table, from the realization of the leaves and of
the twisted cups of the letters. -/
theorem realProj_of_leaves (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed)
    (hleaf : ∀ i, S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter (lw i))))
      (recM m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData mm ll lw lst) i)))
    (hcup : ∀ (b : Bool) (g : Tl.Gl), S.StateMem sort R (.prod (.prod .ref (.word (recWord recLetter [b])))
      (.prod .ref (.word (recWord recLetter [!b])))) (twistedCupRec m Tl recLetter hletter b g)) :
    Tl.RealProj (m := mm) (ll := ll) (lw := lw) (lst := lst) :=
  realProj_of_realized m Tl recLetter hletter h_vv adj fun _ e =>
    realized_recM m Tl recLetter hletter mul cross unitC passMem h_vv adj hleaf hcup e

end Supply

end Chain

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Fine.PaletteFrameData

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces
  SymPlGH.Decision.Spaces.Word SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Evaluation.Odd.Record SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {qP : ℕ}
  {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] (Dp : PaletteFrameData Rp F Y) (ℓ : Fin D.letters → Lt)
  (e : ∀ a, Fin (D.letterDim a) ≃ Y (ℓ a))
  (codeTyped : ∀ s z, ¬ (∀ j, shoreSide (z j) = shores (Dp.codeWord s) j) → ∀ x, Dp.codeChart s z x = 0)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (Dp.letterWord (ℓ a)) j) →
    ∀ y, Dp.letterChart (ℓ a) z y = 0)
  {n : ℕ} (sort : Fin (n + 2) → D.sorts)

/-- The placement of a word of the record beside the reference on its right agrees with its word of letters beside
the frame. -/
theorem toPlacement_shapeAgree_wordRef (u : List (Fin D.letters)) :
    CutAgree (shores ((Dp.toPlacement ℓ e codeTyped letterTyped).shapeWord sort (.prod (.word u) .ref)))
      (currents ((Dp.toPlacement ℓ e codeTyped letterTyped).shapeWord sort (.prod (.word u) .ref)))
      ((Dp.toPlacement ℓ e codeTyped letterTyped).shapeChart sort (.prod (.word u) .ref))
      (Fin.append (Dp.palShores (lettersWord ℓ u)) (Dp.frameShores sort))
      (Fin.append (Dp.palCurrents (lettersWord ℓ u)) (Dp.frameCurrents sort))
      (orderedProductChart (Dp.palChart (lettersWord ℓ u)) (Dp.frameChart sort))
      ((lettersEquiv ℓ e u).prodCongr (Equiv.refl (F.Tup sort))).symm :=
  CutAgree.ofTensor (CutAgree.append (Dp.toPlacement_wordAgree ℓ e codeTyped letterTyped u) (CutAgree.refl' _ _ _))

variable {P : ∀ a, F.Carrier (Y a)}

/-- **The passage of the frame through the carrier of a word of letters is a member of the record placement** (the
hypothesis `passMem` of the supply of the expressions): the cable of the passages of the slot codes
(`framePass_bank`), read on the placement through the agreement of the cuts. -/
theorem toPlacement_passMem (hP : Dp.SlotPassesBank P) (u : List (Fin D.letters)) :
    (Dp.toPlacement ℓ e codeTyped letterTyped).ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref)
      ((F.framePassage (Fine.wordCar P (lettersWord ℓ u)) sort).submatrix (Prod.map (lettersEquiv ℓ e u) id)
        (Prod.map id (lettersEquiv ℓ e u))) := by
  have cu := (Dp.toPlacement_shapeAgree ℓ e codeTyped letterTyped sort u).symm
  have cv := (Dp.toPlacement_shapeAgree_wordRef ℓ e codeTyped letterTyped sort u).symm
  have k := Rp.currentCodeMapBank_recastCuts (Dp.framePass_bank sort hP (lettersWord ℓ u)) cu.lenEq cv.lenEq
    cu.shoresEq cv.shoresEq cu.currentsEq cv.currentsEq _ _ cu.chartEq cv.chartEq
  rw [Equiv.symm_symm, Equiv.symm_symm, Equiv.prodCongr_apply, Equiv.prodCongr_apply, Equiv.coe_refl] at k
  exact Or.inr (ResiduePalette.scaledMem_of_mem k)

end SymPlGH.Evaluation.Odd.Fine.PaletteFrameData
